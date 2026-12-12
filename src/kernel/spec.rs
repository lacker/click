use super::prelude::*;
use super::{ResourceDescription, ResourceFieldSchema};
use crate::kernel::constant_u32;
use crate::kernel::eval::{SpecDivision, is_verified_load_variable_defining_fact};
use crate::kernel::{
    CompareRelation, MachineOperandView, OverflowOperation, ProgramPoint, StoredPointerOffset,
};
use crate::kernel::{OffsetTree, OffsetView};

mod existential;
pub(in crate::kernel) mod predicate_dependencies;
mod quantifier_polarity;
pub(in crate::kernel) mod required_constructions;
mod shared_machine;
pub(in crate::kernel) use shared_machine::{
    ShiftOperands, bitwise_not, bitwise_tag_equation, execution_machine_cast,
    execution_narrow_binary, execution_narrow_not, execution_rust_shift,
    execution_rust_shift_with_uint64_count, logical_int64_binary, promoted_machine_operands,
};
mod operation_defined;
mod pointer_index;
pub(in crate::kernel) mod pointer_word_cast;
use pointer_index::pointer_index_displacement;
pub(in crate::kernel) use pointer_word_cast::PointerWordCastScope;
pub(in crate::kernel) mod walk;

type EvaluatedSpecResource = (Resource, ExecutionFacts, Vec<ProofObligation>);
type SpecResourceBuilder = Box<dyn Fn(Vec<ExecutionValue>) -> Option<Resource>>;

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct SpecPropositionPath {
    pub(super) proposition: Proposition,
    pub(super) facts: ExecutionFacts,
    pub(super) obligations: Vec<ProofObligation>,
    /// The number of conjuncts of `proposition`, counted to one past
    /// [`GUARDED_CONJUNCTION_LIMIT`](crate::kernel::GUARDED_CONJUNCTION_LIMIT):
    /// set by the conjunction rule from its sides' counts, so a chain's guard
    /// is never walked again. `None` when the path's constructor did not
    /// count it; the conjunction rule then counts it once.
    pub(super) conjuncts: Option<usize>,
    /// The head chain of `proposition`, outermost first, recorded by the
    /// lowering step that built each node. A consumer that introduces the
    /// head of this proposition reads which nodes lowering inserted and
    /// which kernel variable each written universal was bound to, instead of
    /// guessing from the shape the written syntax happens to share.
    pub(super) introductions: LoweringIntroductions,
}

mod algebraic_result;
mod bindings;
mod object_address;
use algebraic_result::{AlgebraicFieldResult, AlgebraicResult};
mod result;
use result::{SpecCallArgument, SpecValue, call_arguments};

/// One lowering path: a typed result plus its separately scoped facts and debts.
/// Mapping the representation of a result does not evaluate or discharge either.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct LoweredTermPath<T = KernelTerm> {
    pub(crate) value: T,
    pub(crate) facts: ExecutionFacts,
    pub(crate) obligations: Vec<ProofObligation>,
}

impl<T> LoweredTermPath<T> {
    pub(crate) fn map_value<U>(self, map: impl FnOnce(T) -> U) -> LoweredTermPath<U> {
        LoweredTermPath {
            value: map(self.value),
            facts: self.facts,
            obligations: self.obligations,
        }
    }
}

pub(super) type SpecExpressionPath = LoweredTermPath<SpecValue>;
mod integer_result;
use integer_result::IntegerResult;
mod integer_fold_index;
use integer_fold_index::IntegerFoldIndexResult;
pub(super) type SpecIntegerPath = LoweredTermPath<IntegerResult>;

#[derive(Clone, Debug, Eq, PartialEq)]
struct SpecSequencePath {
    value: SequenceTerm,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
}

type SpecAlgebraicPath = LoweredTermPath<AlgebraicResult>;

/// The interpretation of specification reads is lexical: ordinary expressions
/// denote logical values, while `defined(...)` explicitly asks for validity.
/// Both use the same expression walker and the same execution work budget.
/// Where a specification is read: the state, the loop-entry state that
/// `old` reads, and the bound algebraic names. Every evaluation step below
/// reads one scope; the assumptions it decides under change along paths and
/// are passed separately.
#[derive(Clone, Copy)]
struct SpecScope<'a> {
    state: &'a ExecutionState,
    loop_entry_state: Option<&'a ExecutionState>,
    algebraic_bindings: &'a BTreeMap<BindingName, AlgebraicTerm>,
    /// Lexical machine values keep their shared producer identity. Native C
    /// locals remain in `state`; only explicitly selected native consumers export.
    values: Option<&'a crate::persistent::PersistentMap<BindingName, KernelTerm>>,
}

static NO_ALGEBRAIC_BINDINGS: BTreeMap<BindingName, AlgebraicTerm> = BTreeMap::new();

impl<'a> SpecScope<'a> {
    fn new(
        state: &'a ExecutionState,
        loop_entry_state: Option<&'a ExecutionState>,
        algebraic_bindings: &'a BTreeMap<BindingName, AlgebraicTerm>,
    ) -> Self {
        Self {
            state,
            loop_entry_state,
            algebraic_bindings,
            values: None,
        }
    }

    fn without_values(
        self,
        names: impl IntoIterator<Item = impl Into<BindingName>>,
    ) -> crate::persistent::PersistentMap<BindingName, KernelTerm> {
        let mut values = self.values.cloned().unwrap_or_default();
        for name in names {
            values.remove(&name.into());
        }
        values
    }

    /// Materialize only names read by a still-native C expression. Ordinary
    /// specification variable reads use the shared value directly below.
    fn native_expression_state(
        self,
        expression: &ProgramExpression,
    ) -> std::borrow::Cow<'a, ExecutionState> {
        let mut state = std::borrow::Cow::Borrowed(self.state);
        if let Some(values) = self.values.filter(|values| !values.is_empty()) {
            let mut names = BTreeSet::new();
            crate::kernel::loops::collect_variable_names(expression, &mut names);
            for name in names {
                crate::instrumentation::record_deterministic_work(1);
                if let Some(value) = values.get(&name) {
                    state
                        .to_mut()
                        .locals
                        .set_retained_typed_with_all_qualifiers(
                            name,
                            SpecValue::Shared(value.clone()),
                            SpecValue::Shared(value.clone()).program_type(),
                            false,
                            false,
                            false,
                            false,
                        );
                }
            }
        }
        state
    }

    /// A scope with no bound algebraic names.
    fn unbound(state: &'a ExecutionState, loop_entry_state: Option<&'a ExecutionState>) -> Self {
        Self::new(state, loop_entry_state, &NO_ALGEBRAIC_BINDINGS)
    }
}

struct SpecEvaluation<'a> {
    budget: &'a mut ExecutionBudget,
    checked_reads: bool,
    /// `defined(...)` states C's definedness, so its quotients owe C's
    /// nonzero divisor. Specification `/` and `%` are otherwise total.
    program_definedness: bool,
    /// Only the selected body of an already held resource, or an interface
    /// proposition checked where it is established, may introduce its
    /// well-formed logical calls' nominal argument requirements.
    recover_resource_call_types: bool,
    pointer_cast_operand: bool,
    conditional_guard: bool,
    machine_preparation_disabled: bool,
    machine_result_production_disabled: bool,
    retain_known_matches: bool,
    /// The enclosing match already checked the purity of this arm's syntax.
    in_pure_algebraic_match: bool,
    integer_bindings: BTreeMap<Variable, IntegerResult>,
}

/// The identity a loop invariant's `iterations` lowers to: the number of
/// passes the loop has completed. It is a placeholder, never a value of its
/// own: each loop phase that lowers an invariant binds it for that lowering
/// ([`LoopIterationsScope`]), to `0` at entry, to the head's fresh count `K`
/// where the head assumes the invariants, and to `K + 1` at the back edge.
/// Nothing else mints this identity (it lies past every producer's range),
/// and reading it where no phase binds it refuses
/// ([`ExecutionLimit::LoopIterationsUnbound`]): an unbound placeholder in
/// both a head assumption and a back-edge goal would prove an invariant
/// preserved without the pass it counts.
pub(crate) const LOOP_ITERATIONS_VARIABLE: Variable = Variable(1 << 44);

std::thread_local! {
    static LOOP_ITERATIONS: std::cell::RefCell<Option<IntegerResult>> =
        const { std::cell::RefCell::new(None) };
}

/// Binds a loop invariant's `iterations` for the lowerings made while it
/// lives: the pass count of the loop phase lowering the invariant.
pub(in crate::kernel) struct LoopIterationsScope(Option<IntegerResult>);

impl LoopIterationsScope {
    pub(in crate::kernel) fn enter(iterations: IntegerTerm) -> Self {
        Self(LOOP_ITERATIONS.with(|slot| slot.replace(Some(iterations.into()))))
    }
}

impl Drop for LoopIterationsScope {
    fn drop(&mut self) {
        LOOP_ITERATIONS.with(|slot| {
            slot.replace(self.0.take());
        });
    }
}

/// The integer bindings an evaluation starts with: a loop phase's pass
/// count, when one is in scope.
fn initial_integer_bindings() -> BTreeMap<Variable, IntegerResult> {
    LOOP_ITERATIONS.with(|slot| {
        slot.borrow()
            .clone()
            .map(|iterations| BTreeMap::from([(LOOP_ITERATIONS_VARIABLE, iterations)]))
            .unwrap_or_default()
    })
}

impl<'a> SpecEvaluation<'a> {
    fn logical(budget: &'a mut ExecutionBudget) -> Self {
        Self {
            budget,
            checked_reads: false,
            program_definedness: false,
            recover_resource_call_types: false,
            pointer_cast_operand: false,
            conditional_guard: false,
            machine_preparation_disabled: false,
            machine_result_production_disabled: false,
            retain_known_matches: false,
            in_pure_algebraic_match: false,
            integer_bindings: initial_integer_bindings(),
        }
    }
    fn checked(budget: &'a mut ExecutionBudget) -> Self {
        Self {
            budget,
            checked_reads: true,
            program_definedness: false,
            recover_resource_call_types: false,
            pointer_cast_operand: false,
            conditional_guard: false,
            machine_preparation_disabled: false,
            machine_result_production_disabled: false,
            retain_known_matches: false,
            in_pure_algebraic_match: false,
            integer_bindings: initial_integer_bindings(),
        }
    }
    fn with_integer_bindings<T>(
        &mut self,
        variables: &[Option<Variable>],
        fields: &[AlgebraicValue],
        body: impl FnOnce(&mut Self) -> ExecutionResult<T>,
    ) -> ExecutionResult<T> {
        if variables.len() != fields.len()
            || variables.iter().zip(fields).any(|(variable, field)| {
                variable.is_some() && !matches!(field, AlgebraicValue::Integer(_))
            })
        {
            return Err(ExecutionLimit::Paths);
        }
        let mut saved = Vec::new();
        for (variable, field) in variables.iter().zip(fields) {
            if let Some(variable) = variable {
                let AlgebraicValue::Integer(field) = field else {
                    return Err(ExecutionLimit::Paths);
                };
                crate::instrumentation::record_deterministic_work(1);
                saved.push((
                    *variable,
                    self.integer_bindings
                        .insert(*variable, field.clone().into()),
                ));
            }
        }
        let result = body(self);
        for (variable, previous) in saved.into_iter().rev() {
            match previous {
                Some(previous) => {
                    self.integer_bindings.insert(variable, previous);
                }
                None => {
                    self.integer_bindings.remove(&variable);
                }
            }
        }
        result
    }

    fn with_retained_integer_bindings<T>(
        &mut self,
        variables: &[Option<Variable>],
        fields: &[AlgebraicFieldResult],
        body: impl FnOnce(&mut Self) -> ExecutionResult<T>,
    ) -> ExecutionResult<T> {
        if variables.len() != fields.len()
            || variables.iter().zip(fields).any(|(variable, field)| {
                variable.is_some() && !field.has_type(&AlgebraicValueType::Integer)
            })
        {
            return Err(ExecutionLimit::Paths);
        }
        let mut saved = Vec::new();
        for (variable, field) in variables.iter().zip(fields) {
            if let Some(variable) = variable {
                let Some(field) = field.integer() else {
                    return Err(ExecutionLimit::Paths);
                };
                crate::instrumentation::record_deterministic_work(1);
                saved.push((*variable, self.integer_bindings.insert(*variable, field)));
            }
        }
        let result = body(self);
        for (variable, previous) in saved.into_iter().rev() {
            match previous {
                Some(previous) => {
                    self.integer_bindings.insert(variable, previous);
                }
                None => {
                    self.integer_bindings.remove(&variable);
                }
            }
        }
        result
    }

    fn bound_integer_term(&self, term: &SharedIntegerTerm) -> ExecutionResult<IntegerResult> {
        if term.as_variable() == Some(LOOP_ITERATIONS_VARIABLE)
            && !self
                .integer_bindings
                .contains_key(&LOOP_ITERATIONS_VARIABLE)
        {
            return Err(ExecutionLimit::LoopIterationsUnbound);
        }
        if self.integer_bindings.is_empty() {
            return Ok(term.clone().into());
        }
        if let Some(variable) = term.as_variable() {
            crate::instrumentation::record_deterministic_work(1);
            return Ok(self
                .integer_bindings
                .get(&variable)
                .cloned()
                .unwrap_or_else(|| term.clone().into()));
        }
        if term.as_constant().is_some() {
            return Ok(term.clone().into());
        }
        // Select replacements from this payload only. Never scan the ambient
        // binder stack or rewrite entire descendant specification bodies.
        let mut variables = BTreeSet::new();
        // Variable collection still reads the native form of a compound
        // payload; constants and variables above are read from the root.
        crate::kernel::reasoning::variable_collection::collect_integer_variables(
            term.as_ref(),
            &mut variables,
        );
        let replacements = variables
            .into_iter()
            .filter_map(|variable| {
                self.integer_bindings
                    .get(&variable)
                    .cloned()
                    .map(|value| (variable, value.into_native_compat()))
            })
            .collect::<BTreeMap<_, _>>();
        if replacements.is_empty() {
            return Ok(term.clone().into());
        }
        // Compound native specification inputs still cross the existing typed
        // checking boundary. Only selected replacements are exported; the
        // evaluator bindings and returned result retain common roots.
        rewrite_integer_match_typed_body(
            term.as_ref().clone(),
            &BTreeMap::new(),
            &replacements,
            &BTreeMap::new(),
        )
        .map(IntegerResult::from)
        .ok_or(ExecutionLimit::Paths)
    }
}

impl std::ops::Deref for SpecEvaluation<'_> {
    type Target = ExecutionBudget;
    fn deref(&self) -> &Self::Target {
        self.budget
    }
}
impl std::ops::DerefMut for SpecEvaluation<'_> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.budget
    }
}

pub(super) fn lower_spec_proposition_at_state_with_loop_entry(
    state: &ExecutionState,
    proposition: &SpecProposition,
    loop_entry_state: Option<&ExecutionState>,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<SpecPropositionPath>> {
    lower_spec_proposition_at_state_with_loop_entry_in(
        state,
        proposition,
        loop_entry_state,
        assumptions,
        &mut SpecEvaluation::logical(budget),
    )
}

pub(in crate::kernel) fn lower_spec_proposition_at_state_without_range_guards(
    state: &ExecutionState,
    proposition: &SpecProposition,
    loop_entry_state: Option<&ExecutionState>,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<SpecPropositionPath>> {
    lower_spec_proposition_at_state_without_range_guards_in(
        state,
        proposition,
        loop_entry_state,
        assumptions,
        &mut SpecEvaluation::logical(budget),
    )
}

pub(in crate::kernel) fn lower_spec_proposition_at_state_with_algebraic_bindings(
    state: &ExecutionState,
    proposition: &SpecProposition,
    loop_entry_state: Option<&ExecutionState>,
    assumptions: &PureFactContext,
    algebraic_bindings: &BTreeMap<BindingName, AlgebraicTerm>,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<SpecPropositionPath>> {
    lower_spec_proposition_at_state_with_algebraic_bindings_in(
        SpecScope::new(state, loop_entry_state, algebraic_bindings),
        proposition,
        assumptions,
        &mut SpecEvaluation::logical(budget),
    )
}

/// Open the logical facts of an active, selected resource body. Holding the
/// resource justifies the nominal domains of the calls written in that body;
/// folding uses ordinary lowering and must establish those domains itself.
/// Receipts stay with each evaluation path, never with interned call arguments.
pub(in crate::kernel) fn lower_held_resource_body_clause(
    state: &ExecutionState,
    proposition: &SpecProposition,
    assumptions: &PureFactContext,
    algebraic_bindings: &BTreeMap<BindingName, AlgebraicTerm>,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<SpecPropositionPath>> {
    let mut evaluation = SpecEvaluation::logical(budget);
    evaluation.recover_resource_call_types = true;
    lower_spec_proposition_at_state_with_algebraic_bindings_in(
        SpecScope::new(state, None, algebraic_bindings),
        proposition,
        assumptions,
        &mut evaluation,
    )
}

/// Lower a proposition that an interface assumes after checking it
/// elsewhere: a loop invariant at the loop head, or a `branch ensuring` fact
/// at the join. Entry and every back edge, or every arm, lower the same
/// proposition with ordinary lowering, which must establish the nominal
/// argument domains of its typed calls, and refuse it when it has no reading
/// there. Those domains are therefore part of what is assumed: this lowering
/// may introduce them for fresh values, as holding a resource does for its
/// selected body.
pub(in crate::kernel) fn lower_assumed_interface_proposition(
    state: &ExecutionState,
    proposition: &SpecProposition,
    entry_state: Option<&ExecutionState>,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<SpecPropositionPath>> {
    let mut evaluation = SpecEvaluation::logical(budget);
    evaluation.recover_resource_call_types = true;
    lower_spec_proposition_at_state_with_loop_entry_in(
        state,
        proposition,
        entry_state,
        assumptions,
        &mut evaluation,
    )
}

pub(in crate::kernel) fn evaluate_spec_expression_paths_with_bindings(
    state: &ExecutionState,
    expression: &SpecExpression,
    assumptions: &PureFactContext,
    algebraic_bindings: &BTreeMap<BindingName, AlgebraicTerm>,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<SpecExpressionPath>> {
    evaluate_spec_expression_paths_with_bindings_in(
        state,
        expression,
        assumptions,
        algebraic_bindings,
        &mut SpecEvaluation::logical(budget),
    )
}

pub(in crate::kernel) fn evaluate_resource_child_argument_paths(
    state: &ExecutionState,
    expression: &SpecExpression,
    assumptions: &PureFactContext,
    algebraic_bindings: &BTreeMap<BindingName, AlgebraicTerm>,
    integer_bindings: &BTreeMap<Variable, IntegerTerm>,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<ExpressionPath<SpecValue>>> {
    if let SpecExpression::ProgramExpression(expression) = expression {
        let _specification = crate::kernel::eval::SpecificationReadScope::enter();
        return evaluate_expression_value_paths(state, expression, assumptions, budget);
    }
    let rewritten;
    let expression = if integer_bindings.is_empty() {
        expression
    } else {
        let program_replacements = BTreeMap::new();
        let algebraic_replacements = BTreeMap::new();
        let mut rewrite =
            crate::kernel::proof::term_rewrite::TermRewrite::for_checked_typed_variables(
                &program_replacements,
                integer_bindings,
                &algebraic_replacements,
            );
        rewritten = rewrite
            .spec_expression(expression)
            .map_err(|_| ExecutionLimit::ExpressionSteps)?;
        &rewritten
    };
    let paths = evaluate_spec_expression_paths_with_bindings_in(
        state,
        expression,
        assumptions,
        algebraic_bindings,
        &mut SpecEvaluation::checked(budget),
    )?;
    Ok(paths
        .into_iter()
        .map(|path| ExpressionPath {
            outcome: ExpressionOutcome::Value(path.value),
            facts: path.facts,
            obligations: path.obligations,
        })
        .collect())
}

pub(super) fn evaluate_spec_integer_measure_paths(
    state: &ExecutionState,
    expression: &SpecIntegerExpression,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<SpecIntegerPath>> {
    evaluate_spec_integer_measure_paths_in(
        state,
        expression,
        assumptions,
        &mut SpecEvaluation::logical(budget),
    )
}

pub(super) fn evaluate_spec_expression_paths_with_loop_entry(
    state: &ExecutionState,
    expression: &SpecExpression,
    loop_entry_state: Option<&ExecutionState>,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<SpecExpressionPath>> {
    evaluate_spec_expression_paths_with_loop_entry_in(
        state,
        expression,
        loop_entry_state,
        assumptions,
        &mut SpecEvaluation::logical(budget),
    )
}

/// Resource-address evaluation requests validity explicitly; pure proposition
/// lowering uses the logical entry point above.
pub(super) fn evaluate_spec_expression_checked_paths_with_loop_entry(
    state: &ExecutionState,
    expression: &SpecExpression,
    loop_entry_state: Option<&ExecutionState>,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<SpecExpressionPath>> {
    evaluate_spec_expression_paths_with_loop_entry_in(
        state,
        expression,
        loop_entry_state,
        assumptions,
        &mut SpecEvaluation::checked(budget),
    )
}

/// Capture a symbolic ADT value without admitting case assumptions or
/// unresolved arithmetic obligations into a resource initializer.
pub(crate) fn capture_spec_algebraic_value(
    state: &ExecutionState,
    expression: &SpecAlgebraicExpression,
    entry_state: Option<&ExecutionState>,
    assumptions: &PureFactContext,
) -> Result<AlgebraicTerm, String> {
    let mut budget = ExecutionBudget::beside_live_state();
    let paths = evaluate_spec_algebraic_at_state_with_bindings_in(
        SpecScope::unbound(state, entry_state),
        expression,
        assumptions,
        &mut SpecEvaluation::logical(&mut budget),
    )
    .map_err(|limit| {
        format!(
            "algebraic initializer evaluation stopped at {}",
            limit.describe()
        )
    })?;
    let [path] = paths.as_slice() else {
        if paths.is_empty()
            && let Some(class) = budget.dropped_object_pointer_class()
        {
            return Err(format!(
                "algebraic initializer passes a pointer argument not shown to satisfy `is_a<{}>`",
                crate::kernel::object_types::object_class_spelling(class)
            ));
        }
        return Err("algebraic initializer must denote one symbolic value".into());
    };
    let unproved = path
        .obligations
        .iter()
        .find(|o| !assumptions.proves_exact(o.proposition()));
    if let Some(Proposition::Predicate { name, .. }) = unproved.map(|o| o.proposition())
        && let Some(class) = crate::kernel::object_types::object_type_predicate_spelling(name)
    {
        return Err(format!(
            "algebraic initializer passes a pointer argument not shown to satisfy `is_a<{class}>`"
        ));
    }
    if path.facts.has_path_conditions() || unproved.is_some() {
        return Err("algebraic initializer has unproved evaluation obligations".into());
    }
    Ok(path.value.clone().into_native_compat())
}

/// Smart theorem selection asks only for the evaluation conditions of its
/// selected model argument. This query grants no value or proof authority:
/// the explicit application still checks the selected premises. Evaluate with
/// those premises, not ambient facts, so discharged ambient guards are retained.
pub(crate) fn algebraic_argument_evaluation_guards(
    state: &ExecutionState,
    expression: &SpecAlgebraicExpression,
    entry_state: Option<&ExecutionState>,
    assumptions: &PureFactContext,
) -> Result<Vec<Proposition>, String> {
    use walk::{SpecNode, Visit, spec_tree_all};

    let scope = SpecScope::unbound(state, entry_state);
    let mut execution_budget = ExecutionBudget::beside_live_state();
    let mut evaluation = SpecEvaluation::logical(&mut execution_budget);
    let mut guards = Vec::new();
    let mut refusal = None;
    spec_tree_all(SpecNode::Algebraic(expression), |node| {
        if let Err(limit) = evaluation.consume_expression_step() {
            refusal = Some(format!(
                "model argument evaluation stopped at {}",
                limit.describe()
            ));
            return Visit::Stop(());
        }
        // Constructors and ordinary opaque calls need their arguments' guards,
        // not their materialized model values. In particular a checked model
        // field cannot introduce evaluation guards from its stored contents.
        // Keep matches/conditionals and partial builtins with their evaluator:
        // its scoping decides which conditions are actually required.
        let paths = match node {
            SpecNode::Algebraic(algebraic) => match &algebraic.node {
                SpecAlgebraicExpressionNode::Variable(_)
                | SpecAlgebraicExpressionNode::Binding(_)
                | SpecAlgebraicExpressionNode::ResourceField(_) => return Visit::Skip,
                SpecAlgebraicExpressionNode::Constructor { .. } => return Visit::Descend,
                SpecAlgebraicExpressionNode::PureFunctionApplication { name, .. }
                    if name != "to_nat" =>
                {
                    return Visit::Descend;
                }
                _ => evaluate_spec_algebraic_at_state_with_bindings_in(
                    scope,
                    algebraic,
                    assumptions,
                    &mut evaluation,
                )
                .map(|paths| {
                    paths
                        .into_iter()
                        .map(|path| (path.facts, path.obligations))
                        .collect::<Vec<_>>()
                }),
            },
            SpecNode::AlgebraicValue(_) | SpecNode::Argument(_) => return Visit::Descend,
            SpecNode::Expression(expression) => {
                evaluate_spec_expression_paths_with_algebraic_bindings_in(
                    scope,
                    expression,
                    assumptions,
                    &mut evaluation,
                )
                .map(|paths| {
                    paths
                        .into_iter()
                        .map(|path| (path.facts, path.obligations))
                        .collect()
                })
            }
            SpecNode::Integer(expression) => evaluate_spec_integer_expression_paths_in(
                scope,
                expression,
                assumptions,
                &mut evaluation,
            )
            .map(|paths| {
                paths
                    .into_iter()
                    .map(|path| (path.facts, path.obligations))
                    .collect()
            }),
            _ => {
                refusal = Some("unsupported model argument evaluation guard".into());
                return Visit::Stop(());
            }
        };
        let mut paths = match paths {
            Ok(paths) => paths,
            Err(limit) => {
                refusal = Some(format!(
                    "model argument evaluation stopped at {}",
                    limit.describe()
                ));
                return Visit::Stop(());
            }
        };
        if paths.len() != 1 {
            refusal = Some("model argument needs explicit evaluation evidence: evaluation does not select one symbolic value".into());
            return Visit::Stop(());
        }
        let (facts, obligations) = paths.pop().unwrap();
        if crate::instrumentation::deadline_exceeded_with_work(
            facts.len().saturating_add(obligations.len()),
        ) {
            refusal = Some("model argument guard retention exceeded its work limit".into());
            return Visit::Stop(());
        }
        guards.extend(
            facts
                .iter()
                .filter(|fact| !fact.is_certified())
                .map(|fact| fact.proposition().clone()),
        );
        guards.extend(
            obligations
                .into_iter()
                .map(|obligation| obligation.proposition().clone()),
        );
        Visit::Skip
    });
    match refusal {
        Some(message) => Err(message),
        None => Ok(guards),
    }
}

/// The written subterm of a captured Integer expression that an evaluation
/// condition came from. A capture refusal names it so the reader is pointed
/// at the part of the source that has to change, rather than at whichever
/// node the capture entry point happens to be called for.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SpecCaptureSubterm {
    RangeEndpoint,
    FoldInitializer,
    FoldBody,
    Expression,
}

impl SpecCaptureSubterm {
    pub fn describe(self) -> &'static str {
        match self {
            SpecCaptureSubterm::RangeEndpoint => "the fold's range endpoint",
            SpecCaptureSubterm::FoldInitializer => "the fold's initializer",
            SpecCaptureSubterm::FoldBody => "the fold's body",
            SpecCaptureSubterm::Expression => "this Integer expression",
        }
    }
}

/// Why capturing an Integer expression as one symbolic term was refused.
#[derive(Clone, Debug)]
pub enum SpecCaptureRefusal {
    Message(String),
    /// Evaluating `subterm` is only valid where `proposition` holds, and the
    /// proof context does not state it.
    Undischarged {
        subterm: SpecCaptureSubterm,
        proposition: Proposition,
    },
}

impl From<String> for SpecCaptureRefusal {
    fn from(message: String) -> Self {
        SpecCaptureRefusal::Message(message)
    }
}

/// Capture a symbolic Integer value without admitting case assumptions or
/// unresolved arithmetic obligations into a resource initializer.
pub(crate) fn capture_spec_integer_value(
    state: &ExecutionState,
    expression: &SpecIntegerExpression,
    entry_state: Option<&ExecutionState>,
    assumptions: &PureFactContext,
) -> Result<IntegerTerm, SpecCaptureRefusal> {
    capture_spec_integer_value_with_guards(state, expression, entry_state, assumptions)
        .map(|(value, _)| value)
}

/// Retain non-certified guards and obligations carried by the captured path.
/// Conditions already discharged during evaluation may no longer occur here;
/// consumers must recheck argument capture with the selected explicit evidence.
pub(crate) fn capture_spec_integer_value_with_guards(
    state: &ExecutionState,
    expression: &SpecIntegerExpression,
    entry_state: Option<&ExecutionState>,
    assumptions: &PureFactContext,
) -> Result<(IntegerTerm, Vec<Proposition>), SpecCaptureRefusal> {
    capture_spec_integer_argument(state, expression, entry_state, assumptions, false)
}

/// Captures a conditional argument once. Its guards must be proved before the
/// caller publishes any theorem conclusion using the returned value.
pub(crate) fn prepare_spec_integer_argument(
    state: &ExecutionState,
    expression: &SpecIntegerExpression,
    entry_state: Option<&ExecutionState>,
    assumptions: &PureFactContext,
) -> Result<(IntegerTerm, Vec<Proposition>), SpecCaptureRefusal> {
    capture_spec_integer_argument(state, expression, entry_state, assumptions, true)
}

fn capture_spec_integer_argument(
    state: &ExecutionState,
    expression: &SpecIntegerExpression,
    entry_state: Option<&ExecutionState>,
    assumptions: &PureFactContext,
    retain_obligations: bool,
) -> Result<(IntegerTerm, Vec<Proposition>), SpecCaptureRefusal> {
    let paths = evaluate_spec_integer_expression_paths_in(
        SpecScope::unbound(state, entry_state),
        expression,
        assumptions,
        &mut SpecEvaluation::logical(&mut ExecutionBudget::beside_live_state()),
    )
    .map_err(|limit| {
        SpecCaptureRefusal::Message(format!(
            "Integer expression evaluation stopped at {}",
            limit.describe()
        ))
    })?;
    let [path] = paths.as_slice() else {
        return Err(SpecCaptureRefusal::Message(format!(
            "this Integer expression does not denote one symbolic value here: \
             evaluating it produced {} paths rather than one, so a partial \
             operation or a condition inside it is not decided here",
            paths.len()
        )));
    };
    // A path fact guards the evaluation path this value was read off: an
    // int32 endpoint `hi - 1` is this value only where the subtraction does
    // not overflow. Where the ambient context already states that guard, the
    // guarded path is the only live one, so admitting the fact changes
    // nothing about what the captured term asserts. Discharge it by the same
    // exact routes an obligation uses -- no search -- and keep refusing a
    // fact that is genuinely unavailable, which is the case below.
    // Kernel-certified consequences (such as the observation of a guarded
    // native result) are definitions, not extra assumptions the caller must
    // restate. Their path guards and proof obligations still need discharge.
    if !retain_obligations {
        let undischarged = path
            .facts
            .iter()
            .filter(|fact| !fact.is_certified())
            .map(|fact| fact.proposition())
            .chain(path.obligations.iter().map(|o| o.proposition()))
            .find(|proposition| {
                !required_obligation_is_exactly_discharged(assumptions, proposition)
            });
        if let Some(proposition) = undischarged {
            let subterm = locate_spec_integer_capture_condition(
                state,
                expression,
                entry_state,
                assumptions,
                proposition,
            );
            return Err(SpecCaptureRefusal::Undischarged {
                subterm,
                proposition: proposition.clone(),
            });
        }
    }
    if crate::instrumentation::deadline_exceeded_with_work(
        path.facts.len().saturating_add(path.obligations.len()),
    ) {
        return Err(SpecCaptureRefusal::Message(
            "Integer capture guard retention exceeded its work limit".into(),
        ));
    }
    let guards = path
        .facts
        .iter()
        .filter(|fact| !fact.is_certified())
        .map(|fact| fact.proposition().clone())
        .chain(path.obligations.iter().map(|o| o.proposition().clone()))
        .collect();
    Ok((path.value.clone().into_native_compat(), guards))
}

/// Which written subterm contributed `proposition` to a capture path.
///
/// This runs only on the refusal path, where naming the offending subterm is
/// worth re-evaluating the two small header subterms of a fold; a successful
/// capture never reaches it.
fn locate_spec_integer_capture_condition(
    state: &ExecutionState,
    expression: &SpecIntegerExpression,
    entry_state: Option<&ExecutionState>,
    assumptions: &PureFactContext,
    proposition: &Proposition,
) -> SpecCaptureSubterm {
    let SpecIntegerExpression::RangeFold { index, initial, .. } = expression else {
        return SpecCaptureSubterm::Expression;
    };
    let contributed = |facts: &ExecutionFacts, obligations: &[ProofObligation]| {
        facts.iter().any(|fact| fact.proposition() == proposition)
            || obligations.iter().any(|o| o.proposition() == proposition)
    };
    if let Ok(index_paths) = evaluate_spec_integer_range_fold_indices_in(
        SpecScope::unbound(state, entry_state),
        index,
        assumptions,
        &mut SpecEvaluation::logical(&mut ExecutionBudget::beside_live_state()),
    ) && index_paths
        .iter()
        .any(|(_, facts, obligations)| contributed(facts, obligations))
    {
        return SpecCaptureSubterm::RangeEndpoint;
    }
    if let Ok(initial_paths) = evaluate_spec_integer_expression_paths_in(
        SpecScope::unbound(state, entry_state),
        initial,
        assumptions,
        &mut SpecEvaluation::logical(&mut ExecutionBudget::beside_live_state()),
    ) && initial_paths
        .iter()
        .any(|path| contributed(&path.facts, &path.obligations))
    {
        return SpecCaptureSubterm::FoldInitializer;
    }
    SpecCaptureSubterm::FoldBody
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct SpecAlgebraicCasePath {
    variant: String,
    fields: Vec<AlgebraicFieldResult>,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
}

type SpecAlgebraicValuePath = LoweredTermPath<AlgebraicFieldResult>;

type SpecPureFunctionArgumentPath = LoweredTermPath<SpecCallArgument>;

fn lower_spec_proposition_at_state_with_loop_entry_in(
    state: &ExecutionState,
    proposition: &SpecProposition,
    loop_entry_state: Option<&ExecutionState>,
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Vec<SpecPropositionPath>> {
    lower_spec_proposition_at_state_with_algebraic_bindings_in(
        SpecScope::unbound(state, loop_entry_state),
        proposition,
        assumptions,
        budget,
    )
}

fn lower_spec_proposition_at_state_without_range_guards_in(
    state: &ExecutionState,
    proposition: &SpecProposition,
    loop_entry_state: Option<&ExecutionState>,
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Vec<SpecPropositionPath>> {
    // Composite-resource population setup treats loadability as an opaque
    // symbolic summary; the contained ranges supply its validity conditions.
    // Separation retains its range-validity conjuncts even in a resource
    // definition: folding establishes them and observing may expose them.
    let SpecProposition::MemoryLoadable {
        point: memory,
        base,
        start,
        end,
        element_width,
    } = proposition
    else {
        return lower_spec_proposition_at_state_with_algebraic_bindings_in(
            SpecScope::unbound(state, loop_entry_state),
            proposition,
            assumptions,
            budget,
        );
    };
    lower_spec_memory_loadable_at_state_in(
        SpecScope::unbound(state, loop_entry_state),
        memory,
        base,
        start,
        end,
        *element_width,
        assumptions,
        budget,
        false,
    )
}

fn lower_spec_proposition_at_state_with_algebraic_bindings_in(
    scope: SpecScope<'_>,
    proposition: &SpecProposition,
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Vec<SpecPropositionPath>> {
    if let Some(paths) = quantifier_polarity::lower_prefix(scope, proposition, assumptions, budget)?
    {
        return Ok(paths);
    }
    if let Some(paths) = lower_spec_negation_chain_in(scope, proposition, assumptions, budget)? {
        return Ok(paths);
    }
    if let Some(paths) =
        lower_spec_conjunction_left_spine_in(scope, proposition, assumptions, budget)?
    {
        return Ok(paths);
    }
    if let Some(paths) = lower_spec_universal_chain_in(scope, proposition, assumptions, budget)? {
        return Ok(paths);
    }
    if let Some(paths) =
        lower_simple_spec_implication_chain_in(scope, proposition, assumptions, budget)?
    {
        return Ok(paths);
    }
    lower_spec_proposition_at_state_with_algebraic_bindings_one_in(
        scope,
        proposition,
        assumptions,
        budget,
    )
}

fn lower_spec_negation_chain_in(
    scope: SpecScope<'_>,
    proposition: &SpecProposition,
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Option<Vec<SpecPropositionPath>>> {
    let mut count = 0;
    let mut body = proposition;
    while let SpecProposition::Not(inner) = body {
        count += 1;
        body = inner;
    }
    if count == 0 {
        return Ok(None);
    }

    let mut paths = lower_spec_proposition_at_state_with_algebraic_bindings_in(
        scope,
        body,
        assumptions,
        budget,
    )?;
    for _ in 0..count {
        paths = paths.into_iter().map(wrap_spec_negation_path).collect();
    }
    Ok(Some(paths))
}

fn wrap_spec_negation_path(path: SpecPropositionPath) -> SpecPropositionPath {
    // A negated condition is the condition with the other value, as an
    // execution spells the branch it did not take. Only the remaining shape
    // keeps an explicit `Not` node.
    let (proposition, introductions) = match path.proposition {
        Proposition::ConditionIs(condition, value) => (
            Proposition::condition_is(condition, !value),
            LoweringIntroductions::new(),
        ),
        proposition => (
            Proposition::Not(Box::new(proposition)),
            vec![LoweringIntroduction::WrittenNegation],
        ),
    };
    SpecPropositionPath {
        conjuncts: None,
        proposition,
        facts: path.facts,
        obligations: path.obligations,
        introductions,
    }
}

/// Lowers the parser's left-associated `and` chain iteratively. Each right
/// operand still sees the accumulated path context from the complete prefix,
/// exactly as it does in the recursive binary case.
fn lower_spec_conjunction_left_spine_in(
    scope: SpecScope<'_>,
    proposition: &SpecProposition,
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Option<Vec<SpecPropositionPath>>> {
    let mut right_operands = Vec::new();
    let mut leftmost = proposition;
    while let SpecProposition::And(left, right) = leftmost {
        right_operands.push(right.as_ref());
        leftmost = left;
    }
    if right_operands.is_empty() {
        return Ok(None);
    }

    let mut paths = lower_spec_proposition_at_state_with_algebraic_bindings_in(
        scope,
        leftmost,
        assumptions,
        budget,
    )?;
    for right in right_operands.into_iter().rev() {
        let mut combined = Vec::new();
        for left_path in paths {
            lower_guarded_conjunct_in(
                scope,
                &left_path,
                right,
                assumptions,
                budget,
                &mut combined,
            )?;
        }
        paths = combined;
    }
    Ok(Some(paths))
}

/// Lowers the right operand of `and` where its left operand holds, as C's
/// `&&` evaluates it: each of the right side's obligations is owed only there,
/// as `left implies obligation`. The right side is lowered without assuming
/// the left proposition, so the left side never changes the right term;
/// establishing a guarded obligation assumes its guard
/// (`ProofObligation::evaluation_requirement_is_established`).
fn lower_guarded_conjunct_in(
    scope: SpecScope<'_>,
    left_path: &SpecPropositionPath,
    right: &SpecProposition,
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
    paths: &mut Vec<SpecPropositionPath>,
) -> ExecutionResult<()> {
    let right_assumptions =
        assumptions_with_path_context(assumptions, &left_path.facts, &left_path.obligations);
    let left_conjuncts = path_conjuncts(left_path);
    for right_path in lower_spec_proposition_at_state_with_algebraic_bindings_in(
        scope,
        right,
        &right_assumptions,
        budget,
    )? {
        if (!right_path.obligations.is_empty() || right_path.facts.has_path_conditions())
            && left_conjuncts > crate::kernel::GUARDED_CONJUNCTION_LIMIT
        {
            return Err(ExecutionLimit::GuardedConjunctionTooLong);
        }
        let conjuncts = (left_conjuncts + path_conjuncts(&right_path))
            .min(crate::kernel::GUARDED_CONJUNCTION_LIMIT + 1);
        let mut guarded_right_obligations =
            guard_right_obligations(&left_path.proposition, right_path.obligations);
        let right_facts = guard_right_facts(
            &left_path.proposition,
            &right_path.facts,
            &mut guarded_right_obligations,
        );
        if let Some((facts, obligations)) = merge_execution_pure_facts_and_obligations_under(
            &left_path.facts,
            &left_path.obligations,
            &right_facts,
            &guarded_right_obligations,
            assumptions,
            &right_assumptions,
        ) {
            paths.push(SpecPropositionPath {
                conjuncts: Some(conjuncts),
                introductions: Vec::new(),
                proposition: Proposition::And(
                    Box::new(left_path.proposition.clone()),
                    Box::new(right_path.proposition),
                ),
                facts,
                obligations,
            });
        }
    }
    Ok(())
}

/// The conjuncts of `path`'s proposition, to one past
/// [`GUARDED_CONJUNCTION_LIMIT`](crate::kernel::GUARDED_CONJUNCTION_LIMIT).
/// Each domain a right side owes copies its whole guard, so a chain whose
/// later conjuncts owe domains grows with the square of its length past the
/// limit. A path the conjunction rule built carries its count; any other is
/// counted here, stopping one past the limit, so it never walks a long guard.
fn path_conjuncts(path: &SpecPropositionPath) -> usize {
    if let Some(conjuncts) = path.conjuncts {
        return conjuncts;
    }
    let mut pending = vec![&path.proposition];
    let mut conjuncts = 0;
    while let Some(proposition) = pending.pop() {
        crate::instrumentation::record_deterministic_work(1);
        match proposition {
            Proposition::And(left, right) => pending.extend([left.as_ref(), right.as_ref()]),
            _ => {
                conjuncts += 1;
                if conjuncts > crate::kernel::GUARDED_CONJUNCTION_LIMIT {
                    break;
                }
            }
        }
    }
    conjuncts
}

/// The path facts of a side read only where `guard` holds. Its logical read
/// equations stay facts, being consequences of the values read; every other
/// condition its evaluation selected is owed where the guard holds, as its
/// obligations are.
fn guard_right_facts(
    guard: &Proposition,
    facts: &ExecutionFacts,
    obligations: &mut Vec<ProofObligation>,
) -> ExecutionFacts {
    if !facts.has_path_conditions() {
        return facts.clone();
    }
    obligations.extend(
        facts
            .iter()
            .filter(|fact| !fact.is_logical_read_equation())
            .map(|fact| {
                ProofObligation::evaluation_domain(Proposition::Implies(
                    Box::new(guard.clone()),
                    Box::new(fact.proposition().clone()),
                ))
            }),
    );
    facts.filtered(|fact| fact.is_logical_read_equation())
}

/// The obligations of a right operand read only where `left` holds, owed
/// as `left implies obligation`. One that is `left` itself is discharged by
/// its guard, as in [`obligations_owed_under`]: a raised existential writes
/// its range guard as a conjunct, and the span the body's range owes again
/// must not come back as `guard implies guard`.
fn guard_right_obligations(
    left: &Proposition,
    right_obligations: Vec<ProofObligation>,
) -> Vec<ProofObligation> {
    right_obligations
        .into_iter()
        .filter(|obligation| obligation.proposition() != left)
        .map(|obligation| {
            let antecedent = left.clone();
            obligation.map_proposition(|proposition| {
                Proposition::Implies(Box::new(antecedent), Box::new(proposition))
            })
        })
        .collect()
}

#[derive(Clone)]
struct SpecUniversalBinder {
    name: BindingName,
    variable: Variable,
    sort: Sort,
    pointer: bool,
    integer: bool,
}

/// Lowers a run of written universal quantifiers without putting one Rust
/// stack frame around each binder. Surface syntax deliberately supports deep
/// propositions, and the state extensions for C-valued binders can be
/// accumulated before lowering the innermost body.
fn lower_spec_universal_chain_in(
    scope: SpecScope<'_>,
    proposition: &SpecProposition,
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Option<Vec<SpecPropositionPath>>> {
    let mut binders = Vec::new();
    let mut body = proposition;
    // A binder is bound by its `Variable` alone, here and in the quantifier
    // arms of `lower_spec_proposition_at_state_with_algebraic_bindings_one_in`.
    // The Surface resolves every bound occurrence to that variable before the
    // kernel sees the body, so the body is lowered at `state` unchanged.
    // Binding the source spelling as a local would shadow a C local of that
    // spelling, such as a predicate argument substituted under a same-named
    // binder, and read it as the bound variable (regression:
    // `mdtests/an_unfolded_quantifier_does_not_capture_a_same_named_argument.md`).
    let mut quantified_assumptions = assumptions.clone();

    loop {
        let quantifier = body;
        let (binder, next_body) = match body {
            SpecProposition::ForAllInteger {
                name,
                variable,
                body,
            } => (
                SpecUniversalBinder {
                    name: name.clone(),
                    variable: *variable,
                    sort: Sort::Integer,
                    pointer: false,
                    integer: true,
                },
                body.as_ref(),
            ),
            SpecProposition::ForAllAlgebraic {
                name,
                variable,
                algebraic_type,
                body,
            } => (
                SpecUniversalBinder {
                    name: name.clone(),
                    variable: *variable,
                    sort: Sort::Algebraic(algebraic_type.clone()),
                    pointer: false,
                    integer: false,
                },
                body.as_ref(),
            ),
            SpecProposition::ForAllMachineInteger {
                name,
                variable,
                body,
                ..
            }
            | SpecProposition::ForAllInt32 {
                name,
                variable,
                body,
            } => {
                let integer_type = match quantifier {
                    SpecProposition::ForAllMachineInteger { integer_type, .. } => *integer_type,
                    _ => MachineIntegerType::Int32,
                };
                (
                    SpecUniversalBinder {
                        name: name.clone(),
                        variable: *variable,
                        sort: Sort::machine_integer(integer_type),
                        pointer: false,
                        integer: false,
                    },
                    body.as_ref(),
                )
            }
            SpecProposition::ForAllPointer {
                name,
                variable,
                program_type,
                body,
            } => (
                SpecUniversalBinder {
                    name: name.clone(),
                    variable: *variable,
                    sort: Sort::ProgramPointer(*program_type),
                    pointer: true,
                    integer: false,
                },
                body.as_ref(),
            ),
            _ => break,
        };
        for fact in machine_quantifier_range_facts(&binder.sort, binder.variable) {
            quantified_assumptions =
                quantified_assumptions.assume_proposition(fact.proposition().clone());
        }
        binders.push(binder);
        body = next_body;
    }

    if binders.is_empty() {
        return Ok(None);
    }

    let mut paths = lower_spec_proposition_at_state_with_algebraic_bindings_in(
        scope,
        body,
        &quantified_assumptions,
        budget,
    )?;
    for binder in binders.into_iter().rev() {
        paths = paths
            .into_iter()
            .map(|path| {
                wrap_spec_universal_path(
                    path,
                    &binder,
                    assumptions,
                    budget.budget.binder_obligation_facts.as_ref(),
                )
            })
            .collect::<ExecutionResult<_>>()?;
    }
    Ok(Some(paths))
}

/// A machine binder's range is its format's: an 8- or 16-bit binder is a
/// value of its own format, so no fact states it.
fn machine_quantifier_range_facts(_sort: &Sort, _variable: Variable) -> ExecutionFacts {
    ExecutionFacts::default()
}

fn wrap_spec_universal_path(
    path: SpecPropositionPath,
    binder: &SpecUniversalBinder,
    assumptions: &PureFactContext,
    obligation_facts: Option<&PureFactContext>,
) -> ExecutionResult<SpecPropositionPath> {
    let (body, guards) = wrap_path_context_with_introductions(path.proposition, &path.facts, &[]);
    let mut introductions = vec![LoweringIntroduction::WrittenUniversal {
        name: binder.name.clone(),
        variable: binder.variable,
        pointer: binder.pointer,
        integer: binder.integer,
    }];
    introductions.extend(guards);
    introductions.extend(path.introductions);
    let close = |body: &Proposition| {
        crate::kernel::quantifiers::close_forall(
            BinderName::binding(&binder.name),
            binder.variable,
            binder.sort.clone(),
            body,
        )
        .ok_or(ExecutionLimit::QuantifierDoesNotClose)
    };
    Ok(SpecPropositionPath {
        conjuncts: None,
        proposition: close(&body)?,
        facts: Vec::new().into(),
        obligations: path
            .obligations
            .into_iter()
            // An old-state expression can retain an evaluation requirement
            // already established in the current scope. Discharge it before
            // wrapping it in a binder: the ordinary requirement checker does
            // not introduce quantifiers. Consult only the incoming facts and
            // the facts the statement's requirements are checked against
            // (a theorem's earlier premises), never the body's path guards
            // or its assumable obligations.
            .filter(|obligation| {
                obligation.is_assumable()
                    || !(ProofObligation::evaluation_requirement_is_established(
                        assumptions,
                        obligation.proposition(),
                    ) || obligation_facts.is_some_and(|facts| {
                        ProofObligation::evaluation_requirement_is_established(
                            facts,
                            obligation.proposition(),
                        )
                    }))
            })
            .map(|obligation| {
                let closed = close(&wrap_path_context(
                    obligation.proposition().clone(),
                    &path.facts,
                    &[],
                ))?;
                Ok(obligation.map_proposition(|_| closed))
            })
            .collect::<ExecutionResult<_>>()?,
        introductions,
    })
}

/// Lowers the common right-associated implication shape iteratively. The
/// ordinary recursive lowering remains the fallback for propositions whose
/// antecedents need path routing, facts, or obligations.
fn lower_simple_spec_implication_chain_in(
    scope: SpecScope<'_>,
    proposition: &SpecProposition,
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Option<Vec<SpecPropositionPath>>> {
    let mut antecedents = Vec::new();
    let mut consequent = proposition;
    while let SpecProposition::Implies(left, right) = consequent {
        antecedents.push(left.as_ref());
        consequent = right;
    }
    if antecedents.is_empty() {
        return Ok(None);
    }

    // Temporary guards discharge requirements of the written consequent.
    // Proofs select earlier read equalities by their exact endpoints.
    let mut chain_assumptions = assumptions.clone().deferring_guarded_read_equalities();
    let mut lowered_antecedents = Vec::with_capacity(antecedents.len());
    let antecedent_count = antecedents.len();
    for antecedent in &antecedents {
        let mut paths = lower_spec_proposition_at_state_with_algebraic_bindings_one_in(
            scope,
            antecedent,
            &chain_assumptions,
            budget,
        )?;
        if paths.len() != 1 {
            return Ok(None);
        }
        let path = paths.pop().expect("the path count was checked");
        if path.facts.has_path_conditions() || !path.obligations.is_empty() {
            return Ok(None);
        }
        chain_assumptions = chain_assumptions.assume_proposition(path.proposition.clone());
        lowered_antecedents.push(path.proposition);
    }

    let mut paths = lower_spec_proposition_at_state_with_algebraic_bindings_one_in(
        scope,
        consequent,
        &chain_assumptions,
        budget,
    )?;
    if paths.len() != 1 {
        return Ok(None);
    }
    let mut path = paths.pop().expect("the path count was checked");
    if path.facts.has_path_conditions() || !path.obligations.is_empty() {
        return Ok(None);
    }

    let mut lowered = path.proposition;
    for antecedent in lowered_antecedents.into_iter().rev() {
        lowered = Proposition::Implies(Box::new(antecedent), Box::new(lowered));
    }
    Ok(Some(vec![SpecPropositionPath {
        conjuncts: None,
        proposition: lowered,
        facts: Vec::new().into(),
        obligations: Vec::new(),
        introductions: {
            let mut introductions = Vec::new();
            introductions.resize(
                // Each written implication contributes one introduction; the
                // consequent's introductions retain their original order.
                antecedent_count,
                LoweringIntroduction::WrittenImplication,
            );
            introductions.append(&mut path.introductions);
            introductions
        },
    }]))
}

fn lower_spec_proposition_at_state_with_algebraic_bindings_one_in(
    scope: SpecScope<'_>,
    proposition: &SpecProposition,
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Vec<SpecPropositionPath>> {
    match proposition {
        SpecProposition::IntegerComparison {
            left,
            operator,
            right,
        } => {
            let left_paths =
                evaluate_spec_integer_comparison_operand_in(scope, left, assumptions, budget)?;
            let mut result = Vec::new();
            for left_path in left_paths {
                let path_assumptions = assumptions_with_path_context(
                    assumptions,
                    &left_path.facts,
                    &left_path.obligations,
                );
                for right_path in evaluate_spec_integer_comparison_operand_in(
                    scope,
                    right,
                    &path_assumptions,
                    budget,
                )? {
                    let Some((facts, obligations)) =
                        merge_execution_pure_facts_and_obligations_under(
                            &left_path.facts,
                            &left_path.obligations,
                            &right_path.facts,
                            &right_path.obligations,
                            assumptions,
                            &path_assumptions,
                        )
                    else {
                        continue;
                    };
                    let (condition, truth) =
                        retained_integer_comparison(&left_path.value, *operator, &right_path.value);
                    result.push(SpecPropositionPath {
                        conjuncts: None,
                        introductions: Vec::new(),
                        proposition: Proposition::condition_is(condition, truth),
                        facts,
                        obligations,
                    });
                }
            }
            Ok(result)
        }
        SpecProposition::AlgebraicComparison { left, equal, right } => {
            let previous = std::mem::replace(&mut budget.retain_known_matches, true);
            let paths = lower_spec_algebraic_comparison_at_state_in(
                scope,
                left,
                *equal,
                right,
                assumptions,
                budget,
            );
            budget.retain_known_matches = previous;
            paths
        }
        SpecProposition::SequenceMembership { element, sequence } => {
            lower_spec_sequence_membership_at_state_in(
                scope,
                element,
                sequence,
                assumptions,
                budget,
            )
        }
        SpecProposition::SequenceComparison { left, equal, right } => {
            lower_spec_sequence_comparison_at_state_in(
                scope,
                left,
                *equal,
                right,
                assumptions,
                budget,
            )
        }
        SpecProposition::Comparison {
            left,
            operator,
            right,
        } => {
            let previous = std::mem::replace(
                &mut budget.retain_known_matches,
                matches!(
                    operator,
                    ComparisonOperator::Equal | ComparisonOperator::NotEqual
                ),
            );
            let paths = lower_spec_comparison_proposition_at_state_in(
                scope,
                left,
                *operator,
                right,
                false,
                assumptions,
                budget,
            );
            budget.retain_known_matches = previous;
            paths
        }
        // A written literal is the constant condition itself; no comparison
        // is formed or folded.
        SpecProposition::Truth(value) => Ok(vec![SpecPropositionPath {
            conjuncts: None,
            proposition: Proposition::condition_is(
                crate::kernel::StoredConditionTerm::constant(*value),
                true,
            ),
            facts: ExecutionFacts::new(),
            obligations: Vec::new(),
            introductions: Vec::new(),
        }]),
        SpecProposition::FloatClassification {
            expression,
            classification,
        } => lower_spec_float_classification_proposition_at_state_in(
            scope,
            expression,
            *classification,
            assumptions,
            budget,
        ),
        SpecProposition::And(left, right) => {
            let mut paths = Vec::new();
            for left_path in lower_spec_proposition_at_state_with_algebraic_bindings_in(
                scope,
                left,
                assumptions,
                budget,
            )? {
                lower_guarded_conjunct_in(
                    scope,
                    &left_path,
                    right,
                    assumptions,
                    budget,
                    &mut paths,
                )?;
            }
            Ok(paths)
        }
        SpecProposition::Or(left, right) => {
            lower_spec_disjunction_at_state_in(scope, left, right, assumptions, budget)
        }
        SpecProposition::Not(body) => {
            Ok(lower_spec_proposition_at_state_with_algebraic_bindings_in(
                scope,
                body,
                assumptions,
                budget,
            )?
            .into_iter()
            .map(|path| {
                // A negated condition is the condition with the other value,
                // as an execution spells the branch it did not take. Only the
                // remaining shape keeps an explicit `Not` node.
                let (proposition, introductions) = match path.proposition {
                    Proposition::ConditionIs(condition, value) => (
                        Proposition::condition_is(condition, !value),
                        LoweringIntroductions::new(),
                    ),
                    proposition => (
                        Proposition::Not(Box::new(proposition)),
                        vec![LoweringIntroduction::WrittenNegation],
                    ),
                };
                SpecPropositionPath {
                    conjuncts: None,
                    proposition,
                    facts: path.facts,
                    obligations: path.obligations,
                    introductions,
                }
            })
            .collect())
        }
        SpecProposition::Implies(left, right) => {
            let mut paths = Vec::new();
            for left_path in lower_spec_proposition_at_state_with_algebraic_bindings_in(
                scope,
                left,
                assumptions,
                budget,
            )? {
                let right_assumptions = assumptions_with_path_context(
                    &assumptions.clone().deferring_guarded_read_equalities(),
                    &left_path.facts,
                    &left_path.obligations,
                )
                .assume_proposition(left_path.proposition.clone());
                for right_path in lower_spec_proposition_at_state_with_algebraic_bindings_in(
                    scope,
                    right,
                    &right_assumptions,
                    budget,
                )? {
                    let guarded_right_obligations =
                        guard_right_obligations(&left_path.proposition, right_path.obligations);
                    if let Some((facts, obligations)) = merge_execution_pure_facts_and_obligations(
                        &left_path.facts,
                        &left_path.obligations,
                        &right_path.facts,
                        &guarded_right_obligations,
                        assumptions,
                    ) {
                        let mut introductions = vec![LoweringIntroduction::WrittenImplication];
                        introductions.extend(right_path.introductions);
                        paths.push(SpecPropositionPath {
                            conjuncts: None,
                            proposition: Proposition::Implies(
                                Box::new(left_path.proposition.clone()),
                                Box::new(right_path.proposition),
                            ),
                            facts,
                            obligations,
                            introductions,
                        });
                    }
                }
            }
            Ok(paths)
        }
        SpecProposition::ForAllInteger {
            name,
            variable,
            body,
        } => Ok(lower_spec_proposition_at_state_with_algebraic_bindings_in(
            scope,
            body,
            assumptions,
            budget,
        )?
        .into_iter()
        .map(|path| {
            let (body, guards) =
                wrap_path_context_with_introductions(path.proposition, &path.facts, &[]);
            let mut introductions = vec![LoweringIntroduction::WrittenUniversal {
                name: name.clone(),
                variable: *variable,
                pointer: false,
                integer: true,
            }];
            introductions.extend(guards);
            introductions.extend(path.introductions);
            let close = |body: &Proposition| {
                crate::kernel::quantifiers::close_forall(
                    BinderName::binding(name),
                    *variable,
                    Sort::Integer,
                    body,
                )
                .ok_or(ExecutionLimit::QuantifierDoesNotClose)
            };
            Ok(SpecPropositionPath {
                conjuncts: None,
                proposition: close(&body)?,
                facts: Vec::new().into(),
                obligations: path
                    .obligations
                    .into_iter()
                    .map(|obligation| {
                        let closed = close(&wrap_path_context(
                            obligation.proposition().clone(),
                            &path.facts,
                            &[],
                        ))?;
                        Ok(obligation.map_proposition(|_| closed))
                    })
                    .collect::<ExecutionResult<_>>()?,
                introductions,
            })
        })
        .collect::<ExecutionResult<_>>()?),
        SpecProposition::ForAllAlgebraic {
            name,
            variable,
            algebraic_type,
            body,
        } => Ok(lower_spec_proposition_at_state_with_algebraic_bindings_in(
            scope,
            body,
            assumptions,
            budget,
        )?
        .into_iter()
        .map(|path| {
            let (body, guards) =
                wrap_path_context_with_introductions(path.proposition, &path.facts, &[]);
            let mut introductions = vec![LoweringIntroduction::WrittenUniversal {
                name: name.clone(),
                variable: *variable,
                pointer: false,
                integer: false,
            }];
            introductions.extend(guards);
            introductions.extend(path.introductions);
            let close = |body: &Proposition| {
                crate::kernel::quantifiers::close_forall(
                    BinderName::binding(name),
                    *variable,
                    Sort::Algebraic(algebraic_type.clone()),
                    body,
                )
                .ok_or(ExecutionLimit::QuantifierDoesNotClose)
            };
            Ok(SpecPropositionPath {
                conjuncts: None,
                proposition: close(&body)?,
                facts: Vec::new().into(),
                obligations: path
                    .obligations
                    .into_iter()
                    .map(|obligation| {
                        let closed = close(&wrap_path_context(
                            obligation.proposition().clone(),
                            &path.facts,
                            &[],
                        ))?;
                        Ok(obligation.map_proposition(|_| closed))
                    })
                    .collect::<ExecutionResult<_>>()?,
                introductions,
            })
        })
        .collect::<ExecutionResult<_>>()?),
        SpecProposition::ForAllMachineInteger {
            name,
            variable,
            body,
            ..
        }
        | SpecProposition::ForAllInt32 {
            name,
            variable,
            body,
        } => {
            let integer_type = match proposition {
                SpecProposition::ForAllMachineInteger { integer_type, .. } => *integer_type,
                _ => MachineIntegerType::Int32,
            };
            let range_facts =
                machine_quantifier_range_facts(&Sort::machine_integer(integer_type), *variable);
            let mut quantified_assumptions = assumptions.clone();
            for fact in &range_facts {
                quantified_assumptions =
                    quantified_assumptions.assume_proposition(fact.proposition().clone());
            }
            Ok(lower_spec_proposition_at_state_with_algebraic_bindings_in(
                scope,
                body,
                &quantified_assumptions,
                budget,
            )?
            .into_iter()
            .map(|path| {
                wrap_spec_universal_path(
                    path,
                    &SpecUniversalBinder {
                        name: name.clone(),
                        variable: *variable,
                        sort: Sort::machine_integer(integer_type),
                        pointer: false,
                        integer: false,
                    },
                    assumptions,
                    budget.budget.binder_obligation_facts.as_ref(),
                )
            })
            .collect::<ExecutionResult<_>>()?)
        }
        SpecProposition::ForAllPointer {
            name,
            variable,
            program_type,
            body,
        } => Ok(lower_spec_proposition_at_state_with_algebraic_bindings_in(
            scope,
            body,
            assumptions,
            budget,
        )?
        .into_iter()
        .map(|path| {
            let (body, guards) =
                wrap_path_context_with_introductions(path.proposition, &path.facts, &[]);
            let mut introductions = vec![LoweringIntroduction::WrittenUniversal {
                name: name.clone(),
                variable: *variable,
                pointer: true,
                integer: false,
            }];
            introductions.extend(guards);
            introductions.extend(path.introductions);
            let close = |body: &Proposition| {
                crate::kernel::quantifiers::close_forall(
                    BinderName::binding(name),
                    *variable,
                    Sort::ProgramPointer(*program_type),
                    body,
                )
                .ok_or(ExecutionLimit::QuantifierDoesNotClose)
            };
            Ok(SpecPropositionPath {
                conjuncts: None,
                proposition: close(&body)?,
                facts: Vec::new().into(),
                obligations: path
                    .obligations
                    .into_iter()
                    .map(|obligation| {
                        let closed = close(&wrap_path_context(
                            obligation.proposition().clone(),
                            &path.facts,
                            &[],
                        ))?;
                        Ok(obligation.map_proposition(|_| closed))
                    })
                    .collect::<ExecutionResult<_>>()?,
                introductions,
            })
        })
        .collect::<ExecutionResult<_>>()?),
        SpecProposition::ExistsInteger {
            name,
            variable,
            body,
        } => {
            let body_paths = lower_spec_proposition_at_state_with_algebraic_bindings_in(
                scope,
                body,
                assumptions,
                budget,
            )?;

            Ok(vec![
                existential::ScopedExistential::new(
                    name.clone(),
                    *variable,
                    Sort::Integer,
                    body_paths,
                )
                .into_checked_path()?,
            ])
        }
        SpecProposition::ExistsAlgebraic {
            name,
            variable,
            algebraic_type,
            body,
        } => {
            let body_paths = lower_spec_proposition_at_state_with_algebraic_bindings_in(
                scope,
                body,
                assumptions,
                budget,
            )?;
            Ok(vec![
                existential::ScopedExistential::new(
                    name.clone(),
                    *variable,
                    Sort::Algebraic(algebraic_type.clone()),
                    body_paths,
                )
                .into_checked_path()?,
            ])
        }
        SpecProposition::ExistsMachineInteger {
            name,
            variable,
            body,
            ..
        }
        | SpecProposition::ExistsInt32 {
            name,
            variable,
            body,
        } => {
            let integer_type = match proposition {
                SpecProposition::ExistsMachineInteger { integer_type, .. } => *integer_type,
                _ => MachineIntegerType::Int32,
            };
            let range_facts =
                machine_quantifier_range_facts(&Sort::machine_integer(integer_type), *variable);
            let mut quantified_assumptions = assumptions.clone();
            for fact in &range_facts {
                quantified_assumptions =
                    quantified_assumptions.assume_proposition(fact.proposition().clone());
            }
            let mut paths = lower_spec_proposition_at_state_with_algebraic_bindings_in(
                scope,
                body,
                &quantified_assumptions,
                budget,
            )?;
            for path in &mut paths {
                let mut facts = range_facts.clone();
                facts.append(&mut path.facts);
                path.facts = facts;
            }
            Ok(vec![
                existential::ScopedExistential::new(
                    name.clone(),
                    *variable,
                    Sort::machine_integer(integer_type),
                    paths,
                )
                .into_checked_path()?,
            ])
        }
        SpecProposition::ExistsPointer {
            name,
            variable,
            program_type,
            body,
        } => {
            let paths = lower_spec_proposition_at_state_with_algebraic_bindings_in(
                scope,
                body,
                assumptions,
                budget,
            )?;
            Ok(vec![
                existential::ScopedExistential::new(
                    name.clone(),
                    *variable,
                    Sort::ProgramPointer(*program_type),
                    paths,
                )
                .into_checked_path()?,
            ])
        }
        SpecProposition::MutexHeld(mutex) => {
            lower_mutex_held_at_state_in(scope, mutex, assumptions, budget)
        }
        SpecProposition::Predicate {
            name,
            arguments,
            resource_state_dependent,
            resource_snapshot,
        } => lower_spec_predicate_proposition_at_state_in(
            scope,
            name,
            arguments,
            *resource_state_dependent,
            resource_snapshot.as_ref(),
            assumptions,
            budget,
        ),
        SpecProposition::ResourceSeparate { left, right } => {
            lower_spec_resource_relation_at_state_in(
                scope,
                left,
                right,
                assumptions,
                budget,
                |left, right| Proposition::ResourceSeparate {
                    left: Box::new(left),
                    right: Box::new(right),
                },
            )
        }
        SpecProposition::ResourceViewable {
            point: memory,
            resource,
        } => {
            let seen_memory;
            let (memory, memory_point) = match memory {
                SpecPoint::Current => (scope.state.memory(), scope.state.memory_point()),
                SpecPoint::FunctionEntry | SpecPoint::LoopEntry => match scope.loop_entry_state {
                    Some(entry) => (entry.memory(), entry.memory_point()),
                    None => return Ok(Vec::new()),
                },
                SpecPoint::At(point) => {
                    seen_memory = point.seen_memory();
                    (seen_memory.memory(), point.path_link().clone())
                }
            };
            let mut paths = Vec::new();
            for (resource, facts, obligations) in
                evaluate_spec_resource_at_state_in(scope, resource, assumptions, budget)?
            {
                paths.push(SpecPropositionPath {
                    conjuncts: None,
                    introductions: Vec::new(),
                    proposition: crate::kernel::resource_viewable(
                        memory,
                        memory_point.clone(),
                        resource,
                    ),
                    facts,
                    obligations,
                });
            }
            Ok(paths)
        }
        SpecProposition::ResourceContains { parent, child } => {
            lower_spec_resource_relation_at_state_in(
                scope,
                parent,
                child,
                assumptions,
                budget,
                |parent, child| Proposition::ResourceContains {
                    parent: Box::new(parent),
                    child: Box::new(child),
                },
            )
        }
        SpecProposition::MemoryLoadable {
            point: memory,
            base,
            start,
            end,
            element_width,
        } => lower_spec_memory_loadable_at_state_in(
            scope,
            memory,
            base,
            start,
            end,
            *element_width,
            assumptions,
            budget,
            true,
        ),
        SpecProposition::Defined(expression) => {
            let mut checked = SpecEvaluation::checked(budget);
            checked.program_definedness = true;
            let context = definedness_context(assumptions);
            let paths = evaluate_spec_expression_paths_with_algebraic_bindings_in(
                scope,
                expression,
                &context,
                &mut checked,
            )?;
            // A path the kernel refused for its own reasons is neither
            // defined nor undefined C. Lower no proposition, so lowering
            // reports the internal error instead of `false`.
            if paths.is_empty()
                && matches!(
                    checked.budget.dropped_runtime_error,
                    Some(RuntimeError::InternalRefusal { .. })
                )
            {
                return Ok(Vec::new());
            }
            Ok(vec![SpecPropositionPath {
                conjuncts: None,
                introductions: Vec::new(),
                proposition: definedness_claim(paths),
                facts: Vec::new().into(),
                obligations: Vec::new(),
            }])
        }
        SpecProposition::OperationDefined(expression) => {
            operation_defined::lower(scope, expression, assumptions, budget)
        }
    }
}

/// Definedness is decided from no facts, except that a contract entry's own
/// requirement keeps assuming what its caller checked about opaque pointer
/// bounds.
#[inline(never)]
fn definedness_context(assumptions: &PureFactContext) -> PureFactContext {
    if assumptions.should_assume_entry_clause_spans() {
        PureFactContext::new().assume_entry_clause_spans()
    } else {
        PureFactContext::new()
    }
}

/// The condition under which an evaluation reaches a value: on some path,
/// every condition the path owes or selects. Certified consequences
/// (including read equations and ledger bounds) describe the value; they are
/// not additional conditions for evaluating it.
#[inline(never)]
fn definedness_claim(paths: Vec<SpecExpressionPath>) -> Proposition {
    let mut normal_paths = paths.into_iter().map(|path| {
        proposition_and_all(
            path.facts
                .into_iter()
                .filter(|fact| !fact.is_certified())
                .filter_map(|fact| {
                    drop_verified_load_definition_conjuncts(fact.proposition().clone())
                })
                .chain(path.obligations.into_iter().filter_map(|obligation| {
                    drop_verified_load_definition_conjuncts(obligation.proposition().clone())
                }))
                .collect(),
        )
    });
    normal_paths.next().map_or_else(
        || Proposition::condition_is(crate::kernel::StoredConditionTerm::constant(false), true),
        |first| {
            normal_paths.fold(first, |left, right| {
                Proposition::Or(Box::new(left), Box::new(right))
            })
        },
    )
}

/// Combines alternative evaluation paths without moving an existential across
/// the disjunction. Each branch may carry a different definedness guard, but
/// all branches still describe the same witness.
fn proposition_or_all(mut propositions: Vec<Proposition>) -> Proposition {
    if propositions.is_empty() {
        return Proposition::condition_is(
            crate::kernel::StoredConditionTerm::constant(false),
            true,
        );
    }
    while propositions.len() > 1 {
        let mut next = Vec::with_capacity(propositions.len().div_ceil(2));
        let mut pairs = propositions.into_iter();
        while let Some(left) = pairs.next() {
            next.push(match pairs.next() {
                Some(right) => Proposition::Or(Box::new(left), Box::new(right)),
                None => left,
            });
        }
        propositions = next;
    }
    propositions.pop().expect("nonempty disjunction level")
}

/// The domain of alternative evaluation paths, from each path's
/// restrictions: their disjunction, `Some(None)` when there are no paths. A
/// path with no restriction makes the domain hold outright, so there is
/// nothing to require and the result is `None`.
fn paths_domain(
    restrictions: impl Iterator<Item = Vec<Proposition>>,
) -> Option<Option<Proposition>> {
    let mut domain = None;
    for restriction in restrictions {
        if restriction.is_empty() {
            return None;
        }
        let path = proposition_and_all(restriction);
        domain = Some(match domain {
            Some(left) => Proposition::Or(Box::new(left), Box::new(path)),
            None => path,
        });
    }
    Some(domain)
}

fn retain_required_integer_obligation(
    obligations: &mut Vec<ProofObligation>,
    assumptions: &PureFactContext,
    proposition: Proposition,
) {
    if !assumptions.retains_argument_obligations() && assumptions.proves_exact(&proposition) {
        return;
    }
    // Keep the original evaluation obligations and their diagnostic context.
    // Appending the mandatory condition avoids scanning unrelated path history.
    obligations.push(ProofObligation::verification_condition(proposition));
}

fn evaluate_spec_integer_expression_paths_in(
    scope: SpecScope<'_>,
    expression: &SpecIntegerExpression,
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Vec<SpecIntegerPath>> {
    let state = scope.state;
    let loop_entry_state = scope.loop_entry_state;
    budget.consume_expression_step()?;
    match expression {
        SpecIntegerExpression::ResourceField(projection) => {
            let retained_state = if projection.at_entry {
                loop_entry_state.ok_or(ExecutionLimit::Paths)?
            } else {
                state
            };
            let (instance, index) = retained_state
                .projected_resource_field(
                    projection.identity,
                    &projection.children,
                    projection.field_index,
                    projection.field_name.as_deref(),
                )
                .ok_or(ExecutionLimit::ResourceFieldInstanceUnavailable)?;
            crate::kernel::eval::typed_reads::record_field(instance, index);
            if let Some(root) = instance.fields().retained_integer(index) {
                return Ok(vec![SpecIntegerPath {
                    value: IntegerResult::from_kernel(root.clone()),
                    facts: Vec::new().into(),
                    obligations: Vec::new(),
                }]);
            }
            let Some(crate::kernel::ResourceFieldValue::Integer(value)) =
                instance.fields().get(index)
            else {
                return Err(ExecutionLimit::ResourceFieldInstanceUnavailable);
            };
            Ok(vec![SpecIntegerPath {
                value: value.clone().into(),
                facts: Vec::new().into(),
                obligations: Vec::new(),
            }])
        }
        SpecIntegerExpression::Term(term) => {
            let term = budget.bound_integer_term(term)?;
            if crate::instrumentation::numeric_operation_work_exceeded(term.bits()) {
                return Err(ExecutionLimit::Deadline);
            }
            Ok(vec![SpecIntegerPath {
                value: term,
                facts: Vec::new().into(),
                obligations: Vec::new(),
            }])
        }
        SpecIntegerExpression::PureFunctionApplication { name, arguments } => {
            evaluate_spec_integer_pure_function_application_paths_in(
                scope,
                name,
                arguments,
                assumptions,
                budget,
            )
        }
        SpecIntegerExpression::AlgebraicMatch { scrutinee, arms } => {
            evaluate_spec_integer_algebraic_match_paths_in(
                scope,
                scrutinee,
                arms,
                assumptions,
                budget,
            )
        }
        SpecIntegerExpression::If {
            condition,
            then_branch,
            else_branch,
        } => evaluate_spec_integer_if_paths_in(
            scope,
            condition,
            then_branch,
            else_branch,
            assumptions,
            budget,
            false,
        ),
        SpecIntegerExpression::FromMachine(machine) => {
            let paths = evaluate_spec_expression_paths_with_algebraic_bindings_in(
                scope,
                machine,
                assumptions,
                budget,
            )?;
            // Preserve the complete domain of the C expression, including the
            // normal-path guards whose complementary paths had undefined behavior.
            // This is a mandatory condition, not an assumption supplied by the
            // conversion's own successful evaluation path.
            let single_path = paths.len() == 1;
            let domain = paths_domain(paths.iter().map(|path| {
                path.facts
                    .iter()
                    // Certified consequences describe the result;
                    // only unproved path guards restrict its domain.
                    .filter(|fact| !fact.is_certified())
                    .map(|fact| fact.proposition().clone())
                    .chain(
                        path.obligations
                            .iter()
                            // One path already retains these mandatory debts.
                            // Only alternatives need their coupled domains.
                            .filter(|_| !single_path)
                            .map(|obligation| obligation.proposition().clone()),
                    )
                    .collect()
            }))
            .map(|domain| {
                domain.unwrap_or(Proposition::condition_is(
                    crate::kernel::StoredConditionTerm::constant(false),
                    true,
                ))
            });
            paths
                .into_iter()
                .map(|path| {
                    let value = path.value.observe().ok_or(ExecutionLimit::Paths)?;
                    let mut obligations = path.obligations;
                    if let Some(domain) = domain.clone() {
                        retain_required_integer_obligation(&mut obligations, assumptions, domain);
                    }
                    Ok(SpecIntegerPath {
                        value: value.into(),
                        facts: path.facts,
                        obligations,
                    })
                })
                .collect()
        }
        SpecIntegerExpression::Negate(inner) => evaluate_spec_integer_expression_paths_in(
            scope,
            inner,
            assumptions,
            budget,
        )
        .and_then(|paths| {
            let mut result = Vec::new();
            for mut path in paths {
                if crate::instrumentation::numeric_operation_work_exceeded(path.value.bits()) {
                    return Err(ExecutionLimit::Deadline);
                }
                path.value =
                    IntegerResult::operation(KernelIntegerOperator::Negate, vec![path.value]);
                result.push(path);
            }
            Ok(result)
        }),
        SpecIntegerExpression::Add(left, right) => evaluate_integer_binary_paths_in(
            scope,
            left,
            right,
            assumptions,
            budget,
            IntegerBinaryOperation::Add,
        ),
        SpecIntegerExpression::Subtract(left, right) => evaluate_integer_binary_paths_in(
            scope,
            left,
            right,
            assumptions,
            budget,
            IntegerBinaryOperation::Subtract,
        ),
        SpecIntegerExpression::Multiply(left, right) => evaluate_integer_binary_paths_in(
            scope,
            left,
            right,
            assumptions,
            budget,
            IntegerBinaryOperation::Multiply,
        ),
        SpecIntegerExpression::TruncatingQuotient(left, right) => evaluate_integer_binary_paths_in(
            scope,
            left,
            right,
            assumptions,
            budget,
            IntegerBinaryOperation::TruncatingQuotient,
        ),
        SpecIntegerExpression::TruncatingRemainder(left, right) => {
            evaluate_integer_binary_paths_in(
                scope,
                left,
                right,
                assumptions,
                budget,
                IntegerBinaryOperation::TruncatingRemainder,
            )
        }
        SpecIntegerExpression::RangeFold {
            index,
            initial,
            accumulator,
            item,
            body,
            names,
        } => {
            let index_paths =
                evaluate_spec_integer_range_fold_indices_in(scope, index, assumptions, budget)?;
            let mut result = Vec::new();
            for (index, index_facts, index_obligations) in index_paths {
                let index_assumptions =
                    assumptions_with_path_context(assumptions, &index_facts, &index_obligations);
                for initial_path in evaluate_spec_integer_expression_paths_in(
                    scope,
                    initial,
                    &index_assumptions,
                    budget,
                )? {
                    let Some((facts, obligations)) =
                        merge_execution_pure_facts_and_obligations_under(
                            &index_facts,
                            &index_obligations,
                            &initial_path.facts,
                            &initial_path.obligations,
                            assumptions,
                            &index_assumptions,
                        )
                    else {
                        continue;
                    };
                    let body_assumptions =
                        assumptions_with_path_context(assumptions, &facts, &obligations);
                    let (_, body_guard) = integer_range_fold_item_domain(&index, *item);
                    if integer_range_fold_index_is_empty(&index) {
                        // Keep one symbolic body value for fold capture and
                        // theorem shape, but do not let a concrete empty
                        // range make an unavailable load a live obligation.
                        // Symbolic-load mode preserves the load term while
                        // the half-open guard makes every body obligation
                        // vacuous.
                        let empty_body_assumptions =
                            body_assumptions.assume_proposition(body_guard.clone());
                        let body_paths = budget.with_integer_bindings(
                            &[
                                Some(*accumulator),
                                (index.kind == KernelFoldIndex::Integer).then_some(*item),
                            ],
                            &[
                                AlgebraicValue::Integer(IntegerTerm::var(*accumulator)),
                                AlgebraicValue::Integer(IntegerTerm::var(*item)),
                            ],
                            |budget| {
                                evaluate_spec_integer_expression_paths_in(
                                    scope,
                                    body,
                                    &empty_body_assumptions,
                                    budget,
                                )
                            },
                        )?;
                        // The fold of an empty range is its initial value
                        // whatever the body is, so the body's facts never
                        // decide the spelling.
                        let body_value = match body_paths.as_slice() {
                            [body_path] => Some(body_path.value.clone()),
                            _ => None,
                        };
                        if let Some(body_value) = body_value {
                            result.push(SpecIntegerPath {
                                value: IntegerResult::range_fold(
                                    index.clone(),
                                    initial_path.value.clone(),
                                    *accumulator,
                                    *item,
                                    body_value,
                                    names.clone(),
                                ),
                                facts,
                                obligations,
                            });
                        } else {
                            result.push(SpecIntegerPath {
                                value: initial_path.value.clone(),
                                facts,
                                obligations,
                            });
                        }
                        continue;
                    }
                    let body_assumptions = body_assumptions.assume_proposition(body_guard);
                    let body_paths = budget.with_integer_bindings(
                        &[
                            Some(*accumulator),
                            (index.kind == KernelFoldIndex::Integer).then_some(*item),
                        ],
                        &[
                            AlgebraicValue::Integer(IntegerTerm::var(*accumulator)),
                            AlgebraicValue::Integer(IntegerTerm::var(*item)),
                        ],
                        |budget| {
                            evaluate_spec_integer_expression_paths_in(
                                scope,
                                body,
                                &body_assumptions,
                                budget,
                            )
                        },
                    )?;
                    // A fold body is one symbolic iteration under its two
                    // binders.  Case splits are not universally valid for
                    // every item, so retain only a single non-branching path;
                    // unresolved alternatives are rejected rather than
                    // exporting one branch's assumptions to the fold.
                    let [body_path] = body_paths.as_slice() else {
                        budget.record_dropped_fold_body(body_paths.len(), None, *item);
                        continue;
                    };
                    {
                        // The fold body is under its accumulator/item binders.
                        // Its branch facts and definedness obligations therefore
                        // cannot be exported as ambient facts for the fold
                        // result.  Load-defining facts are represented by the
                        // registered state load itself and may be dropped;
                        // derived read equations also stay local; all other body facts
                        // must already be ambient.
                        if let Some(unavailable) = body_path.facts.iter().find(|fact| {
                            !fact.is_logical_read_equation()
                                && !assumptions.proves_exact(fact.proposition())
                                && !is_verified_load_variable_defining_fact(fact.proposition())
                        }) {
                            budget.record_dropped_fold_body(
                                1,
                                Some(unavailable.proposition().clone()),
                                *item,
                            );
                            continue;
                        }
                        let mut body_obligations = Vec::new();
                        for obligation in &body_path.obligations {
                            let Some(proposition) = drop_verified_load_definition_conjuncts(
                                obligation.proposition().clone(),
                            ) else {
                                continue;
                            };
                            let scoped = integer_range_fold_body_obligation(
                                proposition,
                                &index,
                                *accumulator,
                                *item,
                            )?;
                            body_obligations.push(obligation.clone().map_proposition(|_| scoped));
                        }
                        let Some((facts, obligations)) = merge_execution_pure_facts_and_obligations(
                            &facts,
                            &obligations,
                            &[],
                            &body_obligations,
                            assumptions,
                        ) else {
                            continue;
                        };
                        result.push(SpecIntegerPath {
                            value: IntegerResult::range_fold(
                                index.clone(),
                                initial_path.value.clone(),
                                *accumulator,
                                *item,
                                body_path.value.clone(),
                                names.clone(),
                            ),
                            facts,
                            obligations,
                        });
                    }
                }
            }
            Ok(result)
        }
    }
}

/// Removes only kernel-certified load definitions from a conjunction. The
/// defining equation is metadata for a registered load; its exact descriptor
/// has already been checked against the registry above. Other equalities,
/// including a tampered load definition, remain obligations.
fn drop_verified_load_definition_conjuncts(proposition: Proposition) -> Option<Proposition> {
    if is_verified_load_variable_defining_fact(&proposition) {
        return None;
    }
    match proposition {
        Proposition::And(left, right) => {
            let left = drop_verified_load_definition_conjuncts(*left);
            let right = drop_verified_load_definition_conjuncts(*right);
            match (left, right) {
                (Some(left), Some(right)) => {
                    Some(Proposition::And(Box::new(left), Box::new(right)))
                }
                (Some(proposition), None) | (None, Some(proposition)) => Some(proposition),
                (None, None) => None,
            }
        }
        proposition => Some(proposition),
    }
}

fn verified_load_obligation_without_definition(
    obligation: &ProofObligation,
) -> Option<ProofObligation> {
    let proposition = drop_verified_load_definition_conjuncts(obligation.proposition().clone())?;
    Some(obligation.clone().map_proposition(|_| proposition))
}

/// Build one existential branch while removing only exact registered
/// load definitions. The path facts and obligations can both contain the
/// same certified equation; loadability, range guards, and all user written
/// conditions remain in the conjunction.
#[cfg(test)]
pub(super) fn existential_body_branch(path: &SpecPropositionPath) -> Proposition {
    existential::ScopedExistentialBranch::from_path(path.clone()).into_checked_body()
}

/// Turn one non-branching body requirement into a requirement for every
/// iteration in the fold's half-open range.  The accumulator is quantified
/// only when the requirement actually contains a mathematical Integer with
/// that identity; the item is always quantified so an empty or reversed
/// range makes the body requirement vacuous.
fn integer_range_fold_body_obligation(
    proposition: Proposition,
    index: &IntegerFoldIndexResult,
    accumulator: Variable,
    item: Variable,
) -> ExecutionResult<Proposition> {
    let (item_sort, guard) = integer_range_fold_item_domain(index, item);
    let body = Proposition::Implies(Box::new(guard), Box::new(proposition.clone()));
    let body = crate::kernel::quantifiers::close_forall(Default::default(), item, item_sort, &body)
        .ok_or(ExecutionLimit::QuantifierDoesNotClose)?;
    if proposition_mentions_integer_variable(&proposition, accumulator) {
        crate::kernel::quantifiers::close_forall(
            Default::default(),
            accumulator,
            Sort::Integer,
            &body,
        )
        .ok_or(ExecutionLimit::QuantifierDoesNotClose)
    } else {
        Ok(body)
    }
}

fn integer_range_fold_item_domain(
    index: &IntegerFoldIndexResult,
    item: Variable,
) -> (Sort, Proposition) {
    index.item_domain(item)
}

fn integer_range_fold_index_is_empty(index: &IntegerFoldIndexResult) -> bool {
    index.is_empty()
}

fn integer_carrier_in_pointer(pointer: &Address, variable: Variable) -> bool {
    // Like an opaque algebraic application, a pointer call can carry the
    // accumulator through its arguments, and a loaded pointer through its
    // defining read's address. Retain the scope without expanding a shared
    // application or registry DAG once for every fold obligation.
    matches!(
        pointer.base,
        AddressBase::PureFunctionApplication(_) | AddressBase::Load(_) | AddressBase::SliceData(_)
    ) || integer_carrier_in_pointer_offset(&pointer.offset, variable)
}

fn integer_carrier_in_pointer_offset(offset: &AddressOffset, variable: Variable) -> bool {
    match offset.view() {
        OffsetView::Constant(_) => false,
        OffsetView::Variable(load) => {
            integer_carrier_in_bitvector(&OldMachineTerm::var(load), variable)
        }
        OffsetView::Add(left, right) => {
            integer_carrier_in_pointer_offset(left, variable)
                || integer_carrier_in_pointer_offset(right, variable)
        }
        OffsetView::Int32Scaled { index, .. } | OffsetView::Int64Scaled { index, .. } => {
            integer_carrier_in_machine_operand(index.operand_view(), variable)
        }
    }
}

fn integer_carrier_in_stored_offset(offset: &StoredPointerOffset, variable: Variable) -> bool {
    use crate::kernel::{KernelAddressOffset, SharedAddressOffset};
    let root = offset.root();
    !root.visit_root_while(|node| {
        let carries_integer = match node {
            KernelAddressOffset::Variable(load) => {
                integer_carrier_in_bitvector(&OldMachineTerm::var(*load), variable)
            }
            node => node.index().is_some_and(|index| {
                integer_carrier_in_machine_operand(
                    SharedAddressOffset::exact_index(index).operand_view(),
                    variable,
                )
            }),
        };
        !carries_integer
    })
}

fn integer_carrier_in_machine_operand(operand: MachineOperandView<'_>, variable: Variable) -> bool {
    if let Some(load) = operand.variable() {
        integer_carrier_in_bitvector(&OldMachineTerm::var(*load), variable)
    } else {
        // A composite can hide a registered read carrying the accumulator.
        operand.written_literal_bits().is_none()
    }
}

/// A registered load may use another registered load directly as an offset.
/// `scaled_values` intentionally reports only scaled bitvector payloads, so
/// it cannot see `Add(..., Variable(load))` or a direct `Variable(load)` leaf.
/// Keep this query conservative for those selected pointer leaves: retaining
/// the accumulator quantifier is sound, while expanding the registry here
/// would duplicate the checked carrier collector and reopen its DAG.
fn pointer_offset_contains_registered_load(offset: &AddressOffset) -> bool {
    match offset.view() {
        OffsetView::Constant(_) => false,
        OffsetView::Variable(variable) => crate::kernel::is_load_variable(&variable),
        OffsetView::Add(left, right) => {
            pointer_offset_contains_registered_load(left)
                || pointer_offset_contains_registered_load(right)
        }
        OffsetView::Int32Scaled { .. } | OffsetView::Int64Scaled { .. } => false,
    }
}

/// Use the checked carrier collector for ordinary machine payloads, then
/// inspect only a registered load's selected pointer.  The memory state is
/// deliberately never traversed.  Unknown registry entries are treated as a
/// dependency so a missing pointer cannot drop an accumulator quantifier.
fn integer_carrier_in_bitvector(term: &OldMachineTerm, variable: Variable) -> bool {
    let mut variables = BTreeSet::new();
    collect_bitvector_integer_variables(term, &mut variables);
    if variables.contains(&variable) {
        return true;
    }
    let Some(load) = term.written_variable() else {
        // The shared collector covers known Integer-to-machine payloads.  A
        // composite machine expression can still hide a registered load
        // whose pointer carries an Integer, so retain the scope rather than
        // returning an unsound negative for that opaque case.
        return !term.written_literal_bits().is_some();
    };
    if !crate::kernel::is_load_variable(load) {
        return false;
    }
    let Some((registered, pointer)) = crate::kernel::eval::registered_load_point_for_variable(load)
    else {
        return true;
    };
    if pointer_offset_contains_registered_load(&pointer.offset) {
        return true;
    }
    if pointer.offset.scaled_operands().iter().any(|value| {
        let operand = value.operand_view();
        if let Some(variable) = operand.variable() {
            crate::kernel::is_load_variable(variable)
        } else {
            operand.literal().is_none()
        }
    }) {
        // A nested registered load is an opaque pointer payload here.  Its
        // own selected address may carry the accumulator, so keep the scope
        // conservatively without expanding the registry DAG.
        return true;
    }
    let Some(kind) = crate::kernel::eval::registered_load_kind_for_variable(load) else {
        return true;
    };
    let selected_load =
        crate::kernel::KernelMemoryRead::at(registered, &pointer).written_scalar(kind);
    let mut pointer_variables = BTreeSet::new();
    collect_bitvector_integer_variables(&selected_load, &mut pointer_variables);
    if pointer_variables.contains(&variable) {
        true
    } else {
        // The shared collector intentionally does not expand registered
        // variables nested below an arbitrary machine expression.  Keep
        // those opaque payloads sound by retaining the accumulator scope;
        // direct registered roots above still get the precise pointer query.
        false
    }
}

fn integer_carrier_in_program_value(value: &ProgramValue, variable: Variable) -> bool {
    match value.numeric_value() {
        ProgramValue::PointerInteger(_) => unreachable!("numeric projection"),
        ProgramValue::Pointer(pointer) => {
            pointer
                .pointers()
                .any(|address| integer_carrier_in_pointer(address, variable))
                || pointer
                    .metadata_operands()
                    .any(|count| integer_carrier_in_machine_operand(count, variable))
                || pointer.bounds().is_some_and(|bounds| {
                    integer_carrier_in_machine_operand(
                        MachineOperandView::from(bounds.width()),
                        variable,
                    )
                })
        }
        ProgramValue::Parameter(term) => integer_carrier_in_algebraic(term, variable),
        ProgramValue::Void => false,
        value @ (ProgramValue::Int8(_)
        | ProgramValue::UInt8(_)
        | ProgramValue::Int16(_)
        | ProgramValue::UInt16(_)
        | ProgramValue::Int32(_)
        | ProgramValue::UInt32(_)
        | ProgramValue::Int64(_)
        | ProgramValue::UInt64(_)
        | ProgramValue::Int128(_)
        | ProgramValue::UInt128(_)) => {
            let (_, word) = value
                .written_integer_operand()
                .expect("retained integer operand");
            integer_carrier_in_machine_operand(word, variable)
        }
        ProgramValue::Bool(term) => integer_carrier_in_bitvector(term.old_form(), variable),
        ProgramValue::Float32(term) => integer_carrier_in_bitvector(term.old_form(), variable),
        ProgramValue::Float64(term) => integer_carrier_in_bitvector(term.old_form(), variable),
    }
}

fn integer_carrier_in_stored_program_value(value: &StoredProgramValue, variable: Variable) -> bool {
    if let Some(word) = value.machine_word(MachineIntegerType::UInt64) {
        return integer_carrier_in_machine_operand(word, variable);
    }
    integer_carrier_in_program_value(value.old_form(), variable)
}

fn integer_carrier_in_integer(term: &IntegerTerm, variable: Variable) -> bool {
    match term {
        IntegerTerm::Constant(_) => false,
        IntegerTerm::Variable(candidate) => *candidate == variable,
        IntegerTerm::Machine(machine) => {
            let view = machine.operand_view();
            if let Some(load) = view.variable() {
                integer_carrier_in_bitvector(&OldMachineTerm::var(*load), variable)
            } else {
                // The existing conservative rule keeps every composite carrier.
                // Only a literal can be discarded here; inspecting descendants
                // first cannot improve this answer and re-walks growing DAGs.
                view.literal().is_none()
            }
        }
        // A composite Integer payload may contain a registered machine load
        // hidden below the shared carrier collector.  Preserve soundness
        // conservatively rather than recursively duplicating the full term
        // language here.
        IntegerTerm::Negate(_)
        | crate::kernel::binary_integer_term!(_, _)
        | IntegerTerm::PureFunctionApplication(_)
        | IntegerTerm::AlgebraicMatch { .. }
        | IntegerTerm::If { .. }
        | IntegerTerm::RangeFold { .. } => true,
    }
}

fn integer_carrier_in_algebraic(value: &AlgebraicTerm, _variable: Variable) -> bool {
    match &value.node {
        AlgebraicTermNode::Variable(_) => false,
        // Algebraic values are immutable DAG payloads and may contain
        // registered loads through constructor fields, match bindings, or
        // pure-function arguments.  A full recursive scan here would repeat
        // shared branches for every fold obligation.  Keep the dependency
        // sound with one conservative answer for every non-atomic payload.
        AlgebraicTermNode::Constructor { .. }
        | AlgebraicTermNode::Match { .. }
        | AlgebraicTermNode::If { .. }
        | AlgebraicTermNode::MemoryLoad { .. }
        | AlgebraicTermNode::PureFunctionApplication { .. } => true,
    }
}

fn sequence_contains_integer_variable(sequence: &SequenceTerm, variable: Variable) -> bool {
    match sequence.node.as_ref() {
        SequenceTermNode::Literal(values) => values
            .iter()
            .any(|value| integer_carrier_in_program_value(value, variable)),
        // Sequence concatenations are shared DAGs.  Their elements can carry
        // a registered pointer load, so preserving the accumulator scope for
        // the opaque composite is the bounded, sound choice.
        SequenceTermNode::Concat(_, _) => true,
    }
}

/// The fold evaluator only needs this typed query for the accumulator.  The
/// general proposition collector deliberately combines carriers for source
/// freshness, which would confuse an Integer accumulator with an Int32 item
/// carrying the same numeric identity.  Keep the query narrow and
/// conservative for unsupported proposition payloads: an uncertain payload
/// causes the extra Integer quantifier, never an under-quantified obligation.
fn proposition_mentions_integer_variable(proposition: &Proposition, variable: Variable) -> bool {
    fn term_contains(term: &Term, variable: Variable) -> bool {
        match term {
            Term::Integer(term) => integer_carrier_in_integer(term.old_form(), variable),
            Term::Bitvector32(term) => integer_carrier_in_bitvector(term.old_form(), variable),
            Term::Condition(condition) => condition_contains(condition, variable),
            Term::ProgramValue(value) => integer_carrier_in_stored_program_value(value, variable),
            Term::Sequence(sequence) => sequence_contains_integer_variable(sequence, variable),
            Term::PointerOffset(offset) => integer_carrier_in_stored_offset(offset, variable),
            Term::Algebraic(value) => integer_carrier_in_algebraic(value.old_form(), variable),
            // A state may carry a mathematical machine conversion in a
            // nested local.  Keep this conservative
            // rather than silently dropping the accumulator scope; memory
            // states themselves remain opaque below.
            Term::ExecutionState(_) => true,
            Term::ArrayReadPoint(_) => false,
        }
    }

    fn condition_contains(field: &crate::kernel::StoredConditionTerm, variable: Variable) -> bool {
        field.producer_view().any_dependency_leaf(|leaf| {
            if leaf.constant().is_some() {
                return false;
            }
            if let Some((_, operands)) =
                crate::kernel::machine_integer::comparison::written_integer_comparison(leaf)
            {
                return operands
                    .iter()
                    .any(|operand| integer_carrier_in_integer(operand, variable));
            }
            if let Some((_, operands)) = leaf.machine_arguments() {
                return operands.into_iter().any(|operand| {
                    if let MachineOperandView::Shared(root) = operand
                        && matches!(
                            root.node(),
                            KernelTermNode::MachineCast { .. }
                                | KernelTermNode::IntegerToMachine { .. }
                                | KernelTermNode::BoolCast { .. }
                                | KernelTermNode::MachineIf { .. }
                        )
                    {
                        // The written carrier check keeps every composite in
                        // scope even if its Integer-variable scan finds no
                        // match. These roots need no scan or native output.
                        return true;
                    }
                    integer_carrier_in_bitvector(&operand.written_predicate_operand(), variable)
                });
            }
            if let Some(predicate) = leaf.float_predicate() {
                return predicate.operands().any(|operand| {
                    integer_carrier_in_bitvector(
                        operand.written_operand().expect("float operand"),
                        variable,
                    )
                });
            }
            if let Some(sides) = leaf.written_algebraic_equality() {
                return sides
                    .into_iter()
                    .any(|side| integer_carrier_in_algebraic(side, variable));
            }
            // An opaque call argument can carry the variable.
            leaf.call_name().is_some()
                || leaf.pointer_equality().is_some_and(|pair| {
                    pair.with_written(|pair| predicate_contains(pair, variable))
                })
        })
    }

    fn predicate_contains(
        pair: crate::kernel::WrittenPointerEquality<'_>,
        variable: Variable,
    ) -> bool {
        match pair {
            crate::kernel::WrittenPointerEquality::Pointer([left, right]) => {
                left.pointers()
                    .chain(right.pointers())
                    .any(|p| integer_carrier_in_pointer(p, variable))
                    || left
                        .metadata_operands()
                        .chain(right.metadata_operands())
                        .any(|count| integer_carrier_in_machine_operand(count, variable))
            }

            crate::kernel::WrittenPointerEquality::Offset([left, right]) => {
                integer_carrier_in_pointer_offset(left, variable)
                    || integer_carrier_in_pointer_offset(right, variable)
            }
            crate::kernel::WrittenPointerEquality::Address([left, right]) => {
                integer_carrier_in_pointer(left, variable)
                    || integer_carrier_in_pointer(right, variable)
            }
        }
    }

    match proposition {
        Proposition::Equal(left, right) => {
            term_contains(left, variable) || term_contains(right, variable)
        }
        Proposition::SequenceMembership { element, sequence } => {
            integer_carrier_in_stored_program_value(element, variable)
                || sequence_contains_integer_variable(sequence, variable)
        }
        Proposition::ConditionIs(condition, _) => condition_contains(condition, variable),
        Proposition::Predicate { arguments, .. } => {
            arguments.iter().any(|term| term_contains(term, variable))
        }
        Proposition::MemoryLoads {
            pointer, outcome, ..
        } => {
            integer_carrier_in_pointer(pointer, variable)
                || matches!(outcome, ExpressionOutcome::Value(value) if integer_carrier_in_stored_program_value(value, variable))
        }
        Proposition::MemoryCanStore { pointer, .. } => {
            integer_carrier_in_pointer(pointer, variable)
        }
        Proposition::MemoryReadDefined { pointer, .. } => {
            integer_carrier_in_pointer(pointer, variable)
        }
        Proposition::MemoryLoadable { base, bytes, .. } => {
            integer_carrier_in_bitvector(bytes.old_form(), variable)
                || integer_carrier_in_pointer(base, variable)
        }
        Proposition::And(left, right)
        | Proposition::Or(left, right)
        | Proposition::Implies(left, right) => {
            proposition_mentions_integer_variable(left, variable)
                || proposition_mentions_integer_variable(right, variable)
        }
        Proposition::Not(body) => proposition_mentions_integer_variable(body, variable),
        Proposition::ForAll {
            var, sort, body, ..
        }
        | Proposition::Exists {
            var, sort, body, ..
        } => {
            (**var != variable || *sort != Sort::Integer)
                && proposition_mentions_integer_variable(body, variable)
        }
        // These proposition forms can contain machine payloads in their C
        // state/outcome terms.  A conservative answer prevents dropping a
        // needed accumulator scope, while SymbolicMemory remains intentionally
        // opaque in the explicit forms above.
        _ => true,
    }
}

fn evaluate_spec_integer_range_fold_indices_in(
    scope: SpecScope<'_>,
    index: &SpecIntegerRangeFoldIndex,
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Vec<(IntegerFoldIndexResult, ExecutionFacts, Vec<ProofObligation>)>> {
    match index {
        SpecIntegerRangeFoldIndex::Int32 { start, end }
        | SpecIntegerRangeFoldIndex::UInt64 { start, end } => {
            let unsigned64 = matches!(index, SpecIntegerRangeFoldIndex::UInt64 { .. });
            let mut result = Vec::new();
            for start_path in evaluate_spec_expression_paths_with_algebraic_bindings_in(
                scope,
                start,
                assumptions,
                budget,
            )? {
                let start_assumptions = assumptions_with_path_context(
                    assumptions,
                    &start_path.facts,
                    &start_path.obligations,
                );
                for end_path in evaluate_spec_expression_paths_with_algebraic_bindings_in(
                    scope,
                    end,
                    &start_assumptions,
                    budget,
                )? {
                    let Some((facts, obligations)) =
                        merge_execution_pure_facts_and_obligations_under(
                            &start_path.facts,
                            &start_path.obligations,
                            &end_path.facts,
                            &end_path.obligations,
                            assumptions,
                            &start_assumptions,
                        )
                    else {
                        continue;
                    };
                    // Keep the selected typed roots, including their producer payloads.
                    let kind = if unsigned64 {
                        KernelFoldIndex::UInt64
                    } else {
                        KernelFoldIndex::Int32
                    };
                    let expected = if unsigned64 {
                        ProgramType::UInt64
                    } else {
                        ProgramType::Int32
                    };
                    if start_path.value.program_type() != expected
                        || end_path.value.program_type() != expected
                    {
                        continue;
                    }
                    let index = IntegerFoldIndexResult {
                        kind,
                        bounds: [
                            start_path.value.common_operand(),
                            end_path.value.common_operand(),
                        ],
                    };
                    result.push((index, facts, obligations));
                }
            }
            Ok(result)
        }
        SpecIntegerRangeFoldIndex::Integer { start, end } => {
            let mut result = Vec::new();
            for start_path in
                evaluate_spec_integer_expression_paths_in(scope, start, assumptions, budget)?
            {
                let start_assumptions = assumptions_with_path_context(
                    assumptions,
                    &start_path.facts,
                    &start_path.obligations,
                );
                for end_path in evaluate_spec_integer_expression_paths_in(
                    scope,
                    end,
                    &start_assumptions,
                    budget,
                )? {
                    let Some((facts, obligations)) =
                        merge_execution_pure_facts_and_obligations_under(
                            &start_path.facts,
                            &start_path.obligations,
                            &end_path.facts,
                            &end_path.obligations,
                            assumptions,
                            &start_assumptions,
                        )
                    else {
                        continue;
                    };
                    result.push((
                        IntegerFoldIndexResult {
                            kind: KernelFoldIndex::Integer,
                            bounds: [
                                start_path.value.clone().into_kernel(),
                                end_path.value.into_kernel(),
                            ],
                        },
                        facts,
                        obligations,
                    ));
                }
            }
            Ok(result)
        }
    }
}

fn evaluate_spec_integer_comparison_operand_in(
    scope: SpecScope<'_>,
    expression: &SpecIntegerExpression,
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Vec<SpecIntegerPath>> {
    if !budget.checked_reads
        && !budget.machine_result_production_disabled
        && let SpecIntegerExpression::If {
            condition,
            then_branch,
            else_branch,
        } = expression
        && simple_integer_if_arm(then_branch)
        && simple_integer_if_arm(else_branch)
        && super::functions::spec_proposition_is_state_independent(condition)
    {
        budget.consume_expression_step()?;
        return evaluate_spec_integer_if_paths_in(
            scope,
            condition,
            then_branch,
            else_branch,
            assumptions,
            budget,
            true,
        );
    }
    evaluate_spec_integer_expression_paths_in(scope, expression, assumptions, budget)
}

// The retained-root test is shared with rewriting. Also check the written arm
// here: a condition simplified during evaluation could otherwise qualify as
// a literal depending on the facts in scope.

fn evaluate_spec_integer_algebraic_match_paths_in(
    scope: SpecScope<'_>,
    scrutinee: &SpecAlgebraicExpression,
    arms: &[SpecIntegerMatchArm],
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Vec<SpecIntegerPath>> {
    let scrutinee_paths =
        evaluate_spec_algebraic_at_state_with_bindings_in(scope, scrutinee, assumptions, budget)?;
    let mut result = Vec::new();
    for scrutinee_path in scrutinee_paths {
        let mut facts = scrutinee_path.facts;
        let mut obligations = scrutinee_path.obligations;
        if arms.len() != scrutinee_path.value.algebraic_type().variants.len()
            || scrutinee_path
                .value
                .algebraic_type()
                .variants
                .iter()
                .any(|schema| arms.iter().filter(|arm| arm.variant == schema.name).count() != 1)
            || arms.iter().any(|arm| {
                scrutinee_path
                    .value
                    .algebraic_type()
                    .variants
                    .iter()
                    .find(|schema| schema.name == arm.variant)
                    .is_none_or(|schema| !spec_integer_match_arm_is_well_formed(schema, arm))
            })
        {
            return Err(ExecutionLimit::Paths);
        }
        let mut lowered_arms = Vec::with_capacity(arms.len());
        let binder_level = budget.match_binder_level();
        for arm in arms {
            budget.restore_match_binder_level(binder_level);
            let schema = scrutinee_path
                .value
                .algebraic_type()
                .variants
                .iter()
                .find(|schema| schema.name == arm.variant)
                .ok_or(ExecutionLimit::Paths)?;
            let bindings = symbolic_algebraic_match_binders_in(
                scrutinee_path.value.algebraic_type(),
                schema,
                budget,
            )?;
            let mut body_scope = bindings::Scope::new(scope, arm.bindings.iter());
            for (binding, value) in arm.bindings.iter().zip(&bindings) {
                body_scope.bind_native_field(binding, value);
            }
            let body_assumptions = assumptions_with_path_context(assumptions, &facts, &obligations);
            let mut body_paths =
                budget.with_integer_bindings(&arm.binding_variables, &bindings, |budget| {
                    evaluate_spec_integer_expression_paths_in(
                        body_scope.as_scope(),
                        &arm.body,
                        &body_assumptions,
                        budget,
                    )
                })?;
            let Some(body_path) = body_paths.pop() else {
                return Err(ExecutionLimit::Paths);
            };
            if !body_paths.is_empty()
                || body_path.facts.has_path_conditions()
                || !body_path.obligations.is_empty()
            {
                return Err(ExecutionLimit::Paths);
            }
            let mut integer_replacements = BTreeMap::new();
            for ((surface, binding_type), symbolic) in arm
                .binding_variables
                .iter()
                .zip(&arm.binding_types)
                .zip(&bindings)
            {
                if binding_type != &AlgebraicValueType::Integer {
                    continue;
                }
                let Some(surface) = surface else {
                    return Err(ExecutionLimit::Paths);
                };
                let AlgebraicValue::Integer(IntegerTerm::Variable(symbolic)) = symbolic else {
                    return Err(ExecutionLimit::Paths);
                };
                if integer_replacements
                    .insert(*surface, IntegerTerm::var(*symbolic))
                    .is_some()
                {
                    return Err(ExecutionLimit::Paths);
                }
            }
            let body = rewrite_integer_match_typed_body(
                body_path.value.into_native_compat(),
                &BTreeMap::new(),
                &integer_replacements,
                &BTreeMap::new(),
            )
            .ok_or(ExecutionLimit::Paths)?;
            lowered_arms.push(KernelMatchArm::import(
                &mut KernelTermImport::default(),
                &arm.variant,
                &bindings,
                IntegerResult::from(body).into_kernel(),
                &crate::kernel::BindingNames::bindings(&arm.bindings),
            ));
        }
        budget.restore_match_binder_level(binder_level);
        // A constructor scrutinee keeps the match as written; checking
        // selects its arm.
        let matched = KernelMatch::new(
            KernelType::Integer,
            scrutinee_path.value.clone().into_kernel(),
            lowered_arms,
        )
        .map_err(|_| ExecutionLimit::Paths)?;
        let value = IntegerResult::from_kernel(matched.into_term());
        result.push(SpecIntegerPath {
            value,
            facts: std::mem::take(&mut facts),
            obligations: std::mem::take(&mut obligations),
        });
    }
    Ok(result)
}

fn spec_integer_match_arm_is_well_formed(
    schema: &AlgebraicVariantType,
    arm: &SpecIntegerMatchArm,
) -> bool {
    if schema.fields != arm.binding_types
        || schema.fields.len() != arm.bindings.len()
        || arm.binding_variables.len() != arm.bindings.len()
    {
        return false;
    }
    let mut names = BTreeSet::new();
    let mut integer_variables = BTreeSet::new();
    arm.bindings.iter().all(|name| names.insert(name))
        && arm
            .binding_variables
            .iter()
            .zip(&arm.binding_types)
            .all(|(variable, binding_type)| {
                if binding_type == &AlgebraicValueType::Integer {
                    variable.is_some_and(|variable| integer_variables.insert(variable))
                } else {
                    variable.is_none()
                }
            })
}

#[cfg(test)]
mod integer_match_metadata_tests;

fn rewrite_integer_match_typed_body(
    body: IntegerTerm,
    program_replacements: &BTreeMap<
        Variable,
        crate::kernel::proof::term_rewrite::TypedProgramValueReplacement,
    >,
    integer_replacements: &BTreeMap<Variable, IntegerTerm>,
    algebraic_replacements: &BTreeMap<Variable, AlgebraicTerm>,
) -> Option<IntegerTerm> {
    let mut rewrite = crate::kernel::proof::term_rewrite::TermRewrite::for_typed_variables(
        program_replacements,
        integer_replacements,
        algebraic_replacements,
    );
    let rewritten = rewrite.term(&Term::Integer(body.into()));
    if rewrite.refusal().is_some() {
        return None;
    }
    let Term::Integer(value) = rewritten else {
        return None;
    };
    Some(value.into_native_compat())
}

fn evaluate_integer_binary_paths_in(
    scope: SpecScope<'_>,
    left: &SpecIntegerExpression,
    right: &SpecIntegerExpression,
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
    operation: IntegerBinaryOperation,
) -> ExecutionResult<Vec<SpecIntegerPath>> {
    let left_paths = evaluate_spec_integer_expression_paths_in(scope, left, assumptions, budget)?;
    let mut result = Vec::new();
    for left_path in left_paths {
        let path_assumptions =
            assumptions_with_path_context(assumptions, &left_path.facts, &left_path.obligations);
        for right_path in
            evaluate_spec_integer_expression_paths_in(scope, right, &path_assumptions, budget)?
        {
            let Some((facts, mut obligations)) = merge_execution_pure_facts_and_obligations_under(
                &left_path.facts,
                &left_path.obligations,
                &right_path.facts,
                &right_path.obligations,
                assumptions,
                &path_assumptions,
            ) else {
                continue;
            };
            let left_bits = left_path.value.bits();
            let right_bits = right_path.value.bits();
            let work = match operation {
                IntegerBinaryOperation::Multiply
                | IntegerBinaryOperation::TruncatingQuotient
                | IntegerBinaryOperation::TruncatingRemainder => {
                    left_bits.saturating_mul(right_bits)
                }
                IntegerBinaryOperation::Add | IntegerBinaryOperation::Subtract => {
                    left_bits.saturating_add(right_bits)
                }
            };
            if crate::instrumentation::numeric_operation_work_exceeded(work) {
                return Err(ExecutionLimit::Deadline);
            }
            if matches!(
                operation,
                IntegerBinaryOperation::TruncatingQuotient
                    | IntegerBinaryOperation::TruncatingRemainder
            ) {
                let nonzero = crate::kernel::IntegerComparisonOperator::NotEqual.condition(
                    right_path.value.clone().into_native_compat(),
                    IntegerTerm::constant_i64(0),
                );
                retain_required_integer_obligation(
                    &mut obligations,
                    &path_assumptions,
                    Proposition::condition_is(nonzero, true),
                );
            }
            let operator = match operation {
                IntegerBinaryOperation::Add => KernelIntegerOperator::Add,
                IntegerBinaryOperation::Subtract => KernelIntegerOperator::Subtract,
                IntegerBinaryOperation::Multiply => KernelIntegerOperator::Multiply,
                IntegerBinaryOperation::TruncatingQuotient => {
                    KernelIntegerOperator::TruncatingQuotient
                }
                IntegerBinaryOperation::TruncatingRemainder => {
                    KernelIntegerOperator::TruncatingRemainder
                }
            };
            let value =
                IntegerResult::operation(operator, vec![left_path.value.clone(), right_path.value]);
            result.push(SpecIntegerPath {
                value,
                facts,
                obligations,
            });
        }
    }
    Ok(result)
}

#[derive(Clone, Copy)]
enum IntegerBinaryOperation {
    Add,
    Subtract,
    Multiply,
    TruncatingQuotient,
    TruncatingRemainder,
}

fn lower_spec_algebraic_comparison_at_state_in(
    scope: SpecScope<'_>,
    left: &SpecAlgebraicExpression,
    equal: bool,
    right: &SpecAlgebraicExpression,
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Vec<SpecPropositionPath>> {
    let mut paths = Vec::new();
    let share_operand = left == right
        && super::functions::spec_algebraic_expression_is_obligation_free(left)
        && super::functions::spec_algebraic_expression_is_state_independent(left);
    for left_path in
        evaluate_spec_algebraic_comparison_operand_in(scope, left, assumptions, budget)?
    {
        let right_assumptions =
            assumptions_with_path_context(assumptions, &left_path.facts, &left_path.obligations);
        let right_paths = if share_operand {
            // A second evaluation of the same match would mint different arm
            // binders. Both operand occurrences can share this evaluation.
            vec![SpecAlgebraicPath {
                value: left_path.value.clone(),
                facts: Vec::new().into(),
                obligations: Vec::new(),
            }]
        } else {
            evaluate_spec_algebraic_comparison_operand_in(scope, right, &right_assumptions, budget)?
        };
        for right_path in right_paths {
            if left_path.value.algebraic_type() != right_path.value.algebraic_type() {
                continue;
            }
            let Some((facts, obligations)) = merge_execution_pure_facts_and_obligations_under(
                &left_path.facts,
                &left_path.obligations,
                &right_path.facts,
                &right_path.obligations,
                assumptions,
                &right_assumptions,
            ) else {
                continue;
            };
            let equality = Proposition::Equal(
                algebraic_output(left_path.value.root().clone()),
                algebraic_output(right_path.value.into_kernel()),
            );
            paths.push(SpecPropositionPath {
                conjuncts: None,
                introductions: if equal {
                    Vec::new()
                } else {
                    vec![LoweringIntroduction::ComparisonNegation]
                },
                proposition: if equal {
                    equality
                } else {
                    Proposition::Not(Box::new(equality))
                },
                facts,
                obligations,
            });
        }
    }
    Ok(paths)
}

fn evaluate_spec_algebraic_comparison_operand_in(
    scope: SpecScope<'_>,
    expression: &SpecAlgebraicExpression,
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Vec<SpecAlgebraicPath>> {
    if !budget.checked_reads
        && !budget.machine_result_production_disabled
        && let SpecAlgebraicExpressionNode::If {
            condition,
            then_branch,
            else_branch,
        } = &expression.node
        && simple_algebraic_if_arm(then_branch)
        && simple_algebraic_if_arm(else_branch)
        && super::functions::spec_proposition_is_state_independent(condition)
    {
        budget.consume_expression_step()?;
        return evaluate_spec_algebraic_if_paths_in(
            scope,
            &expression.algebraic_type,
            condition,
            then_branch,
            else_branch,
            assumptions,
            budget,
            true,
        );
    }
    evaluate_spec_algebraic_at_state_with_bindings_in(scope, expression, assumptions, budget)
}

#[cfg(test)]
fn evaluate_spec_algebraic_at_state_in(
    state: &ExecutionState,
    expression: &SpecAlgebraicExpression,
    loop_entry_state: Option<&ExecutionState>,
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Vec<SpecAlgebraicPath>> {
    evaluate_spec_algebraic_at_state_with_bindings_in(
        SpecScope::unbound(state, loop_entry_state),
        expression,
        assumptions,
        budget,
    )
}

fn evaluate_spec_algebraic_at_state_with_bindings_in(
    scope: SpecScope<'_>,
    expression: &SpecAlgebraicExpression,
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Vec<SpecAlgebraicPath>> {
    budget.consume_expression_step()?;
    // Keep recursive pure calls outside the larger constructor/match evaluator's
    // stack frame. The same expression step and path rules apply to both routes.
    if let SpecAlgebraicExpressionNode::PureFunctionApplication { name, arguments } =
        &expression.node
    {
        evaluate_spec_algebraic_call_in(
            scope,
            &expression.algebraic_type,
            name,
            arguments,
            assumptions,
            budget,
        )
    } else {
        evaluate_spec_algebraic_non_call_in(scope, expression, assumptions, budget)
    }
}

fn evaluate_spec_algebraic_call_in(
    scope: SpecScope<'_>,
    algebraic_type: &AlgebraicType,
    name: &str,
    arguments: &[SpecPureFunctionArgument],
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Vec<SpecAlgebraicPath>> {
    let mut paths = vec![(Vec::new(), ExecutionFacts::new(), Vec::new())];
    for argument in arguments {
        let mut next = Vec::new();
        for (values, facts, obligations) in paths {
            let path_assumptions = assumptions_with_path_context(assumptions, &facts, &obligations);
            let argument_paths = if let SpecPureFunctionArgument::Algebraic(expression) = argument {
                evaluate_spec_algebraic_argument_paths_in(
                    scope,
                    expression,
                    &path_assumptions,
                    budget,
                )?
            } else {
                evaluate_spec_pure_function_argument_paths_in(
                    scope,
                    argument,
                    &path_assumptions,
                    budget,
                )?
            };
            let mut argument_paths = argument_paths.into_iter().peekable();
            let mut prefix = Some(values);
            while let Some(argument_path) = argument_paths.next() {
                let Some((merged_facts, merged_obligations)) =
                    merge_execution_pure_facts_and_obligations_under(
                        &facts,
                        &obligations,
                        &argument_path.facts,
                        &argument_path.obligations,
                        assumptions,
                        &path_assumptions,
                    )
                else {
                    continue;
                };
                let mut values = if argument_paths.peek().is_none() {
                    prefix.take().expect("last call path owns its prefix")
                } else {
                    prefix.as_ref().unwrap().clone()
                };
                values.push(argument_path.value);
                next.push((values, merged_facts, merged_obligations));
            }
        }
        paths = next;
    }
    Ok(paths
        .into_iter()
        .map(|(arguments, facts, mut obligations)| {
            if name == "to_nat"
                && let Some(SpecCallArgument::Native(PureFunctionArgument::Integer(value))) =
                    arguments.first()
            {
                let nonnegative = crate::kernel::IntegerComparisonOperator::GreaterEqual.condition(
                    value.as_ref().clone(),
                    crate::kernel::IntegerTerm::Constant(0.into()),
                );
                let required = Proposition::condition_is(nonnegative, true);
                if super::check_nat_integer_law("click::nat::to_integer_nonnegative", &required)
                    .is_none()
                {
                    retain_required_integer_obligation(&mut obligations, assumptions, required);
                }
            }
            SpecAlgebraicPath {
                value: if budget.machine_result_production_disabled {
                    AlgebraicTerm {
                        algebraic_type: algebraic_type.clone(),
                        node: AlgebraicTermNode::PureFunctionApplication {
                            name: name.to_owned(),
                            arguments: call_arguments(arguments),
                        },
                    }
                    .into()
                } else {
                    AlgebraicResult::Shared(KernelTerm::algebraic_call(
                        algebraic_type.clone(),
                        name.to_owned(),
                        arguments
                            .into_iter()
                            .map(SpecCallArgument::into_typed_call_operand)
                            .collect(),
                    ))
                },
                facts,
                obligations,
            }
        })
        .collect())
}

fn evaluate_spec_algebraic_non_call_in(
    scope: SpecScope<'_>,
    expression: &SpecAlgebraicExpression,
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Vec<SpecAlgebraicPath>> {
    let state = scope.state;
    let loop_entry_state = scope.loop_entry_state;
    let algebraic_bindings = scope.algebraic_bindings;
    match &expression.node {
        SpecAlgebraicExpressionNode::ResourceField(projection) => {
            let retained_state = if projection.at_entry {
                loop_entry_state.ok_or(ExecutionLimit::Paths)?
            } else {
                state
            };
            let (instance, index) = retained_state
                .projected_resource_field(
                    projection.identity,
                    &projection.children,
                    projection.field_index,
                    projection.field_name.as_deref(),
                )
                .ok_or(ExecutionLimit::ResourceFieldInstanceUnavailable)?;
            crate::kernel::eval::typed_reads::record_field(instance, index);
            if let Some(root) = instance.fields().retained_algebraic(index) {
                if root.ty() != &KernelType::Algebraic(expression.algebraic_type.clone()) {
                    return Err(ExecutionLimit::Paths);
                }
                let value = if budget.machine_result_production_disabled {
                    AlgebraicResult::Imported(root.clone())
                } else {
                    AlgebraicResult::Shared(root.clone())
                };
                return Ok(vec![SpecAlgebraicPath {
                    value,
                    facts: vec![].into(),
                    obligations: vec![],
                }]);
            }
            let Some(crate::kernel::ResourceFieldValue::Algebraic(value)) =
                instance.fields().get(index)
            else {
                return Err(ExecutionLimit::ResourceFieldInstanceUnavailable);
            };
            if value.algebraic_type != expression.algebraic_type {
                return Err(ExecutionLimit::Paths);
            }
            Ok(vec![SpecAlgebraicPath {
                value: AlgebraicResult::retain_native(
                    value.clone(),
                    !budget.machine_result_production_disabled,
                ),
                facts: vec![].into(),
                obligations: vec![],
            }])
        }
        SpecAlgebraicExpressionNode::Variable(variable) => Ok(vec![SpecAlgebraicPath {
            value: AlgebraicResult::retain_native(
                AlgebraicTerm {
                    algebraic_type: expression.algebraic_type.clone(),
                    node: AlgebraicTermNode::Variable(*variable),
                },
                !budget.machine_result_production_disabled,
            ),
            facts: Vec::new().into(),
            obligations: Vec::new(),
        }]),
        SpecAlgebraicExpressionNode::ProgramValue(value) => {
            let mut paths = Vec::new();
            for path in evaluate_spec_expression_paths_with_algebraic_bindings_in(
                scope,
                value,
                assumptions,
                budget,
            )? {
                let value = if !budget.machine_result_production_disabled {
                    AlgebraicResult::Shared(path.value.algebraic().ok_or(ExecutionLimit::Paths)?)
                } else {
                    let ProgramValue::Parameter(term) = path.value.into_native() else {
                        return Err(ExecutionLimit::Paths);
                    };
                    AlgebraicResult::from(*term)
                };
                if value.algebraic_type() != &expression.algebraic_type {
                    return Err(ExecutionLimit::Paths);
                }
                paths.push(SpecAlgebraicPath {
                    value,
                    facts: path.facts,
                    obligations: path.obligations,
                });
            }
            Ok(paths)
        }
        SpecAlgebraicExpressionNode::Binding(name) => {
            if let Some(root) = scope.values.and_then(|values| values.get(&name.into())) {
                if root.ty() != &KernelType::Algebraic(expression.algebraic_type.clone()) {
                    return Err(ExecutionLimit::Paths);
                }
                return Ok(vec![SpecAlgebraicPath {
                    value: AlgebraicResult::Shared(root.clone()),
                    facts: ExecutionFacts::new(),
                    obligations: Vec::new(),
                }]);
            }
            let Some(value) = algebraic_bindings.get(name) else {
                return Err(ExecutionLimit::Paths);
            };
            if value.algebraic_type != expression.algebraic_type {
                return Err(ExecutionLimit::Paths);
            }
            Ok(vec![SpecAlgebraicPath {
                value: AlgebraicResult::retain_native(
                    value.clone(),
                    !budget.machine_result_production_disabled,
                ),
                facts: Vec::new().into(),
                obligations: Vec::new(),
            }])
        }
        SpecAlgebraicExpressionNode::If {
            condition,
            then_branch,
            else_branch,
        } => evaluate_spec_algebraic_if_paths_in(
            scope,
            &expression.algebraic_type,
            condition,
            then_branch,
            else_branch,
            assumptions,
            budget,
            false,
        ),
        SpecAlgebraicExpressionNode::Match { scrutinee, arms } => {
            if !spec_algebraic_result_match_arms_are_well_formed(&scrutinee.algebraic_type, arms) {
                return Err(ExecutionLimit::Paths);
            }
            let mut result = Vec::new();
            let mut pure_match = None;
            for scrutinee_path in evaluate_spec_algebraic_at_state_with_bindings_in(
                scope,
                scrutinee,
                assumptions,
                budget,
            )? {
                let known_constructor = scrutinee_path.value.is_constructor();
                // A constructor scrutinee keeps the match as written wherever
                // its arms have a retained form; checking selects its arm.
                let retain_known = known_constructor
                    && (budget.in_pure_algebraic_match
                        || *pure_match.get_or_insert_with(|| {
                            super::functions::spec_algebraic_match_can_retain_arms(expression)
                                && super::functions::spec_algebraic_expression_is_state_independent(
                                    expression,
                                )
                        }));
                if retain_known || !known_constructor {
                    let mut lowered_arms = Vec::with_capacity(arms.len());
                    let facts = scrutinee_path.facts.clone();
                    let obligations = scrutinee_path.obligations.clone();
                    let binder_level = budget.match_binder_level();
                    for arm in arms {
                        budget.restore_match_binder_level(binder_level);
                        let Some(schema) = scrutinee_path
                            .value
                            .algebraic_type()
                            .variants
                            .iter()
                            .find(|variant| variant.name == arm.variant)
                        else {
                            return Err(ExecutionLimit::Paths);
                        };
                        let bindings = symbolic_algebraic_match_binders_in(
                            scrutinee_path.value.algebraic_type(),
                            schema,
                            budget,
                        )?;
                        let mut body_scope = bindings::Scope::new(scope, arm.bindings.iter());
                        for (binding, value) in arm.bindings.iter().zip(&bindings) {
                            body_scope.bind_native_field(binding, value);
                        }
                        let body_assumptions =
                            assumptions_with_path_context(assumptions, &facts, &obligations);
                        let mut body_paths = budget.with_integer_bindings(
                            &arm.binding_variables,
                            &bindings,
                            |budget| {
                                let outer = budget.in_pure_algebraic_match;
                                budget.in_pure_algebraic_match |= retain_known;
                                let paths = evaluate_spec_algebraic_at_state_with_bindings_in(
                                    body_scope.as_scope(),
                                    &arm.body,
                                    &body_assumptions,
                                    budget,
                                );
                                budget.in_pure_algebraic_match = outer;
                                paths
                            },
                        )?;
                        let Some(body_path) = body_paths.pop() else {
                            return Err(ExecutionLimit::Paths);
                        };
                        if !body_paths.is_empty() {
                            return Err(ExecutionLimit::Paths);
                        }
                        // Arm-local facts and obligations are valid only when this
                        // constructor is selected. A symbolic match must not leak
                        // them into its unconditional enclosing path.
                        if body_path.facts.has_path_conditions()
                            || !body_path.obligations.is_empty()
                        {
                            return Err(ExecutionLimit::Paths);
                        }
                        // The only remaining body facts are derived read equations.
                        // They belong to this arm, not to the enclosing match.
                        lowered_arms.push(crate::kernel::KernelMatchArm::import(
                            &mut KernelTermImport::default(),
                            &arm.variant,
                            &bindings,
                            body_path.value.into_kernel(),
                            &crate::kernel::BindingNames::bindings(&arm.bindings),
                        ));
                    }
                    budget.restore_match_binder_level(binder_level);
                    result.push(SpecAlgebraicPath {
                        value: AlgebraicResult::Shared(
                            crate::kernel::KernelMatch::new(
                                KernelType::Algebraic(expression.algebraic_type.clone()),
                                scrutinee_path.value.into_kernel(),
                                lowered_arms,
                            )
                            .expect("algebraic match producer")
                            .into_term(),
                        ),
                        facts,
                        obligations,
                    });
                    continue;
                }
                for case in algebraic_case_paths_in(&scrutinee_path.value, budget)? {
                    let Some(arm) = arms.iter().find(|arm| arm.variant == case.variant) else {
                        return Err(ExecutionLimit::Paths);
                    };
                    // Arms were checked against the scrutinee schema above;
                    // case construction supplies fields of those exact types.
                    // Re-inferring their carrier erases nominal pointer types.
                    if arm.bindings.len() != case.fields.len() {
                        return Err(ExecutionLimit::Paths);
                    }
                    let mut body_scope = bindings::Scope::new(scope, arm.bindings.iter());
                    for (binding, field) in arm.bindings.iter().zip(&case.fields) {
                        body_scope.bind_field(binding, field);
                    }
                    let Some((case_facts, case_obligations)) =
                        merge_execution_pure_facts_and_obligations(
                            &scrutinee_path.facts,
                            &scrutinee_path.obligations,
                            &case.facts,
                            &case.obligations,
                            assumptions,
                        )
                    else {
                        continue;
                    };
                    let body_assumptions =
                        assumptions_with_path_context(assumptions, &case_facts, &case_obligations);
                    for body_path in budget.with_retained_integer_bindings(
                        &arm.binding_variables,
                        &case.fields,
                        |budget| {
                            evaluate_spec_algebraic_at_state_with_bindings_in(
                                body_scope.as_scope(),
                                &arm.body,
                                &body_assumptions,
                                budget,
                            )
                        },
                    )? {
                        if let Some((facts, obligations)) =
                            merge_execution_pure_facts_and_obligations_under(
                                &case_facts,
                                &case_obligations,
                                &body_path.facts,
                                &body_path.obligations,
                                assumptions,
                                &body_assumptions,
                            )
                        {
                            result.push(SpecAlgebraicPath {
                                value: body_path.value,
                                facts,
                                obligations,
                            });
                        }
                    }
                }
            }
            budget.check_path_width(result.len())?;
            Ok(result)
        }
        SpecAlgebraicExpressionNode::Constructor { variant, fields } => {
            let Some(schema) = expression
                .algebraic_type
                .variants
                .iter()
                .find(|schema| schema.name == *variant)
            else {
                return Err(ExecutionLimit::Paths);
            };
            if schema.fields.len() != fields.len() {
                return Err(ExecutionLimit::Paths);
            }
            let mut paths = vec![(Vec::new(), ExecutionFacts::new(), Vec::new())];
            for (field, expected) in fields.iter().zip(&schema.fields) {
                let mut next = Vec::new();
                for (values, facts, obligations) in paths {
                    let path_assumptions =
                        assumptions_with_path_context(assumptions, &facts, &obligations);
                    for mut field_path in evaluate_spec_algebraic_value_at_state_in(
                        scope,
                        field,
                        &path_assumptions,
                        budget,
                    )? {
                        if !field_path.value.has_type(expected) {
                            // The same original-class check governs model
                            // fields and calls. It also handles known null
                            // aliases and a declared object's block class.
                            let (AlgebraicValueType::ObjectPointer(ty, class), Some(mut value)) =
                                (expected, field_path.value.program_compat())
                            else {
                                continue;
                            };
                            if value.program_type() != *ty {
                                continue;
                            }
                            let context = assumptions_with_path_context(
                                &path_assumptions,
                                &field_path.facts,
                                &field_path.obligations,
                            );
                            if !refine_object_pointer_argument(
                                &mut value,
                                class,
                                scope.state.memory(),
                                &context,
                            ) {
                                if !matches!(&value, ProgramValue::Pointer(pointer)
                                    if pointer.object_type_evidence().is_none())
                                {
                                    budget.record_dropped_object_pointer_class(class);
                                    continue;
                                }
                                // Require the input's domain before attaching
                                // the checked type to the constructor field.
                                if !budget.recover_resource_call_types {
                                    let domain =
                                        crate::kernel::object_types::checked_call_type_fact(
                                            &value, class,
                                        );
                                    field_path
                                        .obligations
                                        .push(ProofObligation::evaluation_domain(domain));
                                }
                                value =
                                    value.clone().with_pointer_object_class(Some(class.clone()));
                            }
                            if budget.recover_resource_call_types {
                                field_path.facts.push(ExecutionPureFact::certified(
                                    crate::kernel::object_types::checked_call_type_fact(
                                        &value, class,
                                    ),
                                ));
                            }
                            field_path.value = field_path.value.with_checked_program(value);
                        }
                        let Some((merged_facts, merged_obligations)) =
                            merge_execution_pure_facts_and_obligations_under(
                                &facts,
                                &obligations,
                                &field_path.facts,
                                &field_path.obligations,
                                assumptions,
                                &path_assumptions,
                            )
                        else {
                            continue;
                        };
                        let mut next_values = values.clone();
                        // A field's type is a pointer type with no qualifier,
                        // so the stored pointer carries none: a `const`
                        // parameter and a plain one build the same value,
                        // whichever route evaluated the field.
                        next_values.push(field_path.value);
                        next.push((next_values, merged_facts, merged_obligations));
                    }
                }
                paths = next;
            }
            let paths = paths
                .into_iter()
                .map(|(fields, facts, obligations)| SpecAlgebraicPath {
                    value: if budget.machine_result_production_disabled {
                        AlgebraicResult::from(AlgebraicTerm {
                            algebraic_type: expression.algebraic_type.clone(),
                            node: AlgebraicTermNode::Constructor {
                                variant: variant.clone(),
                                fields: fields
                                    .into_iter()
                                    .map(AlgebraicFieldResult::into_native)
                                    .collect(),
                            },
                        })
                    } else {
                        AlgebraicResult::Shared(
                            crate::kernel::KernelConstructor {
                                algebraic_type: expression.algebraic_type.clone(),
                                variant: variant.clone(),
                                fields: fields
                                    .into_iter()
                                    .map(AlgebraicFieldResult::into_kernel)
                                    .collect(),
                            }
                            .into_term(),
                        )
                    },
                    facts,
                    obligations,
                })
                .collect::<Vec<_>>();
            budget.check_path_width(paths.len())?;
            Ok(paths)
        }
        SpecAlgebraicExpressionNode::PureFunctionApplication { .. } => {
            unreachable!("call dispatched before the general evaluator")
        }
    }
}

/// One symbolic value per field of `variant`, to bind a match arm's patterns
/// to.
///
/// The identities are the budget's match binders, not identities from the
/// execution counter: they are *bound* variables of the match term being
/// lowered, and a bound variable that happens to equal a live execution's
/// free identity is what let the binder-elimination rewrite substitute a
/// loop-havocked local along with the binder it was named after.
fn symbolic_algebraic_match_binders_in(
    algebraic_type: &AlgebraicType,
    variant: &AlgebraicVariantType,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Vec<AlgebraicValue>> {
    symbolic_algebraic_fields(algebraic_type, variant, || {
        budget.allocate_match_binder_variable()
    })
}

/// One symbolic value per field of `variant`, as the arbitrary witness of a
/// case split on a scrutinee whose constructor is not known.
///
/// These are *free* variables of the constructor equation this case
/// publishes, so they must be fresh for the execution the state belongs to
/// and come from its counter. A budget that cannot invent execution
/// identities refuses here, which is the point: a case witness minted beside
/// a live state from a restarted counter would name something that state
/// already holds.
fn symbolic_algebraic_case_witnesses_in(
    algebraic_type: &AlgebraicType,
    variant: &AlgebraicVariantType,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Vec<AlgebraicValue>> {
    symbolic_algebraic_fields(algebraic_type, variant, || {
        budget.allocate_kernel_variable()
    })
}

fn symbolic_algebraic_fields(
    algebraic_type: &AlgebraicType,
    variant: &AlgebraicVariantType,
    mut allocate: impl FnMut() -> ExecutionResult<Variable>,
) -> ExecutionResult<Vec<AlgebraicValue>> {
    variant
        .fields
        .iter()
        .enumerate()
        .map(|(index, value_type)| {
            let variable = allocate()?;
            match value_type {
                AlgebraicValueType::Program(program_type)
                | AlgebraicValueType::ObjectPointer(program_type, _) => {
                    Ok(AlgebraicValue::Program(
                        algebraic_type
                            .symbolic_program_field_value(
                                &variant.name,
                                index,
                                *program_type,
                                variable,
                            )
                            .with_pointer_object_class(value_type.object_class()),
                    ))
                }
                AlgebraicValueType::Integer => {
                    Ok(AlgebraicValue::Integer(IntegerTerm::var(variable)))
                }
                AlgebraicValueType::Algebraic { .. } | AlgebraicValueType::Parameter(_) => {
                    algebraic_type
                        .resolve_nested_type(value_type)
                        .map(|nested_type| {
                            AlgebraicValue::Algebraic(AlgebraicTerm {
                                algebraic_type: nested_type,
                                node: AlgebraicTermNode::Variable(variable),
                            })
                        })
                        .ok_or(ExecutionLimit::Paths)
                }
            }
        })
        .collect()
}

/// Field `index` of `term`, a value of a type of one variant whose
/// constructor is not known, as a tuple's projection `t.index` is
/// (`design/tuples.md`): the specification match
/// `match term { (_0, .., _n) => _index }`, evaluated as a contract's
/// `t.index` is, so a body's read of the component and a contract's are one
/// value, which raises as `t.index`. `None` when the match has no single
/// value on the path.
pub(in crate::kernel) fn one_variant_field_match(
    state: &ExecutionState,
    term: &AlgebraicTerm,
    index: usize,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Option<SpecValue>> {
    let [variant] = term.algebraic_type.variants.as_ref() else {
        return Ok(None);
    };
    if index >= variant.fields.len() {
        return Ok(None);
    }
    let bindings = (0..variant.fields.len())
        .map(|component| BindingName::from(format!("_{component}")))
        .collect::<Vec<_>>();
    let projection = SpecExpression::AlgebraicMatch {
        scrutinee: Box::new(SpecAlgebraicExpression {
            algebraic_type: term.algebraic_type.clone(),
            node: SpecAlgebraicExpressionNode::ProgramValue(Box::new(SpecExpression::value(
                ProgramValue::Parameter(Box::new(term.clone())),
            ))),
        }),
        arms: vec![SpecAlgebraicMatchArm {
            variant: variant.name.clone(),
            body: SpecExpression::ProgramExpression(ProgramExpression::Variable(
                bindings[index].clone(),
            )),
            bindings,
            binding_types: variant.fields.clone(),
        }],
    };
    let mut paths = evaluate_spec_expression_paths_with_bindings(
        state,
        &projection,
        assumptions,
        &BTreeMap::new(),
        budget,
    )?;
    Ok(match (paths.pop(), paths.is_empty()) {
        (Some(path), true) if path.facts.is_empty() && path.obligations.is_empty() => {
            Some(path.value)
        }
        _ => None,
    })
}

fn evaluate_spec_algebraic_value_at_state_in(
    scope: SpecScope<'_>,
    value: &SpecAlgebraicValue,
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Vec<SpecAlgebraicValuePath>> {
    match value {
        SpecAlgebraicValue::Integer(expression) => {
            Ok(
                evaluate_spec_integer_expression_paths_in(scope, expression, assumptions, budget)?
                    .into_iter()
                    .map(|path| SpecAlgebraicValuePath {
                        value: AlgebraicFieldResult::Shared(path.value.into_kernel()),
                        facts: path.facts,
                        obligations: path.obligations,
                    })
                    .collect(),
            )
        }
        SpecAlgebraicValue::Program(expression) => {
            Ok(evaluate_spec_expression_paths_with_algebraic_bindings_in(
                scope,
                expression,
                assumptions,
                budget,
            )?
            .into_iter()
            .map(|path| SpecAlgebraicValuePath {
                value: AlgebraicFieldResult::from_program(path.value),
                facts: path.facts,
                obligations: path.obligations,
            })
            .collect())
        }
        SpecAlgebraicValue::Algebraic(expression) => {
            Ok(evaluate_spec_algebraic_at_state_with_bindings_in(
                scope,
                expression,
                assumptions,
                budget,
            )?
            .into_iter()
            .map(|path| SpecAlgebraicValuePath {
                value: AlgebraicFieldResult::from_algebraic(path.value),
                facts: path.facts,
                obligations: path.obligations,
            })
            .collect())
        }
    }
}

fn spec_algebraic_result_match_arms_are_well_formed(
    algebraic_type: &AlgebraicType,
    arms: &[SpecAlgebraicResultMatchArm],
) -> bool {
    !algebraic_type.rigid
        && arms.len() == algebraic_type.variants.len()
        && algebraic_type.variants.iter().all(|variant| {
            arms.iter()
                .filter(|arm| arm.variant == variant.name)
                .count()
                == 1
                && arms
                    .iter()
                    .find(|arm| arm.variant == variant.name)
                    .is_some_and(|arm| {
                        arm.binding_types == variant.fields && arm.bindings_are_well_formed()
                    })
        })
}

/// Store evaluated operands and newly produced arm witnesses in their common form.
fn algebraic_output(root: KernelTerm) -> Term {
    Term::Algebraic(StoredAlgebraicTerm::from_root(root).expect("algebraic output"))
}

fn algebraic_arm_equation(
    scrutinee: &AlgebraicResult,
    variant: &str,
    fields: &[AlgebraicValue],
) -> Proposition {
    let constructor = AlgebraicTerm {
        algebraic_type: scrutinee.algebraic_type().clone(),
        node: AlgebraicTermNode::Constructor {
            variant: variant.into(),
            fields: fields.to_vec(),
        },
    };
    Proposition::Equal(
        algebraic_output(scrutinee.root().clone()),
        algebraic_output(KernelTermImport::for_exact_field_inputs().algebraic(&constructor)),
    )
}

/// Arm-local definedness is required only at that constructor. Binding the
/// payloads keeps the match's internal variables out of the enclosing path.
fn guard_scalar_match_obligation(
    obligation: ProofObligation,
    scrutinee: &AlgebraicResult,
    arm: &SpecAlgebraicMatchArm,
    bindings: &[AlgebraicValue],
    variables: &[Variable],
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<ProofObligation> {
    let guarded = guard_match_arm_proposition(
        obligation.proposition().clone(),
        scrutinee,
        arm,
        bindings,
        variables,
        budget,
    )?;
    Ok(obligation.map_proposition(|_| guarded))
}

/// `forall bindings. scrutinee == Variant(bindings) implies body`, with no
/// quantifier for an arm without bindings. A match's arm obligations and a
/// `defined(match ..)` claim share this guard.
fn guard_match_arm_proposition(
    body: Proposition,
    scrutinee: &AlgebraicResult,
    arm: &SpecAlgebraicMatchArm,
    bindings: &[AlgebraicValue],
    variables: &[Variable],
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Proposition> {
    budget.consume_expression_step()?;
    let guard = algebraic_arm_equation(scrutinee, &arm.variant, bindings);
    let mut proposition = Proposition::Implies(Box::new(guard), Box::new(body));
    for (index, ((variable, name), binding)) in variables
        .iter()
        .zip(&arm.bindings)
        .zip(bindings)
        .enumerate()
        .rev()
    {
        budget.consume_expression_step()?;
        let sort = match binding {
            AlgebraicValue::Integer(_) => Sort::Integer,
            AlgebraicValue::Algebraic(value) => Sort::Algebraic(value.algebraic_type.clone()),
            AlgebraicValue::Program(value) => {
                let ty = value.program_type();
                if let Some(integer) = MachineIntegerType::from_program_type(ty) {
                    Sort::machine_integer(integer)
                } else if ty == ProgramType::Bool {
                    Sort::Condition
                } else if let ProgramValue::Parameter(value) = value {
                    Sort::Algebraic(value.algebraic_type.clone())
                } else if ty.is_pointer() {
                    match arm.binding_types[index].object_class() {
                        Some(class) => Sort::ProgramObjectPointer(ty, class),
                        None => Sort::ProgramPointer(ty),
                    }
                } else if ty.is_slice_pointer() {
                    // A slice binder closes with its count
                    // (`design/rust-slice-values.md`, step 2b-iii-b-i).
                    Sort::ProgramPointer(ty)
                } else {
                    return Err(ExecutionLimit::Paths);
                }
            }
        };
        let closed = crate::kernel::quantifiers::close_forall(
            BinderName::binding(name),
            *variable,
            sort,
            &proposition,
        )
        .ok_or(ExecutionLimit::QuantifierDoesNotClose)?;
        proposition = closed;
    }
    Ok(proposition)
}

pub(crate) fn scalar_match_has_pure_int32_arms(arms: &[SpecAlgebraicMatchArm]) -> bool {
    arms.iter().all(|arm| match &arm.body {
        SpecExpression::Value(value) => value
            .int32_word()
            .and_then(MachineOperandView::word32_constant)
            .is_some(),
        SpecExpression::ProgramExpression(ProgramExpression::Variable(name)) => arm
            .bindings
            .iter()
            .zip(&arm.binding_types)
            .any(|(binding, ty)| {
                binding == name && *ty == AlgebraicValueType::Program(ProgramType::Int32)
            }),
        _ => false,
    })
}

fn spec_scalar_match_is_pure_int32(
    scrutinee: &SpecAlgebraicExpression,
    arms: &[SpecAlgebraicMatchArm],
) -> bool {
    scalar_match_has_pure_int32_arms(arms)
        && super::functions::spec_algebraic_expression_is_state_independent(scrutinee)
        && super::functions::spec_algebraic_expression_is_obligation_free(scrutinee)
}

fn spec_scalar_match_arms_are_well_formed(
    algebraic_type: &AlgebraicType,
    arms: &[SpecAlgebraicMatchArm],
) -> bool {
    !algebraic_type.rigid
        && arms.len() == algebraic_type.variants.len()
        && algebraic_type.variants.iter().all(|variant| {
            arms.iter()
                .filter(|arm| arm.variant == variant.name)
                .count()
                == 1
                && arms
                    .iter()
                    .find(|arm| arm.variant == variant.name)
                    .is_some_and(|arm| {
                        arm.bindings.len() == variant.fields.len()
                            && arm.binding_types == variant.fields
                    })
        })
}

fn algebraic_case_paths_in(
    value: &AlgebraicResult,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Vec<SpecAlgebraicCasePath>> {
    if let AlgebraicResult::Shared(root) = value
        && let KernelTermNode::Constructor(constructor) = root.node()
    {
        return Ok(vec![SpecAlgebraicCasePath {
            variant: constructor.variant.clone(),
            fields: constructor
                .fields
                .iter()
                .cloned()
                .map(AlgebraicFieldResult::Shared)
                .collect(),
            facts: ExecutionFacts::new(),
            obligations: Vec::new(),
        }]);
    }
    if let Some(AlgebraicTerm {
        node: AlgebraicTermNode::Constructor { variant, fields },
        ..
    }) = value.native_constructor()
    {
        return Ok(vec![SpecAlgebraicCasePath {
            variant: variant.clone(),
            fields: fields
                .iter()
                .cloned()
                .map(AlgebraicFieldResult::from_native)
                .collect(),
            facts: Vec::new().into(),
            obligations: Vec::new(),
        }]);
    }
    let ty = value.algebraic_type();
    let mut paths = Vec::with_capacity(ty.variants.len());
    for variant in ty.variants.iter() {
        let fields = symbolic_algebraic_case_witnesses_in(ty, variant, budget)?;
        let equation = algebraic_arm_equation(value, &variant.name, &fields);
        paths.push(SpecAlgebraicCasePath {
            variant: variant.name.clone(),
            fields: fields
                .into_iter()
                .map(AlgebraicFieldResult::from_native)
                .collect(),
            facts: vec![ExecutionPureFact::new(equation)].into(),
            obligations: Vec::new(),
        });
    }
    budget.check_path_width(paths.len())?;
    Ok(paths)
}

fn lower_spec_sequence_membership_at_state_in(
    scope: SpecScope<'_>,
    element: &SpecExpression,
    sequence: &SpecSequenceExpression,
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Vec<SpecPropositionPath>> {
    let retain = super::functions::spec_expression_is_state_independent(element)
        && super::functions::spec_sequence_is_state_independent(sequence);
    let mut paths = Vec::new();
    for element_path in evaluate_spec_expression_paths_with_algebraic_bindings_in(
        scope,
        element,
        assumptions,
        budget,
    )? {
        let sequence_assumptions = assumptions_with_path_context(
            assumptions,
            &element_path.facts,
            &element_path.obligations,
        );
        for sequence_path in evaluate_spec_sequence_at_state_in(
            scope,
            sequence,
            &sequence_assumptions,
            budget,
            retain && retained_sequence_element_type(element_path.value.program_type()),
        )? {
            if sequence_path
                .value
                .element_type
                .is_some_and(|element_type| element_type != element_path.value.program_type())
            {
                continue;
            }
            let Some((facts, obligations)) = merge_execution_pure_facts_and_obligations_under(
                &element_path.facts,
                &element_path.obligations,
                &sequence_path.facts,
                &sequence_path.obligations,
                assumptions,
                &sequence_assumptions,
            ) else {
                continue;
            };
            let element: StoredProgramValue = element_path.value.clone().into();
            let proposition = if retain && retained_sequence_element_type(element.program_type()) {
                Proposition::SequenceMembership {
                    element,
                    sequence: sequence_path.value,
                }
            } else {
                sequence_membership_disjunction(&element, &sequence_path.value)
            };
            paths.push(SpecPropositionPath {
                conjuncts: None,
                introductions: Vec::new(),
                proposition,
                facts,
                obligations,
            });
        }
    }
    Ok(paths)
}

fn sequence_member_algebraic(value: &ExecutionValue) -> Option<KernelTerm> {
    match value {
        ExecutionValue::Native(ProgramValue::Parameter(term)) => {
            Some(KernelTermImport::for_exact_field_inputs().algebraic(term))
        }
        ExecutionValue::Shared(_) => value.algebraic(),
        _ => None,
    }
}

/// A non-null wide pointer participates as a complete value, including its
/// count. The other pointer comparisons retain their existing address rules.
fn sequence_member_wide_pointer_equality(
    element: &StoredProgramValue,
    values: &SequenceValues,
    index: usize,
) -> Option<Proposition> {
    let left = element.value().shared_pointer()?;
    let right = if let Some(value) = values.retained_value_ref(index) {
        value.shared_pointer()?
    } else {
        let ProgramValue::Pointer(pointer) = values.get(index)? else {
            return None;
        };
        pointer.shared()
    };
    if left.node().address.is_null()
        || right.node().address.is_null()
        || !left
            .node()
            .program_type
            .pointer_types_compatible(right.node().program_type)
        || (left.element_count_operand().is_none() && right.element_count_operand().is_none())
    {
        return None;
    }
    let equality = KernelTerm::pointer_equal_raw([left.clone(), right.clone()]);
    Some(Proposition::condition_is(
        StoredConditionTerm::from_root(equality)?,
        true,
    ))
}

fn sequence_member_comparisons<'a>(
    element: &'a StoredProgramValue,
    sequence: &'a SequenceTerm,
) -> impl Iterator<Item = Proposition> + 'a {
    let mut members = sequence_elements(sequence);
    std::iter::from_fn(move || members.next_slot()).filter_map(move |(values, index)| {
        if let (Some(left), Some(right)) = (
            element.value().written_machine(),
            values.machine_operand(index),
        ) && left.0 == right.0
        {
            return sequence_machine_equality(Some(left), Some(right));
        }
        if let (Some(left), Some(right)) = (element.value().float(), values.float_operand(index))
            && left.format() == right.format()
        {
            return left.exact_equality(right, true);
        }
        if matches!(element.program_type(), ProgramType::Parameter(_)) {
            let left = sequence_member_algebraic(element.value())?;
            let right = if let Some(value) = values.retained_value_ref(index) {
                sequence_member_algebraic(value)?
            } else {
                let ProgramValue::Parameter(term) = values.get(index)? else {
                    return None;
                };
                KernelTermImport::for_exact_field_inputs().algebraic(term)
            };
            if left.ty() != right.ty() {
                return None;
            }
            let equality = KernelTerm::algebraic_equal_raw([left, right]);
            return Some(Proposition::condition_is(
                StoredConditionTerm::from_root(equality)?,
                true,
            ));
        }
        if let Some(equality) = sequence_member_wide_pointer_equality(element, values, index) {
            return Some(equality);
        }
        program_value_comparison_proposition(
            element.old_form(),
            ComparisonOperator::Equal,
            values.get(index)?,
        )
    })
}

fn sequence_membership_disjunction(
    element: &StoredProgramValue,
    sequence: &SequenceTerm,
) -> Proposition {
    sequence_member_comparisons(element, sequence)
        .reduce(|left, right| Proposition::Or(Box::new(left), Box::new(right)))
        .unwrap_or_else(|| {
            Proposition::condition_is(crate::kernel::StoredConditionTerm::constant(false), true)
        })
}

pub(crate) fn sequence_membership_view(proposition: &Proposition) -> Option<Proposition> {
    let Proposition::SequenceMembership { element, sequence } = proposition else {
        return None;
    };
    Some(sequence_membership_disjunction(element, sequence))
}

pub(crate) fn sequence_nonmembership_components(
    proposition: &Proposition,
) -> Option<impl Iterator<Item = Proposition> + '_> {
    let Proposition::SequenceMembership { element, sequence } = proposition else {
        return None;
    };
    Some(sequence_member_comparisons(element, sequence).map(|claim| {
        let Proposition::ConditionIs(condition, truth) = claim else {
            unreachable!("machine integer membership")
        };
        Proposition::condition_is(condition, !truth)
    }))
}

pub(super) fn sequence_elements(sequence: &SequenceTerm) -> SequenceElements<'_> {
    SequenceElements {
        pending: vec![sequence],
        current: None,
    }
}

pub(super) struct SequenceElements<'a> {
    pending: Vec<&'a SequenceTerm>,
    current: Option<(&'a SequenceValues, std::ops::Range<usize>)>,
}

impl<'a> SequenceElements<'a> {
    fn next_slot(&mut self) -> Option<(&'a SequenceValues, usize)> {
        loop {
            if let Some((values, indices)) = &mut self.current {
                if let Some(index) = indices.next() {
                    crate::instrumentation::record_deterministic_work(1);
                    return Some((*values, index));
                }
                self.current = None;
            }
            let node = self.pending.pop()?.node.as_ref();
            crate::instrumentation::record_deterministic_work(1);
            match node {
                SequenceTermNode::Literal(values) => self.current = Some((values, 0..values.len())),
                SequenceTermNode::Concat(left, right) => {
                    self.pending.push(right);
                    self.pending.push(left);
                }
            }
        }
    }
}

impl<'a> Iterator for SequenceElements<'a> {
    type Item = &'a ProgramValue;

    fn next(&mut self) -> Option<Self::Item> {
        let (values, index) = self.next_slot()?;
        values.get(index)
    }
}

fn lower_spec_sequence_comparison_at_state_in(
    scope: SpecScope<'_>,
    left: &SpecSequenceExpression,
    equal: bool,
    right: &SpecSequenceExpression,
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Vec<SpecPropositionPath>> {
    let retain = super::functions::spec_sequence_is_state_independent(left)
        && super::functions::spec_sequence_is_state_independent(right);
    let mut paths = Vec::new();
    for left_path in evaluate_spec_sequence_at_state_in(scope, left, assumptions, budget, retain)? {
        let right_assumptions =
            assumptions_with_path_context(assumptions, &left_path.facts, &left_path.obligations);
        for right_path in
            evaluate_spec_sequence_at_state_in(scope, right, &right_assumptions, budget, retain)?
        {
            if !sequence_element_types_compatible(
                left_path.value.element_type,
                right_path.value.element_type,
            ) {
                continue;
            }
            let Some((facts, obligations)) = merge_execution_pure_facts_and_obligations_under(
                &left_path.facts,
                &left_path.obligations,
                &right_path.facts,
                &right_path.obligations,
                assumptions,
                &right_assumptions,
            ) else {
                continue;
            };
            let equality = if retain && retained_sequence_types(&left_path.value, &right_path.value)
            {
                Proposition::Equal(
                    Term::Sequence(left_path.value.clone()),
                    Term::Sequence(right_path.value),
                )
            } else {
                finite_sequence_equality(&left_path.value, &right_path.value)
            };
            paths.push(SpecPropositionPath {
                conjuncts: None,
                introductions: if equal {
                    Vec::new()
                } else {
                    vec![LoweringIntroduction::ComparisonNegation]
                },
                proposition: if equal {
                    equality
                } else {
                    Proposition::Not(Box::new(equality))
                },
                facts,
                obligations,
            });
        }
    }
    Ok(paths)
}

pub(crate) fn retained_sequence_element_type(ty: ProgramType) -> bool {
    matches!(ty, ProgramType::Int32 | ProgramType::UInt64)
}

fn retained_sequence_types(left: &SequenceTerm, right: &SequenceTerm) -> bool {
    [left, right]
        .iter()
        .all(|term| term.element_type.is_none_or(retained_sequence_element_type))
}

/// Scalar consequences of one explicitly selected finite sequence equation.
/// An unequal length entails falsehood. An empty equation needs no premises.
pub(crate) fn retained_sequence_equalities(proposition: &Proposition) -> Option<Vec<Proposition>> {
    let Proposition::Equal(Term::Sequence(left), Term::Sequence(right)) = proposition else {
        return None;
    };
    if !retained_sequence_types(left, right) {
        return None;
    }
    finite_sequence_equalities(left, right)
}

pub(crate) fn retained_sequence_equality_view(proposition: &Proposition) -> Option<Proposition> {
    retained_sequence_equalities(proposition).map(balance_sequence_equalities)
}

/// For a positive sequence comparison every component must hold. For its
/// negation one component must be refuted. Undecided components prove neither.
pub(crate) fn checks_retained_sequence_comparison(
    proposition: &Proposition,
    expected: bool,
    mut proves: impl FnMut(&StoredConditionTerm, bool) -> bool,
) -> Option<bool> {
    let (equation, expected) = match proposition {
        Proposition::Not(equation) => (equation.as_ref(), !expected),
        equation => (equation, expected),
    };
    let check = |component: Proposition| {
        let Proposition::ConditionIs(condition, truth) = component else {
            unreachable!("machine integer component equality")
        };
        proves(&condition, truth == expected)
    };
    if let Proposition::SequenceMembership { element, sequence } = equation {
        let mut components = sequence_member_comparisons(element, sequence);
        return Some(if expected {
            components.any(check)
        } else {
            components.all(check)
        });
    }
    let mut components = retained_sequence_equalities(equation)?.into_iter();
    Some(if expected {
        components.all(check)
    } else {
        components.any(check)
    })
}

// Compatibility for the other sequence carriers and state-reading clauses.
fn finite_sequence_equality(left: &SequenceTerm, right: &SequenceTerm) -> Proposition {
    finite_sequence_equalities(left, right).map_or_else(
        || Proposition::Equal(Term::Sequence(left.clone()), Term::Sequence(right.clone())),
        balance_sequence_equalities,
    )
}

fn finite_sequence_equalities(
    left: &SequenceTerm,
    right: &SequenceTerm,
) -> Option<Vec<Proposition>> {
    let mut left = sequence_elements(left);
    let mut right = sequence_elements(right);
    let mut equalities = Vec::new();
    loop {
        match (left.next_slot(), right.next_slot()) {
            (Some((left, left_index)), Some((right, right_index))) => {
                equalities.push(integer_sequence_slot_equality(
                    (left, left_index),
                    (right, right_index),
                )?);
            }
            (None, None) => break,
            _ => {
                return Some(vec![Proposition::condition_is(
                    crate::kernel::StoredConditionTerm::constant(false),
                    true,
                )]);
            }
        }
    }
    Some(equalities)
}

fn sequence_machine_equality(
    left: Option<(MachineIntegerType, MachineOperandView<'_>)>,
    right: Option<(MachineIntegerType, MachineOperandView<'_>)>,
) -> Option<Proposition> {
    let (format, left) = left?;
    let (other_format, right) = right?;
    if format != other_format {
        return None;
    }
    let condition = if format.format().bits() == 128 {
        // Wide equality uses the bounded mathematical Integer observation.
        crate::kernel::IntegerComparisonOperator::Equal
            .condition(left.observe(format)?, right.observe(format)?)
    } else {
        StoredConditionTerm::machine_compare_views(format, CompareRelation::Equal, [left, right])
    };
    Some(Proposition::condition_is(condition, true))
}

fn balance_sequence_equalities(mut equalities: Vec<Proposition>) -> Proposition {
    if equalities.is_empty() {
        return Proposition::condition_is(crate::kernel::StoredConditionTerm::constant(true), true);
    }
    while equalities.len() > 1 {
        let mut next = Vec::with_capacity(equalities.len().div_ceil(2));
        let mut values = equalities.into_iter();
        while let Some(left) = values.next() {
            next.push(match values.next() {
                Some(right) => Proposition::And(Box::new(left), Box::new(right)),
                None => left,
            });
        }
        equalities = next;
    }
    equalities.pop().expect("nonempty equality tree")
}

fn integer_sequence_slot_equality(
    (left, left_index): (&SequenceValues, usize),
    (right, right_index): (&SequenceValues, usize),
) -> Option<Proposition> {
    // The refinement rule admits a plain integer in its left slot. Once
    // admitted, program comparison projects the numeric value on the right.
    let left = left.machine_operand(left_index)?;
    if left.0.format().bits() > 64 {
        return None;
    }
    if let Some(right) = right.machine_operand(right_index) {
        return sequence_machine_equality(Some(left), Some(right));
    }
    let numeric = right.pointer_integer_numeric(right_index)?;
    sequence_machine_equality(Some(left), numeric.value().written_machine())
}

/// Scalar consequences of the paired prefix, in declaration order. The
/// refinement premise may contain elements outside the scalar rule.
pub(super) fn paired_sequence_integer_equalities<'a>(
    left: &'a SequenceTerm,
    right: &'a SequenceTerm,
) -> impl Iterator<Item = Proposition> + 'a {
    let mut left = sequence_elements(left);
    let mut right = sequence_elements(right);
    std::iter::from_fn(move || Some((left.next_slot()?, right.next_slot()?)))
        .filter_map(|(a, b)| integer_sequence_slot_equality(a, b))
}

fn evaluate_spec_sequence_at_state_in(
    scope: SpecScope<'_>,
    expression: &SpecSequenceExpression,
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
    retain_concat: bool,
) -> ExecutionResult<Vec<SpecSequencePath>> {
    budget.consume_expression_step()?;
    match expression {
        SpecSequenceExpression::Literal(elements) => {
            let mut paths = vec![(Vec::new(), ExecutionFacts::new(), Vec::new())];
            for element in elements {
                let mut next = Vec::new();
                for (mut values, facts, obligations) in paths {
                    let path_assumptions =
                        assumptions_with_path_context(assumptions, &facts, &obligations);
                    let mut element_paths =
                        evaluate_spec_expression_paths_with_algebraic_bindings_in(
                            scope,
                            element,
                            &path_assumptions,
                            budget,
                        )?
                        .into_iter()
                        .peekable();
                    while let Some(element_path) = element_paths.next() {
                        let Some((merged_facts, merged_obligations)) =
                            merge_execution_pure_facts_and_obligations_under(
                                &facts,
                                &obligations,
                                &element_path.facts,
                                &element_path.obligations,
                                assumptions,
                                &path_assumptions,
                            )
                        else {
                            continue;
                        };
                        let mut next_values = if element_paths.peek().is_none() {
                            std::mem::take(&mut values)
                        } else {
                            crate::instrumentation::record_deterministic_work(values.len());
                            values.clone()
                        };
                        next_values.push(element_path.value);
                        next.push((next_values, merged_facts, merged_obligations));
                    }
                }
                paths = next;
            }
            Ok(paths
                .into_iter()
                .filter_map(|(values, facts, obligations)| {
                    let element_type = values.first().map(ExecutionValue::program_type);
                    values
                        .iter()
                        .all(|value| Some(value.program_type()) == element_type)
                        .then(|| SpecSequencePath {
                            value: SequenceTerm {
                                element_type,
                                node: std::sync::Arc::new(SequenceTermNode::Literal(
                                    SequenceValues::from_values(values),
                                )),
                            },
                            facts,
                            obligations,
                        })
                })
                .collect())
        }
        SpecSequenceExpression::Concat(left, right) => {
            let mut paths = Vec::new();
            for left_path in
                evaluate_spec_sequence_at_state_in(scope, left, assumptions, budget, retain_concat)?
            {
                let right_assumptions = assumptions_with_path_context(
                    assumptions,
                    &left_path.facts,
                    &left_path.obligations,
                );
                for right_path in evaluate_spec_sequence_at_state_in(
                    scope,
                    right,
                    &right_assumptions,
                    budget,
                    retain_concat,
                )? {
                    if !sequence_element_types_compatible(
                        left_path.value.element_type,
                        right_path.value.element_type,
                    ) {
                        continue;
                    }
                    let Some((facts, obligations)) =
                        merge_execution_pure_facts_and_obligations_under(
                            &left_path.facts,
                            &left_path.obligations,
                            &right_path.facts,
                            &right_path.obligations,
                            assumptions,
                            &right_assumptions,
                        )
                    else {
                        continue;
                    };
                    paths.push(SpecSequencePath {
                        value: if retain_concat
                            && retained_sequence_types(&left_path.value, &right_path.value)
                        {
                            sequence_concat_node(left_path.value.clone(), right_path.value)
                        } else {
                            concatenate_sequence_terms(left_path.value.clone(), right_path.value)
                        },
                        facts,
                        obligations,
                    });
                }
            }
            Ok(paths)
        }
    }
}

fn sequence_element_types_compatible(
    left: Option<ProgramType>,
    right: Option<ProgramType>,
) -> bool {
    left.is_none() || right.is_none() || left == right
}

fn concatenate_sequence_terms(left: SequenceTerm, right: SequenceTerm) -> SequenceTerm {
    if matches!(left.node.as_ref(), SequenceTermNode::Literal(values) if values.is_empty()) {
        return right;
    }
    if matches!(right.node.as_ref(), SequenceTermNode::Literal(values) if values.is_empty()) {
        return left;
    }
    sequence_concat_node(left, right)
}

fn sequence_concat_node(left: SequenceTerm, right: SequenceTerm) -> SequenceTerm {
    SequenceTerm {
        element_type: left.element_type.or(right.element_type),
        node: std::sync::Arc::new(SequenceTermNode::Concat(left, right)),
    }
}

#[cfg(test)]
mod logical_field_storage_tests;
#[cfg(test)]
mod range_storage_tests;
#[cfg(test)]
mod resource_argument_storage_tests;
#[cfg(test)]
mod sequence_term_tests;

#[cfg(test)]
mod algebraic_term_tests;

#[cfg(test)]
mod exact_read_tests;

/// Prepare one explicitly written float operation over literal operands.
fn literal_float_predicate_operand(
    expression: &SpecExpression,
) -> Option<(KernelFloatType, KernelTerm, usize)> {
    use SpecExpression as E;
    fn literal(expression: &E) -> Option<(KernelFloatType, KernelTerm)> {
        let value = match expression {
            E::Value(value) | E::ProgramExpression(ProgramExpression::Value(value)) => {
                if let Some(root) = value.root() {
                    let operand = FloatOperandView::from_shared(root)?;
                    operand.literal_bits()?;
                    return Some((operand.format(), root.clone()));
                }
                value.value().native_payload()?
            }
            _ => return None,
        };
        let operand = FloatOperandView::from_value(value)?;
        operand.literal_bits()?;
        Some((
            operand.format(),
            KernelTermImport::default().argument(&PureFunctionArgument::Value(value.clone())),
        ))
    }

    let (expression, cast) = match expression {
        E::Cast(inner, ty) => (inner.as_ref(), Some(*ty)),
        expression => (expression, None),
    };
    let prepared = match expression {
        E::Negate(operand) => {
            let (format, operand) = literal(operand)?;
            (format, KernelTerm::float_negate(format, operand).ok()?, 2)
        }
        E::Add(left, right)
        | E::Subtract(left, right)
        | E::Multiply(left, right)
        | E::Divide(left, right) => {
            let (format, left) = literal(left)?;
            let (right_format, right) = literal(right)?;
            if format != right_format {
                return None;
            }
            let operator = match expression {
                E::Add(..) => FloatBinaryOperator::Add,
                E::Subtract(..) => FloatBinaryOperator::Subtract,
                E::Multiply(..) => FloatBinaryOperator::Multiply,
                E::Divide(..) => FloatBinaryOperator::Divide,
                _ => unreachable!("float binary operator"),
            };
            (
                format,
                KernelTerm::float_binary(format, operator, [left, right]).ok()?,
                3,
            )
        }
        expression => {
            let (format, root) = literal(expression)?;
            (format, root, 1)
        }
    };
    let (format, root, steps) = prepared;
    cast.is_none_or(|ty| ty == format.program_type())
        .then_some((format, root, steps + usize::from(cast.is_some())))
}

fn literal_float_predicate_path(
    root: KernelTerm,
    steps: usize,
    holds: bool,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Vec<SpecPropositionPath>> {
    for _ in 0..steps {
        budget.consume_expression_step()?;
    }
    Ok(vec![SpecPropositionPath {
        conjuncts: None,
        introductions: Vec::new(),
        proposition: Proposition::condition_is(
            StoredConditionTerm::from_root(root).expect("float predicate"),
            holds,
        ),
        facts: ExecutionFacts::new(),
        obligations: Vec::new(),
    }])
}

fn lower_spec_float_classification_proposition_at_state_in(
    scope: SpecScope<'_>,
    expression: &SpecExpression,
    classification: FloatClassification,
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Vec<SpecPropositionPath>> {
    if !budget.checked_reads
        && !budget.machine_result_production_disabled
        && let Some((format, operand, steps)) = literal_float_predicate_operand(expression)
    {
        let root = KernelTerm::float_classify(format, classification, operand)
            .expect("float classification operand");
        return literal_float_predicate_path(root, steps, true, budget);
    }
    Ok(evaluate_spec_expression_paths_with_algebraic_bindings_in(
        scope,
        expression,
        assumptions,
        budget,
    )?
    .into_iter()
    .filter_map(|path| {
        let condition = StoredConditionTerm::from_root(path.value.classify_float(classification)?)
            .expect("logical float classification");
        Some(SpecPropositionPath {
            conjuncts: None,
            introductions: Vec::new(),
            proposition: Proposition::condition_is(condition, true),
            facts: path.facts,
            obligations: path.obligations,
        })
    })
    .collect())
}

#[derive(Clone)]
struct SpecValuesPath {
    values: Vec<ExecutionValue>,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
}

fn evaluate_spec_retained_values_at_state_in(
    scope: SpecScope<'_>,
    expressions: &[SpecExpression],
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Vec<SpecValuesPath>> {
    let mut paths = vec![SpecValuesPath {
        values: Vec::new(),
        facts: Vec::new().into(),
        obligations: Vec::new(),
    }];
    for expression in expressions {
        let mut next_paths = Vec::new();
        for prefix in paths {
            let path_assumptions =
                assumptions_with_path_context(assumptions, &prefix.facts, &prefix.obligations);
            for value_path in evaluate_spec_expression_paths_with_algebraic_bindings_in(
                scope,
                expression,
                &path_assumptions,
                budget,
            )? {
                let Some((facts, obligations)) = merge_execution_pure_facts_and_obligations_under(
                    &prefix.facts,
                    &prefix.obligations,
                    &value_path.facts,
                    &value_path.obligations,
                    assumptions,
                    &path_assumptions,
                ) else {
                    continue;
                };
                let mut values = prefix.values.clone();
                values.push(value_path.value);
                next_paths.push(SpecValuesPath {
                    values,
                    facts,
                    obligations,
                });
            }
        }
        paths = next_paths;
    }
    Ok(paths)
}

fn evaluate_spec_resource_at_state_in(
    scope: SpecScope<'_>,
    resource: &SpecResource,
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Vec<EvaluatedSpecResource>> {
    if let SpecResource::Iterated {
        projection,
        arguments,
        point,
    } = resource
    {
        let saved;
        let state = match point {
            SpecPoint::Current => scope.state,
            SpecPoint::FunctionEntry | SpecPoint::LoopEntry => {
                scope.loop_entry_state.ok_or(ExecutionLimit::Paths)?
            }
            SpecPoint::At(point) => {
                saved = ExecutionState::at_point(point);
                &saved
            }
        };
        let mut paths = Vec::new();
        for path in
            evaluate_spec_retained_values_at_state_in(scope, arguments, assumptions, budget)?
        {
            if let Some(value) = super::functions::evaluate_iterated_projection(
                state,
                projection,
                path.values,
                budget.budget,
            )? {
                paths.push((value, path.facts, path.obligations));
            }
        }
        return Ok(paths);
    }
    if let SpecResource::PopulationAuthority {
        family,
        anchor,
        schema,
        population_arity,
    } = resource
    {
        return Ok(evaluate_spec_retained_values_at_state_in(
            scope,
            std::slice::from_ref(anchor.as_ref()),
            assumptions,
            budget,
        )?
        .into_iter()
        .filter_map(|path| {
            let anchor = ResourceArguments::from_stored(
                path.values
                    .into_iter()
                    .map(StoredResourceField::from_program),
            );
            // As for a memory range, a value that does not form the
            // descriptor (here, a non-pointer anchor) yields no path.
            let resource = ResourceDescription::population_authority(
                family.clone(),
                anchor,
                schema.clone(),
                *population_arity,
            )
            .ok()?;
            Some((resource, path.facts, path.obligations))
        })
        .collect());
    }
    if let SpecResource::Composite { name, arguments } | SpecResource::Token { name, arguments } =
        resource
    {
        let token = matches!(resource, SpecResource::Token { .. });
        return Ok(evaluate_spec_retained_values_at_state_in(
            scope,
            arguments,
            assumptions,
            budget,
        )?
        .into_iter()
        .map(|path| {
            let arguments = ResourceArguments::from_stored(
                path.values
                    .into_iter()
                    .map(StoredResourceField::from_program),
            );
            let resource = if token {
                Resource::Token {
                    name: name.clone(),
                    arguments,
                }
            } else {
                Resource::Composite {
                    name: name.clone(),
                    arguments,
                }
            };
            (resource, path.facts, path.obligations)
        })
        .collect());
    }
    if matches!(resource, SpecResource::Star(..)) {
        // Traverse the written descriptor once. Keep each path's fact and
        // obligation accumulators outside the tree: recursive concatenation
        // would repeatedly copy the prefix of a long conjunction.
        let mut pending = vec![Some(resource)];
        let mut paths = vec![(
            Vec::<Resource>::new(),
            ExecutionFacts::new(),
            Vec::<ProofObligation>::new(),
            assumptions.clone(),
        )];
        while let Some(node) = pending.pop() {
            crate::instrumentation::record_deterministic_work(1);
            match node {
                Some(SpecResource::Star(left, right)) => {
                    pending.push(None);
                    pending.push(Some(right));
                    pending.push(Some(left));
                }
                None => {
                    for (stack, _, _, _) in &mut paths {
                        let right = stack.pop().expect("right conjunction operand");
                        let left = stack.pop().expect("left conjunction operand");
                        stack.push(Resource::star(left, right));
                    }
                }
                Some(leaf) => {
                    let mut next = Vec::new();
                    for path in paths {
                        let mut prefix = Some(path);
                        let mut leaves = evaluate_spec_resource_at_state_in(
                            scope,
                            leaf,
                            &prefix.as_ref().expect("path prefix").3,
                            budget,
                        )?
                        .into_iter()
                        .peekable();
                        while let Some((value, leaf_facts, leaf_obligations)) = leaves.next() {
                            let (mut stack, mut facts, mut obligations, context) =
                                if leaves.peek().is_none() {
                                    prefix.take().expect("final successor moves its prefix")
                                } else {
                                    prefix.as_ref().expect("branch prefix").clone()
                                };
                            let context = assumptions_with_path_context(
                                &context,
                                &leaf_facts,
                                &leaf_obligations,
                            );
                            stack.push(value);
                            facts.extend_shared(&leaf_facts);
                            obligations.extend(leaf_obligations);
                            next.push((stack, facts, obligations, context));
                        }
                    }
                    paths = next;
                }
            }
        }
        return Ok(paths
            .into_iter()
            .map(|(mut stack, facts, obligations, _)| {
                let resource = stack.pop().expect("complete resource expression");
                debug_assert!(stack.is_empty());
                (resource, facts, obligations)
            })
            .collect());
    }
    let (expressions, build): (Vec<SpecExpression>, SpecResourceBuilder) = match resource {
        SpecResource::Star(..) => unreachable!(),
        SpecResource::MutexGuard { mutex, at_entry }
        | SpecResource::MutexLive { mutex, at_entry } => {
            use crate::kernel::SpecMutexResourceKind;
            let kind = if matches!(resource, SpecResource::MutexGuard { .. }) {
                SpecMutexResourceKind::Guard
            } else {
                SpecMutexResourceKind::Live
            };
            let state = if *at_entry {
                scope.loop_entry_state.ok_or(ExecutionLimit::Paths)?
            } else {
                scope.state
            };
            let mutex_scope = SpecScope { state, ..scope };
            return Ok(evaluate_spec_retained_values_at_state_in(
                mutex_scope,
                std::slice::from_ref(mutex.as_ref()),
                assumptions,
                budget,
            )?
            .into_iter()
            .filter_map(|path| {
                let [mutex] = path.values.as_slice() else {
                    unreachable!("one mutex operand")
                };
                let resource = kind.resource_at(state, mutex.pointer()?.address())?;
                Some((resource.resource().clone(), path.facts, path.obligations))
            })
            .collect());
        }
        SpecResource::Instance { identity, at_entry } => {
            let state = if *at_entry {
                scope.loop_entry_state.ok_or(ExecutionLimit::Paths)?
            } else {
                scope.state
            };
            let instance = state
                .resource_instance_at_path(*identity, &[])
                .ok_or(ExecutionLimit::ResourceFieldInstanceUnavailable)?;
            let value = Resource::Instance(instance.clone());
            (vec![], Box::new(move |_| Some(value.clone())))
        }
        SpecResource::Value(value) => {
            let value = value.clone();
            (vec![], Box::new(move |_| Some(value.clone())))
        }
        SpecResource::Memory {
            base,
            start,
            end,
            element_width,
        } => {
            let element_width = *element_width;
            (
                vec![base.clone(), start.clone(), end.clone()],
                Box::new(move |values| {
                    let [base, start, end]: [ExecutionValue; 3] = values.try_into().ok()?;
                    let pointer = base.pointer()?;
                    let range = MemoryRange::from_retained_bounds(
                        pointer,
                        start.clone(),
                        end.clone(),
                        element_width,
                    )
                    .or_else(|| {
                        // A small unsigned end is accepted in a narrow segment with an int32 start.
                        match (start.written_machine()?, end.written_machine()?) {
                            ((MachineIntegerType::Int32, _), (MachineIntegerType::UInt64, _)) => {
                                MemoryRange::from_retained_bounds(
                                    pointer,
                                    start,
                                    end.narrow_range_index()?,
                                    element_width,
                                )
                            }
                            _ => None,
                        }
                    })?;
                    Some(Resource::Memory(range))
                }),
            )
        }
        SpecResource::Composite { .. }
        | SpecResource::Iterated { .. }
        | SpecResource::Token { .. }
        | SpecResource::PopulationAuthority { .. } => {
            unreachable!("retained resource arguments are evaluated above")
        }
    };
    Ok(
        evaluate_spec_retained_values_at_state_in(scope, &expressions, assumptions, budget)?
            .into_iter()
            .filter_map(|path| {
                build(path.values).map(|resource| (resource, path.facts, path.obligations))
            })
            .collect(),
    )
}

/// Lower a resource relation structurally. Naming a descriptor does not
/// establish a physical byte span, access permission, or ownership.
fn lower_spec_resource_relation_at_state_in(
    scope: SpecScope<'_>,
    left: &SpecResource,
    right: &SpecResource,
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
    relation: impl Fn(Resource, Resource) -> Proposition,
) -> ExecutionResult<Vec<SpecPropositionPath>> {
    let mut paths = Vec::new();
    for (left, left_facts, left_obligations) in
        evaluate_spec_resource_at_state_in(scope, left, assumptions, budget)?
    {
        let right_assumptions =
            assumptions_with_path_context(assumptions, &left_facts, &left_obligations);
        for (right, right_facts, right_obligations) in
            evaluate_spec_resource_at_state_in(scope, right, &right_assumptions, budget)?
        {
            let Some((facts, obligations)) = merge_execution_pure_facts_and_obligations_under(
                &left_facts,
                &left_obligations,
                &right_facts,
                &right_obligations,
                assumptions,
                &right_assumptions,
            ) else {
                continue;
            };
            let proposition = relation(left.clone(), right);
            paths.push(SpecPropositionPath {
                conjuncts: None,
                introductions: Vec::new(),
                proposition,
                facts,
                obligations,
            });
        }
    }
    Ok(paths)
}

#[allow(clippy::too_many_arguments)]
fn lower_spec_memory_loadable_at_state_in(
    scope: SpecScope<'_>,
    memory: &SpecPoint,
    base: &SpecExpression,
    start: &SpecExpression,
    end: &SpecExpression,
    element_width: u32,
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
    enforce_range_guards: bool,
) -> ExecutionResult<Vec<SpecPropositionPath>> {
    let state = scope.state;
    let loop_entry_state = scope.loop_entry_state;
    let seen_memory;
    let (memory, memory_point) = match memory {
        SpecPoint::Current => (state.memory(), state.memory_point()),
        SpecPoint::FunctionEntry | SpecPoint::LoopEntry => match loop_entry_state {
            Some(entry) => (entry.memory(), entry.memory_point()),
            None => return Ok(Vec::new()),
        },
        SpecPoint::At(point) => {
            seen_memory = point.seen_memory();
            (seen_memory.memory(), point.path_link().clone())
        }
    };
    Ok(evaluate_spec_retained_values_at_state_in(
        scope,
        &[base.clone(), start.clone(), end.clone()],
        assumptions,
        budget,
    )?
    .into_iter()
    .filter_map(|path| {
        let [base, start, end]: [ExecutionValue; 3] = path.values.try_into().ok()?;
        let base = base
            .shared_pointer()?
            .node()
            .address
            .written()
            .ok()?
            .clone();
        // A stated zero-to-uint64 span is wide even when both endpoints
        // happen to fit an int32 at this state.
        let start = if end.program_type() == ProgramType::UInt64
            && matches!(start.written_machine(), Some((MachineIntegerType::Int32, word))
                if matches!(word.written_input_view().written_leaf(),
                    Some(WrittenMachineLeaf::Literal(MachineIntegerType::Int32, 0))))
        {
            ExecutionValue::Native(ProgramValue::uint64_literal(0))
        } else {
            start
        };
        let range =
            MemoryRange::from_retained_address_bounds(base.clone(), start, end, element_width)?;
        let mut obligations = path.obligations;
        if range.kind() == RangeIndexKind::UInt64 {
            let canonical_bound = |bound: &StoredMachineTerm| match bound.operand_view() {
                MachineOperandView::Shared(_) => bound.clone(),
                MachineOperandView::Old(word) => StoredMachineTerm::new(
                    MachineIntegerType::UInt64,
                    crate::kernel::eval::canonical_term(word),
                ),
            };
            let (start, end) = range.retained_bounds();
            let range = MemoryRange::from_bound_operands(
                base.with_offset(crate::kernel::eval::canonical_offset_term(&base.offset)),
                canonical_bound(start),
                canonical_bound(end),
                element_width,
                RangeIndexKind::UInt64,
            );
            if enforce_range_guards {
                for guard in crate::kernel::memory_range_span_guards(&range) {
                    add_proof_obligation(&mut obligations, assumptions, guard)?;
                }
            }
            return Some(SpecPropositionPath {
                conjuncts: None,
                introductions: Vec::new(),
                proposition: range.loadable_fact(memory, memory_point.clone()),
                facts: path.facts,
                obligations,
            });
        }
        let (start, end) = range.retained_bounds();
        let base = if start.operand_view().written_input_view().written_word32() == Some(0) {
            base
        } else {
            let mut discarded_facts = ExecutionFacts::new();
            let start_offset = crate::kernel::canonicalized_offset_index_term(
                start.old_form().clone(),
                &mut discarded_facts,
            );
            base.with_offset(canonical_offset_sum(
                base.offset.clone(),
                canonical_scaled_offset(start_offset, i64::from(element_width)),
            ))
        };
        if enforce_range_guards {
            let (range_start, range_end) = (start.old_form().clone(), end.old_form().clone());
            match crate::kernel::memory_range_byte_count_span(
                range_start.clone(),
                range_end.clone(),
                element_width,
            ) {
                crate::kernel::MemoryRangeSpan::ConstantValid => {}
                // A constant range that is reversed or wider than a `u32`
                // byte span prunes this path. Record why: the surviving
                // path count alone said only "no path".
                crate::kernel::MemoryRangeSpan::ConstantInvalid {
                    element_count,
                    byte_limit,
                } => {
                    budget.record_dropped_range_span(element_count, element_width, byte_limit);
                    return None;
                }
                // The span half of the stated range. It is owed here
                // like any other side condition of the lowering, and a
                // site assuming the lowered proposition as a hypothesis
                // proved elsewhere assumes it with the rest.
                crate::kernel::MemoryRangeSpan::Guards(guards) => {
                    // Past one-byte elements the unsigned `fits` half is
                    // the signed count bound, which is the spelling a
                    // proof can write and a refusal can print.
                    let guards = if element_width > 1 {
                        crate::kernel::memory_range_span_guards(
                            &MemoryRange::new_with_element_width(
                                base.clone(),
                                range_start.clone(),
                                range_end.clone(),
                                element_width,
                            ),
                        )
                    } else {
                        guards
                    };
                    let ordered = Proposition::condition_is(
                        StoredConditionTerm::signed_less_equal(
                            range_start.clone(),
                            range_end.clone(),
                        ),
                        true,
                    );
                    for guard in guards {
                        // A guard this context refutes prunes the path;
                        // record which, as the constant case does.
                        let reversed = guard == ordered;
                        if add_proof_obligation(&mut obligations, assumptions, guard).is_none() {
                            budget.record_dropped_refuted_range_span(reversed);
                            return None;
                        }
                    }
                }
            }
        }
        Some(SpecPropositionPath {
            conjuncts: None,
            introductions: Vec::new(),
            proposition: Proposition::memory_loadable(
                memory,
                memory_point.clone(),
                base,
                range.loadable_byte_count(),
                false,
            ),
            facts: path.facts,
            obligations,
        })
    })
    .collect())
}

fn evaluate_spec_integer_pure_function_application_paths_in(
    scope: SpecScope<'_>,
    name: &str,
    arguments: &[SpecPureFunctionArgument],
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Vec<SpecIntegerPath>> {
    let mut paths = vec![(Vec::new(), ExecutionFacts::new(), Vec::new())];
    for argument in arguments {
        let mut next = Vec::new();
        for (values, facts, obligations) in paths {
            let path_assumptions = assumptions_with_path_context(assumptions, &facts, &obligations);
            let argument_paths = evaluate_spec_pure_function_argument_paths_in(
                scope,
                argument,
                &path_assumptions,
                budget,
            )?;
            let domain = paths_domain(argument_paths.iter().map(|path| {
                path.facts
                    .iter()
                    .map(|fact| fact.proposition().clone())
                    .chain(
                        path.obligations
                            .iter()
                            .map(|obligation| obligation.proposition().clone()),
                    )
                    .collect()
            }))
            .flatten();
            let argument_paths = argument_paths
                .into_iter()
                .map(|mut path| {
                    if let Some(domain) = domain.clone() {
                        retain_required_integer_obligation(
                            &mut path.obligations,
                            assumptions,
                            domain,
                        );
                    }
                    path
                })
                .collect::<Vec<_>>();
            let single_path = argument_paths.len() == 1;
            let mut prefix = Some(values);
            for (index, argument_path) in argument_paths.into_iter().enumerate() {
                if let Some((merged_facts, merged_obligations)) =
                    merge_execution_pure_facts_and_obligations(
                        &facts,
                        &obligations,
                        &argument_path.facts,
                        &argument_path.obligations,
                        assumptions,
                    )
                {
                    let mut merged_values = if single_path && index == 0 {
                        prefix.take().expect("single argument path owns its prefix")
                    } else {
                        prefix
                            .as_ref()
                            .expect("branched argument paths retain prefix")
                            .clone()
                    };
                    merged_values.push(argument_path.value);
                    next.push((merged_values, merged_facts, merged_obligations));
                }
            }
        }
        paths = next;
    }
    Ok(paths
        .into_iter()
        .map(|(arguments, facts, obligations)| SpecIntegerPath {
            value: (IntegerTerm::PureFunctionApplication(SharedPureApplication::intern_declared(
                name.to_string(),
                call_arguments(arguments),
                crate::kernel::DeclaredResultType::declared(KernelType::Integer),
            )))
            .into(),
            facts,
            obligations,
        })
        .collect())
}

/// An element index scaled to bytes, folded when the index is a constant.
fn canonical_scaled_offset(value: OldMachineTerm, byte_width: i64) -> AddressOffset {
    match value {
        literal_word if let Some(value) = literal_word.written_word32_bits() => {
            AddressOffset::constant((constant_u32(value) as i32 as i64) * byte_width)
        }
        value => AddressOffset::scaled_int32_node(value, byte_width),
    }
}

/// `left + right` on offsets with constants folded and zero addends dropped.
fn canonical_offset_sum(left: AddressOffset, right: AddressOffset) -> AddressOffset {
    if let (OffsetView::Constant(left), OffsetView::Constant(right)) = (left.view(), right.view()) {
        return AddressOffset::constant(left + right);
    }
    if matches!(left.view(), OffsetView::Constant(0)) {
        return right;
    }
    if matches!(right.view(), OffsetView::Constant(0)) {
        return left;
    }
    AddressOffset::raw_add(left, right)
}

fn lower_spec_disjunction_at_state_in(
    scope: SpecScope<'_>,
    left: &SpecProposition,
    right: &SpecProposition,
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Vec<SpecPropositionPath>> {
    let mut paths = Vec::new();
    for left_path in lower_spec_proposition_at_state_with_algebraic_bindings_in(
        scope,
        left,
        assumptions,
        budget,
    )? {
        // The right side matters only where the left fails, as with
        // `implies`: it is lowered assuming the left's negation and its
        // obligations are owed only there. A guard such as
        // `b == 0 or a <= MAX / b` then lowers as written whatever the facts.
        let negated_left = match &left_path.proposition {
            Proposition::ConditionIs(condition, value) => {
                Proposition::condition_is(condition.clone(), !value)
            }
            Proposition::Not(body) => body.as_ref().clone(),
            proposition => Proposition::Not(Box::new(proposition.clone())),
        };
        let right_assumptions =
            assumptions_with_path_context(assumptions, &left_path.facts, &left_path.obligations)
                .assume_proposition(negated_left);
        let right_paths = lower_spec_proposition_at_state_with_algebraic_bindings_in(
            scope,
            right,
            &right_assumptions,
            budget,
        )?;
        // Preserve a defined disjunction even when its left side is true:
        // its logical structure still belongs to the proof. An intrinsically
        // undefined right side need not denote anything when the left holds.
        if constant_spec_condition_value(&left_path.proposition) == Some(true)
            && right_paths.iter().all(|path| {
                path.obligations.iter().any(|obligation| {
                    obligation.evaluation_domain
                        && constant_spec_condition_value(obligation.proposition()) == Some(false)
                })
            })
        {
            paths.push(left_path);
            continue;
        }
        if right_paths.is_empty() {
            return Err(ExecutionLimit::DisjunctionRightUndefined);
        }
        for right_path in right_paths {
            let guarded_right_obligations = right_path
                .obligations
                .iter()
                .filter(
                    |obligation| match (&left_path.proposition, obligation.proposition()) {
                        (Proposition::ConditionIs(left, a), Proposition::ConditionIs(right, b))
                            if left == right && a != b =>
                        {
                            false
                        }
                        (Proposition::Not(left), right) if left.as_ref() == right => false,
                        (left, Proposition::Not(right)) if left == right.as_ref() => false,
                        _ => true,
                    },
                )
                .cloned()
                .map(|obligation| {
                    let left = left_path.proposition.clone();
                    obligation.map_proposition(|proposition| {
                        Proposition::Or(Box::new(left), Box::new(proposition))
                    })
                })
                .collect::<Vec<_>>();
            if let Some((facts, obligations)) = merge_execution_pure_facts_and_obligations(
                &left_path.facts,
                &left_path.obligations,
                &right_path.facts,
                &guarded_right_obligations,
                assumptions,
            ) {
                paths.push(SpecPropositionPath {
                    conjuncts: None,
                    introductions: Vec::new(),
                    proposition: Proposition::Or(
                        Box::new(left_path.proposition.clone()),
                        Box::new(right_path.proposition),
                    ),
                    facts,
                    obligations,
                });
            }
        }
    }
    Ok(paths)
}

/// Keep Integer operands in the output. Only two atomic observation/literal
/// roots can use the existing machine-comparison spelling rule; that selected
/// reader never needs an arithmetic, call, fold or match prefix.
fn retained_integer_comparison(
    left: &IntegerResult,
    operator: IntegerComparisonOperator,
    right: &IntegerResult,
) -> (StoredConditionTerm, bool) {
    let arguments = [left.clone().into_kernel(), right.clone().into_kernel()];
    if let Some(result) = crate::kernel::machine_integer::comparison::stored_machine_spelling(
        operator,
        arguments.each_ref(),
    ) {
        return result;
    }
    let root = KernelTerm::integer_comparison(operator, arguments).expect("Integer operands");
    (
        StoredConditionTerm::from_root(root).expect("logical comparison"),
        true,
    )
}

fn evaluate_spec_comparison_operand_in(
    scope: SpecScope<'_>,
    operand: &SpecExpression,
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Vec<SpecExpressionPath>> {
    // The signed-order checker reduces a match at the operand root.
    let previous = budget.retain_known_matches;
    budget.retain_known_matches = previous
        || (!budget.conditional_guard
            && matches!(operand, SpecExpression::AlgebraicMatch { scrutinee, arms }
                if matches!(scrutinee.node, SpecAlgebraicExpressionNode::Constructor { .. })
                    && spec_scalar_match_is_pure_int32(scrutinee, arms)));
    let paths = evaluate_spec_expression_paths_with_algebraic_bindings_in(
        scope,
        operand,
        assumptions,
        budget,
    );
    budget.retain_known_matches = previous;
    paths
}

fn lower_spec_comparison_proposition_at_state_in(
    scope: SpecScope<'_>,
    left: &SpecExpression,
    operator: ComparisonOperator,
    right: &SpecExpression,
    ieee_equality: bool,
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Vec<SpecPropositionPath>> {
    if !budget.checked_reads
        && !budget.machine_result_production_disabled
        && let Some((format, left, left_steps)) = literal_float_predicate_operand(left)
        && let Some((right_format, right, right_steps)) = literal_float_predicate_operand(right)
        && format == right_format
    {
        let exact = !ieee_equality
            && matches!(
                operator,
                ComparisonOperator::Equal | ComparisonOperator::NotEqual
            );
        let root = if exact {
            KernelTerm::float_identity(format, [left, right])
        } else {
            KernelTerm::float_compare(format, operator, [left, right])
        }
        .expect("same float format");
        return literal_float_predicate_path(
            root,
            left_steps + right_steps,
            !exact || operator == ComparisonOperator::Equal,
            budget,
        );
    }
    let share_operand = if !ieee_equality
        && let SpecExpression::AlgebraicMatch { scrutinee, arms } = left
        && left == right
        && matches!(
            operator,
            ComparisonOperator::Equal | ComparisonOperator::NotEqual
        ) {
        if budget.checked_reads || !spec_scalar_match_is_pure_int32(scrutinee, arms) {
            // Other scalar match forms still use the compatibility reflexivity rule.
            return Ok(vec![SpecPropositionPath {
                conjuncts: None,
                introductions: Vec::new(),
                proposition: Proposition::condition_is(
                    crate::kernel::StoredConditionTerm::constant(
                        operator == ComparisonOperator::Equal,
                    ),
                    true,
                ),
                facts: ExecutionFacts::new(),
                obligations: Vec::new(),
            }]);
        }
        true
    } else {
        false
    };
    let mut paths = Vec::new();
    let left_paths = evaluate_spec_comparison_operand_in(scope, left, assumptions, budget)?;
    let left_path_count = left_paths.len();
    let mut right_path_count = 0usize;
    let mut merge_failure_count = 0usize;
    let mut rejected_comparison = None;
    for left_path in left_paths {
        let right_assumptions =
            assumptions_with_path_context(assumptions, &left_path.facts, &left_path.obligations);
        let right_paths = if share_operand {
            // The same pure match in the same scope can share its lowered arm binders.
            vec![SpecExpressionPath {
                value: left_path.value.clone(),
                facts: ExecutionFacts::new(),
                obligations: Vec::new(),
            }]
        } else {
            evaluate_spec_comparison_operand_in(scope, right, &right_assumptions, budget)?
        };
        right_path_count = right_path_count.saturating_add(right_paths.len());
        for right_path in right_paths {
            let Some((facts, obligations)) = merge_execution_pure_facts_and_obligations_under(
                &left_path.facts,
                &left_path.obligations,
                &right_path.facts,
                &right_path.obligations,
                assumptions,
                &right_assumptions,
            ) else {
                merge_failure_count = merge_failure_count.saturating_add(1);
                continue;
            };
            let proposition = if ieee_equality {
                left_path.value.ieee_float_equality(&right_path.value)
            } else {
                left_path.value.comparison_in(
                    operator,
                    &right_path.value,
                    budget.conditional_guard,
                )?
            };
            if let Some(proposition) = proposition {
                paths.push(SpecPropositionPath {
                    conjuncts: None,
                    introductions: Vec::new(),
                    proposition,
                    facts,
                    obligations,
                });
            } else {
                rejected_comparison.get_or_insert((
                    left_path.value.program_type(),
                    operator,
                    right_path.value.program_type(),
                ));
            }
        }
    }
    if paths.is_empty()
        && let Some(comparison) = rejected_comparison
    {
        budget.dropped_comparison.get_or_insert(comparison);
    }
    if paths.is_empty() && crate::instrumentation::enabled() {
        crate::instrumentation::emit(crate::instrumentation::VerificationEvent::Diagnostic(
            format!(
                "spec comparison produced no paths: {left_path_count} left paths, {right_path_count} right paths, {merge_failure_count} inconsistent merges"
            ),
        ));
    }
    Ok(paths)
}

fn lower_mutex_held_at_state_in(
    scope: SpecScope<'_>,
    mutex: &SpecExpression,
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Vec<SpecPropositionPath>> {
    let state = scope.state;
    let paths = evaluate_spec_expression_paths_with_algebraic_bindings_in(
        scope,
        mutex,
        assumptions,
        budget,
    )?;
    Ok(paths
        .into_iter()
        .map(|path| {
            let Some(mutex) = path.value.pointer() else {
                return invalid_mutex_held_path(
                    path.facts,
                    path.obligations,
                    "held expects one mutex pointer",
                );
            };
            if state.preserves_mutex_protocols
                && (state.mutex_ledger.is_none() || state.opaque_mutex_acquisitions.is_some())
            {
                let guard = super::mutexes::guard_resource(state, mutex.address(), true)
                    .expect("abstract guard description");
                // The guard is matched as written: the facts never make
                // an aliased mutex held.
                if state
                    .resources
                    .satisfies_fact(&guard, &PureFactContext::new())
                {
                    return SpecPropositionPath {
                        conjuncts: None,
                        introductions: Vec::new(),
                        proposition: Proposition::condition_is(
                            StoredConditionTerm::constant(true),
                            true,
                        ),
                        facts: path.facts,
                        obligations: path.obligations,
                    };
                }
                return invalid_mutex_held_path(
                    path.facts,
                    path.obligations,
                    "held cannot inspect an opaque contract protocol",
                );
            }
            let held = state.mutex_ledger.as_ref().map_or_else(
                || StoredConditionTerm::constant(false),
                |ledger| ledger.held_condition(mutex.address()),
            );
            SpecPropositionPath {
                conjuncts: None,
                introductions: Vec::new(),
                proposition: Proposition::condition_is(held, true),
                facts: path.facts,
                obligations: path.obligations,
            }
        })
        .collect())
}

fn lower_spec_predicate_proposition_at_state_in(
    scope: SpecScope<'_>,
    name: &str,
    arguments: &[SpecPredicateArgument],
    resource_state_dependent: bool,
    resource_snapshot: Option<&crate::kernel::SpecPredicateSnapshot>,
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Vec<SpecPropositionPath>> {
    if name == "ieee_eq" {
        let [
            SpecPredicateArgument::Value(left),
            SpecPredicateArgument::Value(right),
        ] = arguments
        else {
            return Ok(Vec::new());
        };
        return lower_spec_comparison_proposition_at_state_in(
            scope,
            left,
            ComparisonOperator::Equal,
            right,
            true,
            assumptions,
            budget,
        );
    }
    let state = scope.state;
    let loop_entry_state = scope.loop_entry_state;
    // Byte order belongs to the target, not to a memory or resource state.
    if name == LITTLE_ENDIAN_PREDICATE_NAME {
        if !arguments.is_empty() {
            return Ok(Vec::new());
        }
        return Ok(vec![SpecPropositionPath {
            conjuncts: None,
            introductions: Vec::new(),
            proposition: Proposition::Predicate {
                name: name.into(),
                arguments: vec![],
            },
            facts: ExecutionFacts::new(),
            obligations: Vec::new(),
        }]);
    }
    // `is_a<T>(p)` is the type-evidence fact about `p` alone, the same fact
    // a typed call's domain records, with no state argument.
    if crate::kernel::object_types::is_object_type_predicate_name(name) {
        let [SpecPredicateArgument::Value(pointer)] = arguments else {
            return Ok(Vec::new());
        };
        return Ok(evaluate_spec_expression_paths_with_algebraic_bindings_in(
            scope,
            pointer,
            assumptions,
            budget,
        )?
        .into_iter()
        .map(|path| SpecPropositionPath {
            conjuncts: None,
            introductions: Vec::new(),
            proposition: Proposition::Predicate {
                name: name.to_string(),
                arguments: vec![Term::ProgramValue(path.value.into())],
            },
            facts: path.facts,
            obligations: path.obligations,
        })
        .collect());
    }
    // A function-contract fact describes the behavior of its pointer value;
    // it is independent of the caller's current resource-population state.
    // Keeping the uniform predicate state argument canonical lets a closed
    // pure theorem establish the same fact at every later application site.
    let predicate_state = if !predicate_dependencies::predicate_quotes_population_state(
        name,
        resource_state_dependent,
    ) {
        ExecutionState::new()
    } else {
        use crate::kernel::SpecPredicateSnapshot;
        match resource_snapshot {
            None => state.resource_state_source(),
            Some(SpecPredicateSnapshot::FunctionEntry) => {
                let Some(entry) = loop_entry_state else {
                    return Ok(Vec::new());
                };
                entry.resource_state_source()
            }
            Some(SpecPredicateSnapshot::Recorded(recorded)) => recorded.as_ref().clone(),
        }
    };
    let mut paths = vec![SpecPropositionPath {
        conjuncts: None,
        introductions: Vec::new(),
        proposition: Proposition::Predicate {
            name: name.to_string(),
            arguments: vec![Term::ExecutionState(Box::new(predicate_state))],
        },
        facts: Vec::new().into(),
        obligations: Vec::new(),
    }];

    for argument in arguments {
        let (argument_paths, memory) = match argument {
            SpecPredicateArgument::Algebraic(expression) => {
                let paths = evaluate_spec_algebraic_at_state_with_bindings_in(
                    scope,
                    expression,
                    assumptions,
                    budget,
                )?;
                (
                    paths
                        .into_iter()
                        .map(|path| path.map_value(|value| SpecValue::Shared(value.into_kernel())))
                        .collect(),
                    None,
                )
            }
            SpecPredicateArgument::Value(expression) => (
                evaluate_spec_expression_paths_with_algebraic_bindings_in(
                    scope,
                    expression,
                    assumptions,
                    budget,
                )?,
                None,
            ),
            SpecPredicateArgument::ArrayRef { point, pointer } => (
                evaluate_spec_expression_paths_with_algebraic_bindings_in(
                    scope,
                    pointer,
                    assumptions,
                    budget,
                )?,
                Some(point),
            ),
        };
        let mut next_paths = Vec::new();
        for prefix_path in paths {
            let path_assumptions = assumptions_with_path_context(
                assumptions,
                &prefix_path.facts,
                &prefix_path.obligations,
            );
            for argument_path in &argument_paths {
                let Some((facts, obligations)) = merge_execution_pure_facts_and_obligations(
                    &prefix_path.facts,
                    &prefix_path.obligations,
                    &argument_path.facts,
                    &argument_path.obligations,
                    &path_assumptions,
                ) else {
                    continue;
                };
                let Proposition::Predicate {
                    name,
                    mut arguments,
                } = prefix_path.proposition.clone()
                else {
                    unreachable!("predicate lowering should carry predicate propositions")
                };
                if let Some(source) = memory {
                    let source = match source {
                        SpecPoint::Current => state.program_point(),
                        SpecPoint::FunctionEntry | SpecPoint::LoopEntry => {
                            let Some(entry_state) = loop_entry_state else {
                                continue;
                            };
                            entry_state.program_point()
                        }
                        SpecPoint::At(point) => point.clone(),
                    };
                    let point = predicate_array_read_point(source, argument_path.value.pointer());
                    arguments.push(Term::ArrayReadPoint(point));
                }
                arguments.push(Term::ProgramValue(argument_path.value.clone().into()));
                next_paths.push(SpecPropositionPath {
                    conjuncts: None,
                    introductions: Vec::new(),
                    proposition: Proposition::Predicate { name, arguments },
                    facts,
                    obligations,
                });
            }
        }
        paths = next_paths;
    }

    if name == SAME_ALLOCATION_PREDICATE_NAME {
        for path in &mut paths {
            let Proposition::Predicate { arguments, .. } = &path.proposition else {
                unreachable!("predicate lowering retains its proposition carrier")
            };
            let [
                Term::ExecutionState(_),
                Term::ProgramValue(left),
                Term::ProgramValue(right),
            ] = arguments.as_slice()
            else {
                return Ok(Vec::new());
            };
            let (Some(left), Some(right)) = (left.value().pointer(), right.value().pointer())
            else {
                return Ok(Vec::new());
            };
            if !left.program_type().is_object_pointer() || !right.program_type().is_object_pointer()
            {
                return Ok(Vec::new());
            }
            // The fact stays one predicate, so it raises to itself. Admitting it
            // relates the two provenances (`PureFactContext::adjust_same_allocation_fact`).
        }
    }
    Ok(paths)
}

fn invalid_mutex_held_path(
    facts: ExecutionFacts,
    mut obligations: Vec<ProofObligation>,
    context: &str,
) -> SpecPropositionPath {
    let refusal = super::loops::false_equals_true_proposition();
    let mut obligation =
        ProofObligation::verification_condition(refusal.clone()).with_context(context);
    obligation.invalid_mutex_held_observation = true;
    obligations.push(obligation);
    SpecPropositionPath {
        conjuncts: None,
        introductions: Vec::new(),
        proposition: refusal,
        facts,
        obligations,
    }
}

/// Evaluates one specification expression with explicit algebraic bindings
/// and no loop-entry state. This is the shape a declared pure function
/// body is evaluated in: its parameters are the bindings and its locals.
fn evaluate_spec_expression_paths_with_bindings_in(
    state: &ExecutionState,
    expression: &SpecExpression,
    assumptions: &PureFactContext,
    algebraic_bindings: &BTreeMap<BindingName, AlgebraicTerm>,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Vec<SpecExpressionPath>> {
    evaluate_spec_expression_paths_with_algebraic_bindings_in(
        SpecScope::new(state, None, algebraic_bindings),
        expression,
        assumptions,
        budget,
    )
}

/// One lowered Integer specification expression's values at `state`.
///
/// A `decreases` component names no state of its own, so there is no
/// loop-entry state and no algebraic binding to supply: the kernel picks
/// the state and this reads the one declared expression there.
fn evaluate_spec_integer_measure_paths_in(
    state: &ExecutionState,
    expression: &SpecIntegerExpression,
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Vec<SpecIntegerPath>> {
    evaluate_spec_integer_expression_paths_in(
        SpecScope::unbound(state, None),
        expression,
        assumptions,
        budget,
    )
}

fn evaluate_spec_expression_paths_with_loop_entry_in(
    state: &ExecutionState,
    expression: &SpecExpression,
    loop_entry_state: Option<&ExecutionState>,
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Vec<SpecExpressionPath>> {
    evaluate_spec_expression_paths_with_algebraic_bindings_in(
        SpecScope::unbound(state, loop_entry_state),
        expression,
        assumptions,
        budget,
    )
}

fn evaluate_spec_expression_paths_with_algebraic_bindings_in(
    scope: SpecScope<'_>,
    expression: &SpecExpression,
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Vec<SpecExpressionPath>> {
    // Attempt one complete arithmetic tree. If it contains a deferred operand,
    // do not repeatedly prepare its growing prefixes during legacy evaluation.
    let candidate = !budget.machine_preparation_disabled
        && matches!(
            expression,
            SpecExpression::Add(..)
                | SpecExpression::Subtract(..)
                | SpecExpression::Multiply(..)
                | SpecExpression::Divide(..)
                | SpecExpression::Remainder(..)
                | SpecExpression::ShiftLeft(..)
                | SpecExpression::ShiftRight(..)
        );
    if candidate {
        if let Some(mut prepared) = shared_machine::prepare(expression, budget)? {
            let value = prepared.value;
            apply_held_resource_domain_policy(&mut prepared.obligations, assumptions);
            return Ok(vec![SpecExpressionPath {
                value: value.into(),
                facts: Vec::new().into(),
                obligations: prepared.obligations,
            }]);
        }
        budget.machine_preparation_disabled = true;
    }
    let paths = evaluate_spec_expression_dispatch(scope, expression, assumptions, budget);
    if candidate {
        budget.machine_preparation_disabled = false;
    }
    paths
}

fn evaluate_spec_expression_dispatch(
    scope: SpecScope<'_>,
    expression: &SpecExpression,
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Vec<SpecExpressionPath>> {
    let mut steps = Vec::new();
    let mut current = expression;
    loop {
        match current {
            SpecExpression::Add(left, right)
                if matches!(right.as_ref(), SpecExpression::Value(_)) =>
            {
                steps.push(SpecScalarChainStep::Add(right));
                current = left;
            }
            SpecExpression::Cast(operand, target)
                if !budget.pointer_cast_operand
                    && matches!(
                        target,
                        ProgramType::Int32
                            | ProgramType::UInt32
                            | ProgramType::Int64
                            | ProgramType::UInt64
                    ) =>
            {
                steps.push(SpecScalarChainStep::Cast(*target));
                current = operand;
            }
            _ => break,
        }
    }
    if steps.len() > 1 {
        return evaluate_spec_add_chain_paths_in(scope, current, &steps, assumptions, budget);
    }
    // Only the explicit cast operand reads a complete C representation.
    // Pure functions, model fields and mathematical lets remain numeric.
    let saved = budget.pointer_cast_operand;
    budget.pointer_cast_operand &= matches!(
        expression,
        SpecExpression::ProgramExpression(_)
            | SpecExpression::MemoryLoad { .. }
            | SpecExpression::AggregateFieldValue { .. }
            | SpecExpression::Value(_)
            | SpecExpression::LoopEntryState(_)
            | SpecExpression::Cast(_, _)
            | SpecExpression::Add(_, _)
            | SpecExpression::BitwiseAnd(_, _)
            | SpecExpression::BitwiseOr(_, _)
            | SpecExpression::BitwiseNot(_)
    );
    let keep_representation = budget.pointer_cast_operand;
    // A logical word read names its written cell. Only an explicit pointer
    // cast asks history to recover the complete pointer-carrying word.
    let _word_representation = (keep_representation
        || matches!(
            expression,
            SpecExpression::MemoryLoad {
                value_type: ProgramType::UInt64 | ProgramType::Int64,
                ..
            }
        ))
    .then(|| crate::kernel::eval::WordRepresentationScope::enter(keep_representation));
    let paths = evaluate_spec_expression_paths_with_algebraic_bindings_one_in(
        scope,
        expression,
        assumptions,
        budget,
    );
    budget.pointer_cast_operand = saved;
    let paths = paths?;
    if keep_representation {
        return Ok(paths);
    }
    // Integer specifications observe mathematical values, not the hidden
    // representation of a complete C word. Model congruence cannot copy it.
    Ok(paths
        .into_iter()
        .map(|mut path| {
            path.value = path.value.numeric();
            path
        })
        .collect())
}

enum SpecScalarChainStep<'a> {
    Add(&'a SpecExpression),
    Cast(ProgramType),
}

fn apply_spec_cast(
    value: ProgramValue,
    target_type: ProgramType,
    facts: ExecutionFacts,
    mut obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Vec<ExpressionPath> {
    // A specification's cast is C's conversion, modulo 2^N,
    // as the same cast in C source is; `to_T(...)` is the
    // checked conversion.
    let outcome = cast_program_value_to_type(
        value,
        target_type,
        crate::kernel::eval::IntegerConversion::Modular,
        &mut obligations,
        assumptions,
    )
    .map(ExpressionOutcome::Value)
    .unwrap_or_else(ExpressionOutcome::RuntimeError);
    vec![ExpressionPath {
        outcome,
        facts,
        obligations,
    }]
}

fn evaluate_spec_add_chain_paths_in(
    scope: SpecScope<'_>,
    base: &SpecExpression,
    steps: &[SpecScalarChainStep<'_>],
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Vec<SpecExpressionPath>> {
    let state = scope.state;
    let mut paths = evaluate_spec_expression_paths_with_algebraic_bindings_in(
        scope,
        base,
        assumptions,
        budget,
    )?;
    for step in steps.iter().rev() {
        budget.consume_expression_step()?;
        let mut next = Vec::new();
        let right = match step {
            SpecScalarChainStep::Cast(target) => {
                for mut path in paths {
                    if !budget.machine_result_production_disabled
                        && shared_machine::call_cast_refused(&path.value, *target)
                    {
                        budget
                            .dropped_runtime_error
                            .get_or_insert(RuntimeError::TypeMismatch);
                        continue;
                    }
                    if let Some(value) = shared_machine::cast_in_evaluation(
                        &path.value,
                        *target,
                        !budget.machine_result_production_disabled,
                    ) {
                        path.value = value.into();
                        next.push(path);
                        continue;
                    }
                    if !budget.machine_result_production_disabled
                        && matches!(path.value, SpecValue::Shared(_))
                        && path.value.program_type() == *target
                    {
                        next.push(path);
                    } else {
                        next.extend(spec_value_paths_in(
                            apply_spec_cast(
                                path.value.into_native(),
                                *target,
                                path.facts,
                                path.obligations,
                                assumptions,
                            ),
                            budget,
                        ));
                    }
                }
                paths = next;
                continue;
            }
            SpecScalarChainStep::Add(right) => *right,
        };
        for left_path in paths {
            let right_assumptions = assumptions_with_path_context(
                assumptions,
                &left_path.facts,
                &left_path.obligations,
            );
            for right_path in evaluate_spec_expression_paths_with_algebraic_bindings_in(
                scope,
                right,
                &right_assumptions,
                budget,
            )? {
                let Some((facts, obligations)) = merge_execution_pure_facts_and_obligations_under(
                    &left_path.facts,
                    &left_path.obligations,
                    &right_path.facts,
                    &right_path.obligations,
                    assumptions,
                    &right_assumptions,
                ) else {
                    continue;
                };
                if left_path.value.program_type() == ProgramType::Bool
                    || right_path.value.program_type() == ProgramType::Bool
                {
                    return Err(ExecutionLimit::BoolArithmetic);
                }
                if let Some(mut result) = shared_machine::apply_values(
                    Some(MachineBinaryOp::Add),
                    &left_path.value,
                    &right_path.value,
                    budget,
                ) {
                    apply_held_resource_domain_policy(&mut result.obligations, assumptions);
                    let mut obligations = obligations;
                    obligations.extend(result.obligations);
                    next.push(SpecExpressionPath {
                        value: result.value.into(),
                        facts,
                        obligations,
                    });
                    continue;
                }
                next.extend(spec_value_paths_in(
                    apply_spec_arithmetic(
                        crate::kernel::MachineBinaryOp::Add,
                        left_path.value.clone().into_native(),
                        right_path.value.into_native(),
                        facts,
                        obligations,
                        assumptions,
                        |left, right, facts, obligations, context| {
                            apply_program_add(
                                state,
                                left,
                                right,
                                None,
                                None,
                                facts,
                                obligations,
                                context,
                            )
                        },
                    ),
                    budget,
                ));
            }
        }
        paths = next;
    }
    Ok(paths)
}

/// Rebase only the syntactic object projection. A loaded/aliased C pointer
/// cannot use this operation to gain access to a retained logical value.
fn aggregate_projection_pointer(
    expression: &SpecExpression,
    parameter: &BindingName,
    slot: &Address,
) -> Option<SpecExpression> {
    match expression {
        SpecExpression::ProgramExpression(ProgramExpression::Variable(name))
            if name == parameter =>
        {
            Some(SpecExpression::value(ProgramValue::pointer(slot.clone())))
        }
        SpecExpression::Subobject { pointer, width } => Some(SpecExpression::Subobject {
            pointer: Box::new(aggregate_projection_pointer(pointer, parameter, slot)?),
            width: *width,
        }),
        SpecExpression::PointerOffset {
            pointer,
            elements,
            byte_width,
        } => Some(SpecExpression::PointerOffset {
            pointer: Box::new(aggregate_projection_pointer(pointer, parameter, slot)?),
            elements: elements.clone(),
            byte_width: *byte_width,
        }),
        _ => None,
    }
}

#[cfg(test)]
mod aggregate_value_tests;

fn combine_resource_count(
    operator: MachineBinaryOp,
    operands: [MachineOperandView<'_>; 2],
) -> KernelTerm {
    let format = MachineIntegerType::Int32;
    let children = operands.map(|operand| match operand {
        MachineOperandView::Shared(root) => root.clone(),
        MachineOperandView::Old(word) => {
            let word = OldMachineTerm::operand32(format, word.clone());
            KernelTerm::retained_native_machine_operand(format, &word)
        }
    });
    let written = KernelTerm::machine_binary_shared(format, operator, children.clone());
    crate::kernel::proof::equality_rewrite::rebuild_selected_machine_node(&written, &children)
        .expect("signed count addition or subtraction")
}

/// Keep the optional Count-state selection off the recursive expression
/// evaluator's stack. Ordinary expressions do not need an owned ExecutionState.
fn evaluate_resource_count_paths(
    scope: SpecScope<'_>,
    name: &str,
    arguments: &[Option<SpecExpression>],
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Vec<SpecExpressionPath>> {
    let state = scope.state;
    // A predicate records immutable observations, not execution custody. Restore
    // its captured read witness only inside this evaluator; no resource step
    // sees this context, and the numeric model remains the captured ledger.
    let predicate_state = state
        .population_effects
        .predicate_count_permissions
        .as_ref()
        .map(|permissions| {
            let mut observed = state.clone();
            observed.resources = permissions.resources.as_ref().clone();
            std::sync::Arc::make_mut(&mut observed.population_effects)
                .predicate_count_permissions = None;
            observed
        });
    let state = predicate_state.as_ref().unwrap_or(state);
    let mut argument_paths = vec![(
        Vec::<Option<AlgebraicValue>>::new(),
        ExecutionFacts::new(),
        Vec::new(),
    )];
    for argument in arguments {
        let mut next = Vec::new();
        for (values, facts, obligations) in argument_paths {
            let Some(argument) = argument else {
                let mut next_values = values;
                next_values.push(None);
                next.push((next_values, facts, obligations));
                continue;
            };
            let path_assumptions = assumptions_with_path_context(assumptions, &facts, &obligations);
            for argument_path in evaluate_spec_expression_paths_with_algebraic_bindings_in(
                SpecScope { state, ..scope },
                argument,
                &path_assumptions,
                budget,
            )? {
                let Some((merged_facts, merged_obligations)) =
                    merge_execution_pure_facts_and_obligations_under(
                        &facts,
                        &obligations,
                        &argument_path.facts,
                        &argument_path.obligations,
                        assumptions,
                        &path_assumptions,
                    )
                else {
                    continue;
                };
                let mut next_values = values.clone();
                next_values.push(Some(AlgebraicValue::Program(
                    argument_path.value.into_native(),
                )));
                next.push((next_values, merged_facts, merged_obligations));
            }
        }
        argument_paths = next;
    }
    argument_paths
        .into_iter()
        .map(|(arguments, mut facts, mut obligations)| {
            let path_assumptions = assumptions_with_path_context(assumptions, &facts, &obligations);
            {
                let Some(Some(AlgebraicValue::Program(ProgramValue::Pointer(_)))) =
                    arguments.first()
                else {
                    return Err(ExecutionLimit::AuthorityCountNeedsExactPointer);
                };
                let exact = arguments.len() > 1 && arguments.iter().all(Option::is_some);
                if !exact && arguments.iter().skip(1).any(Option::is_some) {
                    return Err(ExecutionLimit::AuthorityCountNeedsExactPointer);
                }
                let member = exact.then(|| {
                    ResourceDescription::new(
                        name.to_owned(),
                        arguments
                            .iter()
                            .map(|value| value.clone().expect("exact argument"))
                            .collect::<Vec<_>>()
                            .into(),
                        ResourceFieldSchema::new(vec![]).expect("empty resource schema"),
                    )
                });
                let description = ResourceDescription::new(
                    name.to_owned(),
                    vec![arguments[0].clone().expect("checked anchor")].into(),
                    ResourceFieldSchema::new(vec![]).expect("empty resource schema"),
                );
                let description = if arguments.len() > 1 {
                    description
                        .with_population_arity(arguments.len())
                        .map_err(|_| ExecutionLimit::AuthorityCountNeedsExactPointer)?
                } else {
                    description
                };
                let creation = state
                    .population_effects
                    .creation
                    .as_ref()
                    .ok_or(ExecutionLimit::AuthorityCountNeedsOwnership)?;
                // Count observes an already owned authority; pointer equality
                // never creates or transfers one. The anchor is used as
                // written, authenticating the held description in the live
                // ledger before using its count.
                let owned_description = |candidate: &ResourceDescription| {
                    let candidate = creation.population_type_description(candidate);
                    let required =
                        ResourceFact::own(Resource::PopulationAuthority(candidate.clone()));
                    state
                        .resources()
                        .directly_supporting_fact(&required, &path_assumptions)
                        .and_then(|fact| fact.owned_resource())
                        .and_then(|resource| match resource {
                            Resource::PopulationAuthority(owned)
                                if creation.owns_population_authority(owned) =>
                            {
                                Some(owned.clone())
                            }
                            _ => None,
                        })
                };
                let canonical = owned_description(&description);
                let description =
                    canonical.unwrap_or_else(|| creation.population_type_description(&description));
                let Some(pointer) = description.arguments().only_pointer() else {
                    return Err(ExecutionLimit::AuthorityCountNeedsExactPointer);
                };
                let anchor = pointer.address();
                // Consuming an authority after its population is proved empty
                // preserves that exact zero as an immutable observation. It
                // does not restore ownership or permission to change members.
                if creation.checked_empty_population(&description) {
                    return Ok(SpecExpressionPath {
                        value: ProgramValue::int32_literal(0).into(),
                        facts,
                        obligations,
                    });
                }
                // An outstanding locked worker changes this population at an
                // unknown time before its join, so no total is current.
                if state
                    .thread_ledger
                    .as_ref()
                    .is_some_and(|ledger| ledger.defers_population_change(&description))
                {
                    return Err(ExecutionLimit::AuthorityCountPendingLockedWorker);
                }
                let authority =
                    ResourceFact::own(Resource::PopulationAuthority(description.clone()));
                if !state
                    .resources
                    .satisfies_fact(&authority, &path_assumptions)
                    && !creation.checked_control_count_permission(
                        state,
                        &description,
                        &path_assumptions,
                    )
                {
                    return Err(
                        if state
                            .thread_ledger
                            .as_ref()
                            .is_some_and(|ledger| ledger.lends_population_authority(&description))
                        {
                            ExecutionLimit::AuthorityCountLentToWorker
                        } else {
                            ExecutionLimit::AuthorityCountNeedsOwnership
                        },
                    );
                }
                let symbolic = if let Some(member) = member {
                    let mut arguments = member.arguments().to_vec();
                    arguments[0] = description
                        .arguments()
                        .get(0)
                        .expect("argument index")
                        .into_native();
                    let member = ResourceDescription::new(
                        name.to_owned(),
                        arguments.into(),
                        description.schema().clone(),
                    );
                    Some(
                        creation
                            .observe_exact_member(&member)
                            .map_err(|_| ExecutionLimit::AuthorityCountNeedsResolvedMember)?,
                    )
                } else {
                    creation.observe_symbolic(&description)
                };
                if let Some(symbolic) = symbolic {
                    // An imported control's checked equality to a population
                    // count entails this bound, including any member owned by
                    // the helper at entry. It is not an arbitrary C assumption.
                    let minimum = symbolic.entry_lower_bound();
                    facts.push(ExecutionPureFact::certified(minimum.clone()));
                    // The composed quantity is itself signed arithmetic. A
                    // wrapped inner sum must not disappear inside entry + delta.
                    if let Some((true, quantity)) = &symbolic.symbolic_delta
                        && symbolic.delta > 0
                    {
                        let numerical = OldMachineTerm::constant(symbolic.delta as u32);
                        let [left, right] = [quantity.operand_view(), (&numerical).into()];
                        let overflow = StoredConditionTerm::machine_overflows_views(
                            MachineIntegerType::Int32,
                            OverflowOperation::Add,
                            [left, right],
                        );
                        let no_overflow = Proposition::signed_arithmetic_domain_views(
                            MachineIntegerType::Int32,
                            MachineBinaryOp::Add,
                            left,
                            right,
                        );
                        if !path_assumptions.proves_exact(&no_overflow)
                            && PureFactContext::decide_intrinsic_operand(overflow.producer_view())
                                != Some(false)
                            && path_assumptions.decide_boolean_operand(overflow.producer_view())
                                != Some(false)
                        {
                            obligations.push(
                                ProofObligation::verification_condition(no_overflow)
                                    .with_context("composed member quantity fits in int32"),
                            );
                        }
                    }
                    let delta = symbolic.combined_delta();
                    let Some((produce, quantity)) = delta else {
                        return Ok(SpecExpressionPath {
                            value: symbolic.entry_count.producer_root().map_or_else(
                                || symbolic.entry_count.into_value(),
                                ExecutionValue::Shared,
                            ),
                            facts,
                            obligations,
                        });
                    };
                    let operands = [symbolic.entry_count.operand_view(), (&quantity).into()];
                    let [entry, quantity] = operands;
                    let operator = match produce {
                        true => {
                            let overflow = StoredConditionTerm::machine_overflows_views(
                                MachineIntegerType::Int32,
                                OverflowOperation::Add,
                                operands,
                            );
                            let no_overflow = Proposition::signed_arithmetic_domain_views(
                                MachineIntegerType::Int32,
                                MachineBinaryOp::Add,
                                entry,
                                quantity,
                            );
                            let bounded = path_assumptions.assume_proposition(minimum);
                            if !bounded.proves_exact(&no_overflow)
                                && PureFactContext::decide_intrinsic_operand(
                                    overflow.producer_view(),
                                ) != Some(false)
                                && bounded.decide_boolean_operand(overflow.producer_view())
                                    != Some(false)
                                && !crate::kernel::api::checked_int32_reassociated_add_domain(
                                    &bounded,
                                    &no_overflow,
                                )
                            {
                                obligations.push(
                                    ProofObligation::verification_condition(no_overflow)
                                        .with_context("count(reference) fits in int32"),
                                );
                            }
                            MachineBinaryOp::Add
                        }
                        false => {
                            let condition =
                                StoredConditionTerm::signed_int32_at_least_views(entry, quantity);
                            let within = Proposition::condition_is(condition.clone(), true);
                            let bounded = path_assumptions.assume_proposition(minimum);
                            if !bounded.proves_exact(&within)
                                && bounded.decide_boolean_operand(condition.producer_view())
                                    != Some(true)
                            {
                                obligations.push(
                                    ProofObligation::verification_condition(within)
                                        .with_context("count(reference) contains consumed members"),
                                );
                            }
                            MachineBinaryOp::Subtract
                        }
                    };
                    let count = combine_resource_count(operator, operands);
                    let value = ExecutionValue::Shared(count);
                    return Ok(SpecExpressionPath {
                        value: if budget.machine_result_production_disabled {
                            value.into_native().into()
                        } else {
                            value
                        },
                        facts,
                        obligations,
                    });
                }
                if !matches!(anchor.offset.view(), OffsetView::Constant(0)) {
                    return Err(ExecutionLimit::AuthorityCountNeedsExactPointer);
                }
                if creation.governing_authority(&description).as_ref() != Some(&description) {
                    return Err(ExecutionLimit::AuthorityCountNeedsOwnership);
                }
                let count = creation
                    .observe_term(&anchor.base, name)
                    .map_err(|_| ExecutionLimit::AuthorityCountNeedsOwnership)?;
                if let Some((base, quantity)) = creation.observed_symbolic_batch(&anchor.base, name)
                {
                    facts.push(ExecutionPureFact::certified(
                        Proposition::signed_arithmetic_domain(
                            MachineIntegerType::Int32,
                            MachineBinaryOp::Add,
                            &OldMachineTerm::constant(base),
                            quantity.old_form(),
                        ),
                    ));
                }
                Ok(SpecExpressionPath {
                    value: crate::kernel::int32(count).into(),
                    facts,
                    obligations,
                })
            }
        })
        .collect::<ExecutionResult<Vec<_>>>()
}

fn evaluate_spec_expression_paths_with_algebraic_bindings_one_in(
    scope: SpecScope<'_>,
    expression: &SpecExpression,
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Vec<SpecExpressionPath>> {
    let state = scope.state;
    let loop_entry_state = scope.loop_entry_state;
    budget.consume_expression_step()?;
    let paths = match expression {
        SpecExpression::Requires { requirement, value } => evaluate_spec_requires_paths_in(
            SpecScope { state, ..scope },
            requirement,
            value,
            assumptions,
            budget,
        )?,
        SpecExpression::AggregateFieldValue {
            parameter,
            pointer,
            value_type,
        } => {
            let entry = loop_entry_state
                .filter(|entry| entry.locals.aggregate_layout(parameter).is_some())
                .unwrap_or(state);
            let Some(LocalBinding::AggregateObject { slot, .. }) = entry.locals.binding(parameter)
            else {
                // Requirement setup can bind the caller's aggregate image as
                // a plain pointer. It has no retired parameter value to expose.
                return evaluate_spec_expression_paths_with_algebraic_bindings_in(
                    SpecScope { state, ..scope },
                    &SpecExpression::MemoryLoad {
                        point: SpecPoint::Current,
                        pointer: pointer.clone(),
                        value_type: *value_type,
                        exact: false,
                    },
                    assumptions,
                    budget,
                );
            };
            let Some(pointer) = aggregate_projection_pointer(pointer, parameter, slot) else {
                return Ok(Vec::new());
            };
            // Current fields are read while storage exists. Once it ends,
            // the contract retains the value from entry, never its permission.
            // Contract validation separately refuses current reads of fields
            // modified by the body, as for ordinary by-value parameter claims.
            let selected = if state.memory().has_block(&slot.base) {
                state
            } else {
                entry
            };
            evaluate_spec_expression_paths_with_algebraic_bindings_in(
                SpecScope { state, ..scope },
                &SpecExpression::MemoryLoad {
                    point: SpecPoint::At(selected.program_point()),
                    pointer: Box::new(pointer),
                    value_type: *value_type,
                    exact: false,
                },
                assumptions,
                budget,
            )?
        }
        SpecExpression::IntegerToMachine { value, destination } => {
            let integer_paths = evaluate_spec_integer_expression_paths_in(
                SpecScope { state, ..scope },
                value,
                assumptions,
                budget,
            )?;
            let (lower, upper) = integer_machine_bounds(*destination);
            let mut paths = Vec::new();
            for path in integer_paths {
                let mut obligations = path.obligations;
                let operand = path.value.into_kernel();
                if let KernelTermNode::IntegerLiteral(literal) = operand.node() {
                    MachineIntegerConstant::from_integer(destination.format(), literal)
                        .ok_or(ExecutionLimit::Paths)?;
                } else {
                    let source = SharedIntegerTerm::from_root(
                        crate::kernel::machine_integer::comparison::written_integer_operand_root(
                            &operand,
                        )
                        .clone(),
                    );
                    for (operator, bound) in [
                        (IntegerComparisonOperator::GreaterEqual, &lower),
                        (IntegerComparisonOperator::LessEqual, &upper),
                    ] {
                        let claim = StoredConditionTerm::integer_comparison(
                            operator,
                            source.clone(),
                            bound.clone().into(),
                        );
                        retain_required_integer_obligation(
                            &mut obligations,
                            assumptions,
                            Proposition::condition_is(claim, true),
                        );
                    }
                }
                let value = KernelTerm::integer_to_machine(*destination, operand)
                    .expect("typed Integer conversion operand")
                    .into();
                paths.push(SpecExpressionPath {
                    value,
                    facts: path.facts,
                    obligations,
                });
            }
            paths
        }
        SpecExpression::ResourceField {
            projection,
            program_type,
        } => {
            let retained_state = if projection.at_entry {
                loop_entry_state.ok_or(ExecutionLimit::Paths)?
            } else {
                state
            };
            if projection.field_index == ResourceFieldProjection::WITNESS {
                let value = projection
                    .field_name
                    .as_deref()
                    .and_then(|name| {
                        retained_state.resource_witness(
                            projection.identity,
                            &projection.children,
                            name,
                        )
                    })
                    .filter(|value| value.program_type() == *program_type)
                    .ok_or(ExecutionLimit::ResourceFieldInstanceUnavailable)?;
                return Ok(vec![SpecExpressionPath {
                    value: value.clone().into(),
                    facts: Vec::new().into(),
                    obligations: Vec::new(),
                }]);
            }
            let Some(value) = retained_state
                .projected_resource_field(
                    projection.identity,
                    &projection.children,
                    projection.field_index,
                    projection.field_name.as_deref(),
                )
                .and_then(|(instance, index)| {
                    crate::kernel::eval::typed_reads::record_field(instance, index);
                    instance.fields().program_value(index)
                })
            else {
                return Err(ExecutionLimit::ResourceFieldInstanceUnavailable);
            };
            if value.program_type() != *program_type {
                return Err(ExecutionLimit::Paths);
            }
            vec![SpecExpressionPath {
                value: if budget.machine_result_production_disabled {
                    value.into_native().into()
                } else {
                    value
                        .retain_pointer_result()
                        .retain_algebraic_result()
                        .retain_float_result()
                        .retain_boolean_result()
                },
                facts: vec![].into(),
                obligations: vec![],
            }]
        }
        SpecExpression::Value(value) => vec![SpecExpressionPath {
            value: if budget.machine_result_production_disabled {
                value.old_form().clone().into()
            } else if let Some(root) = value.producer_root() {
                root.into()
            } else {
                value
                    .value()
                    .clone()
                    .retain_pointer_result()
                    .retain_algebraic_result()
                    .retain_float_result()
                    .retain_boolean_result()
            },
            facts: Vec::new().into(),
            obligations: Vec::new(),
        }],
        SpecExpression::AlgebraicMatch { scrutinee, arms } => {
            if !spec_scalar_match_arms_are_well_formed(&scrutinee.algebraic_type, arms) {
                return Err(ExecutionLimit::Paths);
            }
            let mut paths = Vec::new();
            let mut pure_int32 = None;
            for scrutinee_path in evaluate_spec_algebraic_at_state_with_bindings_in(
                SpecScope { state, ..scope },
                scrutinee,
                assumptions,
                budget,
            )? {
                let known_constructor = scrutinee_path.value.is_constructor();
                // A constructor scrutinee keeps the match as written wherever
                // its arms have a retained form; checking selects its arm.
                let retain_known = known_constructor
                    && *pure_int32
                        .get_or_insert_with(|| spec_scalar_match_is_pure_int32(scrutinee, arms));
                if retain_known || !known_constructor {
                    let mut lowered_arms = Vec::with_capacity(arms.len());
                    let mut parameter_arms = Vec::new();
                    let mut result_type = None;
                    let facts = scrutinee_path.facts.clone();
                    let mut obligations = scrutinee_path.obligations.clone();
                    let binder_level = budget.match_binder_level();
                    for arm in arms {
                        budget.restore_match_binder_level(binder_level);
                        let Some(schema) = scrutinee_path
                            .value
                            .algebraic_type()
                            .variants
                            .iter()
                            .find(|variant| variant.name == arm.variant)
                        else {
                            return Err(ExecutionLimit::Paths);
                        };
                        let mut variables = Vec::with_capacity(schema.fields.len());
                        let bindings = symbolic_algebraic_fields(
                            scrutinee_path.value.algebraic_type(),
                            schema,
                            || {
                                let variable = budget.allocate_match_binder_variable()?;
                                variables.push(variable);
                                Ok(variable)
                            },
                        )?;
                        let mut body_scope = bindings::Scope::new(scope, arm.bindings.iter());
                        for (binding, value) in arm.bindings.iter().zip(&bindings) {
                            body_scope.bind_native_field(binding, value);
                        }
                        let body_assumptions = assumptions_with_path_context(
                            assumptions,
                            &facts,
                            &scrutinee_path.obligations,
                        );
                        let mut body_paths =
                            evaluate_spec_expression_paths_with_algebraic_bindings_in(
                                body_scope.as_scope(),
                                &arm.body,
                                &body_assumptions,
                                budget,
                            )?;
                        let Some(body_path) = body_paths.pop() else {
                            return Err(ExecutionLimit::Paths);
                        };
                        if !body_paths.is_empty() {
                            return Err(ExecutionLimit::Paths);
                        }
                        if body_path.facts.has_path_conditions() {
                            return Err(ExecutionLimit::Paths);
                        }
                        for obligation in body_path.obligations {
                            obligations.push(guard_scalar_match_obligation(
                                obligation,
                                &scrutinee_path.value,
                                arm,
                                &bindings,
                                &variables,
                                budget,
                            )?);
                        }
                        let body_type = body_path.value.program_type();
                        if result_type.is_some_and(|expected| expected != body_type) {
                            return Err(ExecutionLimit::Paths);
                        }
                        result_type = Some(body_type);
                        // The only remaining body facts are derived read equations.
                        // They belong to this arm, not to the enclosing match.
                        if let ProgramType::Parameter(_) = body_type {
                            if !budget.machine_result_production_disabled {
                                lowered_arms.push(crate::kernel::KernelMatchArm::import(
                                    &mut KernelTermImport::default(),
                                    &arm.variant,
                                    &bindings,
                                    body_path.value.algebraic().ok_or(ExecutionLimit::Paths)?,
                                    &crate::kernel::BindingNames::bindings(&arm.bindings),
                                ));
                                continue;
                            }
                            let ProgramValue::Parameter(body) = body_path.value.into_native()
                            else {
                                return Err(ExecutionLimit::Paths);
                            };
                            // A value of a Rust type parameter is a term of
                            // its type, so the match is one too.
                            parameter_arms.push(AlgebraicResultMatchArm {
                                binding_names: crate::kernel::BindingNames::bindings(&arm.bindings),
                                variant: arm.variant.clone(),
                                bindings,
                                body: *body,
                            });
                            continue;
                        }
                        let value = match body_path.value {
                            SpecValue::Native(ProgramValue::PointerInteger(record)) => {
                                SpecValue::Native(*record.numeric)
                            }
                            value => value,
                        };
                        let body = if let Some((format, operand)) = value.machine() {
                            KernelTerm::retained_machine_operand(format, operand)
                        } else if let Some(float) = value.float() {
                            float.retained_operand()
                        } else if body_type == ProgramType::Bool {
                            value.common_operand()
                        } else {
                            return Err(ExecutionLimit::UnsupportedMatchArmResult {
                                pointer: body_type.pointee_type().is_some()
                                    || matches!(body_type, ProgramType::FunctionPointer(_)),
                            });
                        };
                        lowered_arms.push(crate::kernel::KernelMatchArm::import(
                            &mut KernelTermImport::default(),
                            &arm.variant,
                            &bindings,
                            body,
                            &crate::kernel::BindingNames::bindings(&arm.bindings),
                        ));
                    }
                    budget.restore_match_binder_level(binder_level);
                    let Some(result_type) = result_type else {
                        return Err(ExecutionLimit::Paths);
                    };
                    let value = if let ProgramType::Parameter(name) = result_type
                        && !budget.machine_result_production_disabled
                    {
                        SpecValue::Shared(
                            crate::kernel::KernelMatch::new(
                                KernelType::Algebraic(name.algebraic_type()),
                                scrutinee_path.value.into_kernel(),
                                lowered_arms,
                            )
                            .expect("algebraic program match producer")
                            .into_term(),
                        )
                    } else if let ProgramType::Parameter(name) = result_type {
                        SpecValue::from(ProgramValue::Parameter(Box::new(AlgebraicTerm {
                            algebraic_type: name.algebraic_type(),
                            node: AlgebraicTermNode::Match {
                                scrutinee: Box::new(scrutinee_path.value.into_native_compat()),
                                arms: parameter_arms,
                            },
                        })))
                    } else {
                        let scrutinee = scrutinee_path.value.into_kernel();
                        SpecValue::Shared(
                            crate::kernel::KernelMatch::new(
                                KernelType::Program(result_type),
                                scrutinee,
                                lowered_arms,
                            )
                            .expect("scalar match producer")
                            .into_term(),
                        )
                    };
                    paths.push(SpecExpressionPath {
                        value,
                        facts,
                        obligations,
                    });
                    continue;
                }
                for case in algebraic_case_paths_in(&scrutinee_path.value, budget)? {
                    let Some(arm) = arms.iter().find(|arm| arm.variant == case.variant) else {
                        return Err(ExecutionLimit::Paths);
                    };
                    // Arms were checked against the scrutinee schema above;
                    // case construction supplies fields of those exact types.
                    // Re-inferring their carrier erases nominal pointer types.
                    if arm.bindings.len() != case.fields.len() {
                        return Err(ExecutionLimit::Paths);
                    }
                    let mut body_scope = bindings::Scope::new(scope, arm.bindings.iter());
                    for (binding, field) in arm.bindings.iter().zip(&case.fields) {
                        body_scope.bind_field(binding, field);
                    }
                    let Some((case_facts, case_obligations)) =
                        merge_execution_pure_facts_and_obligations(
                            &scrutinee_path.facts,
                            &scrutinee_path.obligations,
                            &case.facts,
                            &case.obligations,
                            assumptions,
                        )
                    else {
                        continue;
                    };
                    let body_assumptions =
                        assumptions_with_path_context(assumptions, &case_facts, &case_obligations);
                    for body_path in evaluate_spec_expression_paths_with_algebraic_bindings_in(
                        body_scope.as_scope(),
                        &arm.body,
                        &body_assumptions,
                        budget,
                    )? {
                        if let Some((facts, obligations)) =
                            merge_execution_pure_facts_and_obligations_under(
                                &case_facts,
                                &case_obligations,
                                &body_path.facts,
                                &body_path.obligations,
                                assumptions,
                                &body_assumptions,
                            )
                        {
                            paths.push(SpecExpressionPath {
                                value: if budget.machine_result_production_disabled {
                                    body_path.value
                                } else {
                                    body_path.value.retain_pointer_result()
                                },
                                facts,
                                obligations,
                            });
                        }
                    }
                }
            }
            paths
        }
        SpecExpression::ProgramExpression(ProgramExpression::Variable(name))
            if scope.values.and_then(|values| values.get(name)).is_some() =>
        {
            vec![SpecExpressionPath {
                value: scope.values.unwrap().get(name).unwrap().clone().into(),
                facts: ExecutionFacts::new(),
                obligations: Vec::new(),
            }]
        }
        // An object that holds one value of a library or enum type, a
        // borrowed Rust `Vec` or iterator, is read as that value, as the
        // program reads it.
        SpecExpression::ProgramExpression(ProgramExpression::Variable(name))
            if let Some(LocalBinding::AggregateObject { slot, layout, .. }) =
                state.locals.binding(name)
                && let Some(value_type @ ProgramType::Parameter(parameter)) =
                    layout.value_type() =>
        {
            evaluate_spec_expression_paths_with_algebraic_bindings_in(
                SpecScope { state, ..scope },
                &SpecExpression::MemoryLoad {
                    point: SpecPoint::Current,
                    pointer: Box::new(SpecExpression::value(ProgramValue::typed_pointer(
                        slot.clone(),
                        ProgramType::ParameterPointer(parameter),
                    ))),
                    value_type,
                    exact: false,
                },
                assumptions,
                budget,
            )?
        }
        SpecExpression::ProgramExpression(expression) => {
            evaluate_spec_program_expression_paths_in(scope, expression, assumptions, budget)?
        }
        SpecExpression::CountedResourceCount { name, arguments } => evaluate_resource_count_paths(
            SpecScope { state, ..scope },
            name,
            arguments,
            assumptions,
            budget,
        )?,
        SpecExpression::Add(left, right) => {
            let left_step_width = spec_expression_pointer_step_width(state, left);
            let right_step_width = spec_expression_pointer_step_width(state, right);
            evaluate_spec_scalar_binary_paths_in(
                expression,
                SpecScope { state, ..scope },
                left,
                right,
                assumptions,
                budget,
                |left, right, facts, obligations| {
                    apply_spec_arithmetic(
                        crate::kernel::MachineBinaryOp::Add,
                        left,
                        right,
                        facts,
                        obligations,
                        assumptions,
                        |left, right, facts, obligations, context| {
                            apply_program_add(
                                state,
                                left,
                                right,
                                left_step_width,
                                right_step_width,
                                facts,
                                obligations,
                                context,
                            )
                        },
                    )
                },
            )?
        }
        SpecExpression::Negate(right) => {
            let left = SpecExpression::value(int32(0));
            let right_step_width = spec_expression_pointer_step_width(state, right);
            evaluate_spec_scalar_binary_paths_in(
                expression,
                SpecScope { state, ..scope },
                &left,
                right,
                assumptions,
                budget,
                |left, right, facts, obligations| {
                    if matches!(right, ProgramValue::Float32(_) | ProgramValue::Float64(_)) {
                        return apply_program_float_negate(right, facts, obligations);
                    }
                    apply_spec_arithmetic(
                        crate::kernel::MachineBinaryOp::Subtract,
                        left,
                        right,
                        facts,
                        obligations,
                        assumptions,
                        |left, right, facts, obligations, context| {
                            apply_program_subtract(
                                state,
                                left,
                                right,
                                None,
                                right_step_width,
                                facts,
                                obligations,
                                context,
                            )
                        },
                    )
                },
            )?
        }
        SpecExpression::Subtract(left, right) => {
            let left_step_width = spec_expression_pointer_step_width(state, left);
            let right_step_width = spec_expression_pointer_step_width(state, right);
            evaluate_spec_scalar_binary_paths_in(
                expression,
                SpecScope { state, ..scope },
                left,
                right,
                assumptions,
                budget,
                |left, right, facts, obligations| {
                    apply_spec_arithmetic(
                        crate::kernel::MachineBinaryOp::Subtract,
                        left,
                        right,
                        facts,
                        obligations,
                        assumptions,
                        |left, right, facts, obligations, context| {
                            apply_program_subtract(
                                state,
                                left,
                                right,
                                left_step_width,
                                right_step_width,
                                facts,
                                obligations,
                                context,
                            )
                        },
                    )
                },
            )?
        }
        SpecExpression::Multiply(left, right) => evaluate_spec_scalar_binary_paths_in(
            expression,
            SpecScope { state, ..scope },
            left,
            right,
            assumptions,
            budget,
            |left, right, facts, obligations| {
                apply_spec_arithmetic(
                    crate::kernel::MachineBinaryOp::Multiply,
                    left,
                    right,
                    facts,
                    obligations,
                    assumptions,
                    apply_program_multiply,
                )
            },
        )?,
        SpecExpression::Divide(left, right) => {
            let division = SpecDivision::of(budget);
            evaluate_spec_scalar_binary_paths_in(
                expression,
                SpecScope { state, ..scope },
                left,
                right,
                assumptions,
                budget,
                |left, right, facts, obligations| {
                    apply_spec_arithmetic_with(
                        crate::kernel::MachineBinaryOp::Divide,
                        division,
                        left,
                        right,
                        facts,
                        obligations,
                        assumptions,
                        apply_program_divide,
                    )
                },
            )?
        }
        SpecExpression::Remainder(left, right) => {
            let division = SpecDivision::of(budget);
            evaluate_spec_scalar_binary_paths_in(
                expression,
                SpecScope { state, ..scope },
                left,
                right,
                assumptions,
                budget,
                |left, right, facts, obligations| {
                    apply_spec_arithmetic_with(
                        crate::kernel::MachineBinaryOp::Remainder,
                        division,
                        left,
                        right,
                        facts,
                        obligations,
                        assumptions,
                        apply_program_remainder,
                    )
                },
            )?
        }
        SpecExpression::RustShiftLeft(left, right)
        | SpecExpression::RustShiftRight(left, right) => evaluate_spec_scalar_binary_paths_in(
            expression,
            SpecScope { state, ..scope },
            left,
            right,
            assumptions,
            budget,
            |left, right, facts, obligations| {
                let op = if matches!(expression, SpecExpression::RustShiftLeft(..)) {
                    crate::kernel::MachineBinaryOp::ShiftLeft
                } else {
                    crate::kernel::MachineBinaryOp::ShiftRight
                };
                let mut path = crate::kernel::eval::apply_spec_rust_shift(
                    op,
                    &left,
                    &right,
                    &facts,
                    &obligations,
                )
                .unwrap_or_else(|| ExpressionPath {
                    outcome: ExpressionOutcome::RuntimeError(RuntimeError::TypeMismatch),
                    facts,
                    obligations: obligations.clone(),
                });
                if assumptions.should_assume_held_resource_domains() {
                    for obligation in path.obligations.iter_mut().skip(obligations.len()) {
                        if obligation.evaluation_domain {
                            obligation.assumable = true;
                        }
                    }
                }
                vec![path]
            },
        )?,
        SpecExpression::ShiftLeft(left, right) => evaluate_spec_scalar_binary_paths_in(
            expression,
            SpecScope { state, ..scope },
            left,
            right,
            assumptions,
            budget,
            |left, right, facts, obligations| {
                apply_spec_arithmetic(
                    crate::kernel::MachineBinaryOp::ShiftLeft,
                    left,
                    right,
                    facts,
                    obligations,
                    assumptions,
                    apply_program_shift_left,
                )
            },
        )?,
        SpecExpression::ShiftRight(left, right) => evaluate_spec_scalar_binary_paths_in(
            expression,
            SpecScope { state, ..scope },
            left,
            right,
            assumptions,
            budget,
            |left, right, facts, obligations| {
                apply_spec_arithmetic(
                    crate::kernel::MachineBinaryOp::ShiftRight,
                    left,
                    right,
                    facts,
                    obligations,
                    assumptions,
                    apply_program_shift_right,
                )
            },
        )?,
        SpecExpression::BitwiseAnd(left, right) => evaluate_spec_scalar_binary_paths_in(
            expression,
            SpecScope { state, ..scope },
            left,
            right,
            assumptions,
            budget,
            |left, right, facts, obligations| {
                apply_program_bitwise_binary(
                    left,
                    right,
                    facts,
                    obligations,
                    assumptions,
                    BitwiseOperation::And,
                )
            },
        )?,
        SpecExpression::BitwiseOr(left, right) => evaluate_spec_scalar_binary_paths_in(
            expression,
            SpecScope { state, ..scope },
            left,
            right,
            assumptions,
            budget,
            |left, right, facts, obligations| {
                apply_program_bitwise_binary(
                    left,
                    right,
                    facts,
                    obligations,
                    assumptions,
                    BitwiseOperation::Or,
                )
            },
        )?,
        SpecExpression::BitwiseXor(left, right) => evaluate_spec_scalar_binary_paths_in(
            expression,
            SpecScope { state, ..scope },
            left,
            right,
            assumptions,
            budget,
            |left, right, facts, obligations| {
                apply_program_bitwise_binary(
                    left,
                    right,
                    facts,
                    obligations,
                    assumptions,
                    BitwiseOperation::Xor,
                )
            },
        )?,
        SpecExpression::PointerCoercion(expression, target_type) => {
            evaluate_spec_scalar_unary_paths_in(
                SpecScope { state, ..scope },
                expression,
                assumptions,
                budget,
                |value, facts, obligations| {
                    let outcome = match value {
                        // A coercion keeps the value; a slice's count is
                        // never dropped by one.
                        ProgramValue::Pointer(pointer) if pointer.is_wide() => {
                            ExpressionOutcome::RuntimeError(RuntimeError::ThinPointerRequired {
                                operation: "a pointer coercion",
                            })
                        }
                        ProgramValue::Pointer(pointer)
                            if target_type.is_pointer()
                                && (!matches!(
                                    *target_type,
                                    ProgramType::VoidPointer | ProgramType::Pointer
                                ) || pointer.program_type().is_object_pointer()) =>
                        {
                            ExpressionOutcome::Value(ProgramValue::Pointer(
                                pointer.with_type(*target_type),
                            ))
                        }
                        _ => ExpressionOutcome::RuntimeError(RuntimeError::TypeMismatch),
                    };
                    vec![ExpressionPath {
                        outcome,
                        facts,
                        obligations,
                    }]
                },
            )?
        }
        SpecExpression::SliceLength(slice) | SpecExpression::SliceData(slice) => {
            let mut results = Vec::new();
            for path in evaluate_spec_expression_paths_with_algebraic_bindings_in(
                scope,
                slice,
                assumptions,
                budget,
            )? {
                let component = if matches!(expression, SpecExpression::SliceLength(_)) {
                    path.value.slice_length()
                } else {
                    slice_data_value(path.value)
                };
                let outcome = match component {
                    Some(value) if budget.machine_result_production_disabled => {
                        ExpressionOutcome::Value(value.into_native().into())
                    }
                    Some(value) => ExpressionOutcome::Value(value),
                    None => ExpressionOutcome::RuntimeError(RuntimeError::TypeMismatch),
                };
                results.extend(spec_execution_value_paths_in(
                    [ExpressionPath {
                        outcome,
                        facts: path.facts,
                        obligations: path.obligations,
                    }],
                    budget,
                ));
            }
            results
        }
        SpecExpression::SliceFromRawParts { data, count } => {
            evaluate_spec_slice_from_raw_parts_paths_in(
                SpecScope { state, ..scope },
                data,
                count,
                assumptions,
                budget,
            )?
        }
        SpecExpression::PointerWithAddress { pointer, address } => {
            evaluate_spec_pointer_with_address_paths_in(
                SpecScope { state, ..scope },
                pointer,
                address,
                assumptions,
                budget,
            )?
        }
        SpecExpression::Cast(expression, target_type) => {
            let _written_word = PointerWordCastScope::enter(expression, *target_type);
            let saved = budget.pointer_cast_operand;
            budget.pointer_cast_operand = target_type.is_pointer() || saved;
            let result = evaluate_spec_scalar_unary_paths_retaining_type_in(
                SpecScope { state, ..scope },
                expression,
                assumptions,
                budget,
                Some(*target_type),
                None,
                |value, facts, obligations| {
                    apply_spec_cast(value, *target_type, facts, obligations, assumptions)
                },
            );
            budget.pointer_cast_operand = saved;
            result?
        }
        SpecExpression::BitwiseNot(expression) => {
            evaluate_spec_scalar_unary_paths_retaining_type_in(
                SpecScope { state, ..scope },
                expression,
                assumptions,
                budget,
                None,
                Some(None),
                apply_program_bitwise_not,
            )?
        }
        SpecExpression::NarrowArithmetic(operation, format) => 'narrow: {
            let format = *format;
            let (op, left, right) = match operation.as_ref() {
                SpecExpression::Add(left, right) => (MachineBinaryOp::Add, left, right),
                SpecExpression::Subtract(left, right) => (MachineBinaryOp::Subtract, left, right),
                SpecExpression::Multiply(left, right) => (MachineBinaryOp::Multiply, left, right),
                SpecExpression::BitwiseAnd(left, right) => {
                    (MachineBinaryOp::BitwiseAnd, left, right)
                }
                SpecExpression::BitwiseOr(left, right) => (MachineBinaryOp::BitwiseOr, left, right),
                SpecExpression::BitwiseXor(left, right) => {
                    (MachineBinaryOp::BitwiseXor, left, right)
                }
                SpecExpression::BitwiseNot(operand) => {
                    break 'narrow evaluate_spec_scalar_unary_paths_retaining_type_in(
                        scope,
                        operand,
                        assumptions,
                        budget,
                        None,
                        Some(Some(format)),
                        |value, facts, obligations| match crate::kernel::eval::native_narrow_not(
                            format, &value,
                        ) {
                            Some(value) => vec![ExpressionPath {
                                outcome: ExpressionOutcome::Value(value),
                                facts,
                                obligations,
                            }],
                            None => apply_program_bitwise_not(value, facts, obligations),
                        },
                    )?;
                }
                operation => {
                    break 'narrow evaluate_spec_expression_paths_with_algebraic_bindings_in(
                        scope,
                        operation,
                        assumptions,
                        budget,
                    )?;
                }
            };
            let left_step_width = spec_expression_pointer_step_width(state, left);
            let right_step_width = spec_expression_pointer_step_width(state, right);
            evaluate_spec_scalar_binary_paths_in(
                expression,
                scope,
                left,
                right,
                assumptions,
                budget,
                |left, right, facts, obligations| {
                    if let Some(value) =
                        crate::kernel::eval::native_narrow_binary(format, op, &left, &right)
                    {
                        return vec![ExpressionPath {
                            outcome: ExpressionOutcome::Value(value),
                            facts,
                            obligations,
                        }];
                    }
                    // Operands of another type, which the parser and type
                    // checker refuse at a written narrow position, keep the
                    // operator's promoted reading, as the bare operator has it.
                    let bitwise = |operation| {
                        apply_program_bitwise_binary(
                            left.clone(),
                            right.clone(),
                            facts.clone(),
                            obligations.clone(),
                            assumptions,
                            operation,
                        )
                    };
                    match op {
                        MachineBinaryOp::BitwiseAnd => bitwise(BitwiseOperation::And),
                        MachineBinaryOp::BitwiseOr => bitwise(BitwiseOperation::Or),
                        MachineBinaryOp::BitwiseXor => bitwise(BitwiseOperation::Xor),
                        MachineBinaryOp::Multiply => apply_spec_arithmetic(
                            op,
                            left,
                            right,
                            facts,
                            obligations,
                            assumptions,
                            apply_program_multiply,
                        ),
                        _ => apply_spec_arithmetic(
                            op,
                            left,
                            right,
                            facts,
                            obligations,
                            assumptions,
                            |left, right, facts, obligations, context| {
                                if op == MachineBinaryOp::Add {
                                    apply_program_add(
                                        state,
                                        left,
                                        right,
                                        left_step_width,
                                        right_step_width,
                                        facts,
                                        obligations,
                                        context,
                                    )
                                } else {
                                    apply_program_subtract(
                                        state,
                                        left,
                                        right,
                                        left_step_width,
                                        right_step_width,
                                        facts,
                                        obligations,
                                        context,
                                    )
                                }
                            },
                        ),
                    }
                },
            )?
        }
        SpecExpression::If {
            condition,
            then_branch,
            else_branch,
        } => evaluate_spec_if_paths_in(
            SpecScope { state, ..scope },
            condition,
            then_branch,
            else_branch,
            assumptions,
            budget,
        )?,
        SpecExpression::RangeFold {
            start,
            end,
            initial,
            accumulator,
            item,
            body,
        } => evaluate_spec_range_fold_paths_in(
            SpecScope { state, ..scope },
            start,
            end,
            initial,
            accumulator,
            item,
            body,
            assumptions,
            budget,
        )?,
        SpecExpression::ObjectAddress(address) => {
            object_address::evaluate(scope, address, assumptions, budget)?
        }
        SpecExpression::Let { .. } => bindings::evaluate(scope, expression, assumptions, budget)?,
        SpecExpression::PureFunctionApplication {
            name,
            arguments,
            result_type,
            pointer_result,
            result_object_class,
        } => evaluate_spec_pure_function_application_paths_in(
            SpecScope { state, ..scope },
            name,
            arguments,
            *result_type,
            pointer_result.as_deref(),
            result_object_class.as_ref(),
            assumptions,
            budget,
        )?,
        SpecExpression::LoopEntryState(expression) => {
            if let Some(loop_entry_state) = loop_entry_state {
                evaluate_spec_expression_paths_with_algebraic_bindings_in(
                    SpecScope {
                        state: loop_entry_state,
                        loop_entry_state: Some(loop_entry_state),
                        values: None,
                        ..scope
                    },
                    expression,
                    assumptions,
                    budget,
                )?
            } else {
                Vec::new()
            }
        }
        SpecExpression::Subobject { pointer, width } => {
            evaluate_spec_expression_paths_with_algebraic_bindings_in(
                SpecScope { state, ..scope },
                pointer,
                assumptions,
                budget,
            )?
            .into_iter()
            .filter_map(|mut path| {
                let ty = path.value.program_type();
                if !ty.is_pointer() && !ty.is_slice_pointer() {
                    return None;
                }
                if !budget.machine_result_production_disabled
                    && let Some(root) = path.value.shared()
                    && let Some(pointer) = root.pointer_payload()
                {
                    path.value = root
                        .with_pointer_payload(pointer.with_subobject_width(*width))
                        .into();
                    return Some(path);
                }
                let ProgramValue::Pointer(value) = path.value.into_native() else {
                    return None;
                };
                path.value = ProgramValue::Pointer(value.clone().with_bounds(Some(
                    SubobjectBounds::new(value.address().clone(), (*width).into()),
                )))
                .into();
                Some(path)
            })
            .collect()
        }
        SpecExpression::PointerOffset {
            pointer,
            elements,
            byte_width,
        } => evaluate_spec_pointer_offset_paths_in(
            SpecScope { state, ..scope },
            pointer,
            elements,
            *byte_width,
            assumptions,
            budget,
        )?,
        SpecExpression::MemoryLoad {
            point: memory,
            pointer,
            value_type,
            exact,
        } => {
            let mut paths = Vec::new();
            let entry_projection =
                if matches!(memory, SpecPoint::FunctionEntry | SpecPoint::LoopEntry) {
                    fn root(expression: &SpecExpression) -> Option<&BindingName> {
                        match expression {
                            SpecExpression::ProgramExpression(ProgramExpression::Variable(
                                name,
                            )) => Some(name),
                            SpecExpression::PointerOffset { pointer, .. } => root(pointer),
                            _ => None,
                        }
                    }
                    root(pointer).and_then(|name| {
                        let entry = loop_entry_state?;
                        let LocalBinding::AggregateObject { slot, .. } =
                            entry.locals.binding(name)?
                        else {
                            return None;
                        };
                        aggregate_projection_pointer(pointer, name, slot)
                    })
                } else {
                    None
                };
            for pointer_path in evaluate_spec_expression_paths_with_algebraic_bindings_in(
                SpecScope { state, ..scope },
                entry_projection.as_ref().unwrap_or(pointer),
                assumptions,
                budget,
            )? {
                let ty = pointer_path.value.program_type();
                if ty.is_slice_pointer() {
                    budget
                        .dropped_runtime_error
                        .get_or_insert(RuntimeError::ThinPointerRequired {
                            operation: "a dereference",
                        });
                    continue;
                }
                if !ty.is_pointer() {
                    continue;
                }
                let pointer = match pointer_path.value {
                    SpecValue::Shared(ref root) if let Some(pointer) = root.pointer_payload() => {
                        pointer
                            .node()
                            .address
                            .export()
                            .expect("specification read address")
                    }
                    value => {
                        let ProgramValue::Pointer(pointer) = value.into_native() else {
                            continue;
                        };
                        pointer.into_pointer()
                    }
                };
                let seen_memory;
                let (memory_view, selected_state) = match memory {
                    SpecPoint::Current => (state.memory(), Some(state)),
                    SpecPoint::FunctionEntry | SpecPoint::LoopEntry => {
                        let Some(entry) = loop_entry_state else {
                            continue;
                        };
                        (entry.memory(), Some(entry))
                    }
                    SpecPoint::At(point) => {
                        seen_memory = point.seen_memory();
                        (seen_memory.memory(), None)
                    }
                };
                let memory_point = match memory {
                    SpecPoint::At(point) => point.path_link().clone(),
                    _ => selected_state.expect("selected read state").memory_point(),
                };
                let mut obligations = pointer_path.obligations;
                // A written definedness claim must retain the typed premise,
                // even when this state's cached cell already proves it.
                // Otherwise `have defined(read)` records only true and cannot
                // supply that premise to a later explicit preservation step.
                if budget.checked_reads
                    && (budget.program_definedness
                        || !PureFactContext::new().proves_memory_read_defined(
                            memory_view,
                            &memory_point,
                            &pointer,
                            *value_type,
                        ))
                {
                    obligations.push(ProofObligation::new(Proposition::MemoryReadDefined {
                        at: match memory {
                            SpecPoint::At(point) => point.id(),
                            _ => selected_state.and_then(ExecutionState::observation_point_id),
                        },
                        memory: memory_view.clone(),
                        point: memory_point.clone(),
                        pointer: pointer.clone(),
                        value_type: *value_type,
                    }));
                }
                let read_point = match memory {
                    SpecPoint::At(point) => point.clone(),
                    _ => selected_state.expect("selected read state").program_point(),
                };
                let integer_read_through_loaded_pointer =
                    MachineIntegerType::from_program_type(*value_type).is_some()
                        && matches!(pointer.base, AddressBase::Load(_));
                let version = if !*exact
                    && (ProgramPoint::supports_indexed_version(&pointer)
                        || integer_read_through_loaded_pointer
                        || ProgramPoint::supports_static_entry_version(&pointer, *value_type))
                {
                    read_point.ordinary_typed_version(&pointer, *value_type)
                } else {
                    None
                };
                let observation = crate::kernel::eval::typed_reads::is_active()
                    .then(|| (read_point.clone(), pointer.clone()));
                if *exact || version.is_some() {
                    let path = match version {
                        Some(version) => crate::kernel::eval::evaluate_retained_indexed_read(
                            version,
                            &read_point,
                            pointer,
                            *value_type,
                            pointer_path.facts,
                            obligations,
                        ),
                        None => crate::kernel::eval::evaluate_exact_logical_memory_load(
                            read_point,
                            pointer,
                            *value_type,
                            pointer_path.facts,
                            obligations,
                        ),
                    };
                    let mut path = if budget.machine_result_production_disabled {
                        path.into_native().map_value(SpecValue::Native)
                    } else {
                        path
                    };
                    if let Some((point, address)) = observation
                        && let ExpressionOutcome::Value(value) = &path.outcome
                    {
                        crate::kernel::eval::typed_reads::record_execution_at(
                            &point, &address, value,
                        );
                    }
                    if value_type.is_pointer() {
                        path = path.map_value(SpecValue::retain_pointer_result);
                    }
                    paths.extend(spec_execution_value_paths_in([path], budget));
                    continue;
                }
                let read_paths = if !*exact
                    && *value_type == ProgramType::UInt32
                    && matches!(pointer.offset.view(), OffsetView::Constant(0))
                    && let Some((value, byte_facts)) = crate::kernel::eval::indexed_uint32_byte_read(
                        &read_point,
                        &pointer,
                        budget.budget.program_byte_order(),
                    ) {
                    let mut facts = pointer_path.facts;
                    facts.extend(byte_facts);
                    vec![ExpressionPath {
                        outcome: ExpressionOutcome::Value(value),
                        facts,
                        obligations,
                    }]
                } else {
                    crate::kernel::eval::evaluate_logical_memory_load_paths_at(
                        &read_point,
                        pointer,
                        *value_type,
                        pointer_path.facts,
                        obligations,
                        assumptions,
                    )
                };
                if let Some((point, address)) = observation
                    && let [read] = read_paths.as_slice()
                    && let ExpressionOutcome::Value(value) = &read.outcome
                {
                    crate::kernel::eval::typed_reads::record_at(&point, &address, value);
                }
                paths.extend(spec_value_paths_in(read_paths, budget));
            }
            paths
        }
    };
    budget.check_path_width(paths.len())?;
    Ok(paths)
}

fn evaluate_spec_pure_function_application_paths_in(
    scope: SpecScope<'_>,
    name: &str,
    arguments: &[SpecPureFunctionArgument],
    result_type: ProgramType,
    pointer_result: Option<&PurePointerResult>,
    result_object_class: Option<&crate::kernel::effective_type::CAccessClass>,
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Vec<SpecExpressionPath>> {
    let mut paths = vec![(Vec::new(), ExecutionFacts::new(), Vec::new())];
    for argument in arguments {
        let mut next = Vec::new();
        for (values, facts, obligations) in paths {
            let path_assumptions = assumptions_with_path_context(assumptions, &facts, &obligations);
            let argument_paths = evaluate_spec_pure_function_argument_paths_in(
                scope,
                argument,
                &path_assumptions,
                budget,
            )?;
            let mut argument_paths = argument_paths.into_iter().peekable();
            let mut prefix = Some(values);
            while let Some(argument_path) = argument_paths.next() {
                if let Some((merged_facts, merged_obligations)) =
                    merge_execution_pure_facts_and_obligations_under(
                        &facts,
                        &obligations,
                        &argument_path.facts,
                        &argument_path.obligations,
                        assumptions,
                        &path_assumptions,
                    )
                {
                    let mut merged_values = if argument_paths.peek().is_none() {
                        prefix.take().expect("last call path owns its prefix")
                    } else {
                        prefix.as_ref().unwrap().clone()
                    };
                    merged_values.push(argument_path.value);
                    next.push((merged_values, merged_facts, merged_obligations));
                }
            }
        }
        paths = next;
    }
    let mut results = Vec::new();
    for (arguments, facts, obligations) in paths {
        if !budget.machine_result_production_disabled
            && MachineIntegerType::from_program_type(result_type).is_some()
        {
            let value = KernelTerm::declared_call(
                KernelType::Program(result_type),
                name.to_owned(),
                SpecCallArgument::call_operands(arguments),
                KernelType::Program(result_type),
            );
            results.push(SpecExpressionPath {
                value: value.into(),
                facts,
                obligations,
            });
            continue;
        }
        if !budget.machine_result_production_disabled
            && let Some(format) = KernelFloatType::from_program_type(result_type)
        {
            results.push(SpecExpressionPath {
                value: KernelTerm::float_call(
                    format,
                    name.to_owned(),
                    arguments
                        .into_iter()
                        .map(SpecCallArgument::into_typed_call_operand)
                        .collect(),
                )
                .into(),
                facts,
                obligations,
            });
            continue;
        }
        if result_type == ProgramType::Bool {
            let value = if budget.machine_result_production_disabled {
                // Keep the native byte result while retaining the Boolean call and its written arguments.
                let application = SharedPureApplication::intern_declared(
                    name.to_owned(),
                    call_arguments(arguments),
                    crate::kernel::DeclaredResultType::declared(KernelType::Program(result_type)),
                );
                ProgramValue::from_written_bool(OldMachineTerm::bool_cast_stored(
                    MachineIntegerType::UInt8,
                    StoredConditionTerm::from_written_call(&application),
                ))
                .into()
            } else {
                KernelTerm::checked_call(
                    KernelType::Bool,
                    name.to_owned(),
                    SpecCallArgument::call_operands(arguments),
                )
                .into()
            };
            results.push(SpecExpressionPath {
                value,
                facts,
                obligations,
            });
            continue;
        }
        if result_type.is_pointer() {
            let (all_null, object_class) =
                pure_pointer_result_class_from(pointer_result, |index| {
                    arguments
                        .get(index)
                        .and_then(SpecCallArgument::pointer_result_descriptor)
                });
            let retained = arguments
                .iter()
                .map(|argument| match argument {
                    SpecCallArgument::Shared(root) => Some(root.clone()),
                    SpecCallArgument::Native(_) => None,
                })
                .collect();
            let application = (!all_null).then(|| {
                SharedPureApplication::intern_declared(
                    name.to_owned(),
                    call_arguments(arguments),
                    crate::kernel::DeclaredResultType::declared(KernelType::Program(result_type)),
                )
            });
            let value = Pointer::new(
                if all_null {
                    Address::null()
                } else {
                    Address::new(
                        AddressBase::PureFunctionApplication(application.as_ref().unwrap().clone()),
                        AddressOffset::constant(0),
                    )
                },
                result_type,
            )
            .with_declared_object_class(result_object_class.cloned())
            .with_object_type_evidence(object_class);
            let value = if budget.machine_result_production_disabled {
                SpecValue::Native(ProgramValue::Pointer(value))
            } else if let Some(application) = application {
                KernelTermImport::default()
                    .pointer_call(&application, retained, value.shared().clone())
                    .into()
            } else {
                SpecValue::retain_formed_pointer(ProgramValue::Pointer(value))
            };
            results.push(SpecExpressionPath {
                value,
                facts,
                obligations,
            });
            continue;
        }
        if let ProgramType::SlicePointer(element) = result_type {
            // A slice-valued application is a wide pointer whose two
            // components are named by the one application
            // (`design/rust-slice-values.md`, step 2b-iii-b-ii): its thin part
            // is based on the application, as a pointer-valued one is, and
            // its count is the application's count, `f(x).len()`.
            let (_, object_class) = pure_pointer_result_class_from(pointer_result, |index| {
                arguments
                    .get(index)
                    .and_then(SpecCallArgument::pointer_result_descriptor)
            });
            let retained = arguments
                .iter()
                .map(|argument| match argument {
                    SpecCallArgument::Shared(root) => Some(root.clone()),
                    SpecCallArgument::Native(_) => None,
                })
                .collect();
            let application = SharedPureApplication::intern_declared(
                name.to_owned(),
                call_arguments(arguments),
                crate::kernel::DeclaredResultType::declared(KernelType::Program(result_type)),
            );
            let value = pure_slice_application_value(&application, element, result_type)
                .with_declared_object_class(result_object_class.cloned())
                .with_object_type_evidence(object_class);
            let value = if budget.machine_result_production_disabled {
                SpecValue::Native(ProgramValue::Pointer(value))
            } else {
                KernelTermImport::default()
                    .pointer_call(&application, retained, value.shared().clone())
                    .into()
            };
            results.push(SpecExpressionPath {
                value,
                facts,
                obligations,
            });
            continue;
        }
        if !budget.machine_result_production_disabled
            && let ProgramType::Parameter(parameter) = result_type
        {
            results.push(SpecExpressionPath {
                value: KernelTerm::algebraic_call(
                    parameter.algebraic_type(),
                    name.to_owned(),
                    arguments
                        .into_iter()
                        .map(SpecCallArgument::into_typed_call_operand)
                        .collect(),
                )
                .into(),
                facts,
                obligations,
            });
            continue;
        }
        let value = if let ProgramType::Parameter(parameter) = result_type {
            // A value of an abstract type is an algebraic term: the
            // application is one of that type.
            ProgramValue::Parameter(Box::new(AlgebraicTerm {
                algebraic_type: parameter.algebraic_type(),
                node: AlgebraicTermNode::PureFunctionApplication {
                    name: name.to_string(),
                    arguments: call_arguments(arguments),
                },
            }))
        } else {
            program_value_from_bitvector_term(
                result_type,
                OldMachineTerm::ClickFunctionApplication {
                    name: name.to_string(),
                    arguments: call_arguments(arguments),
                    declared: crate::kernel::DeclaredResultType::declared(KernelType::Program(
                        result_type,
                    )),
                },
            )
            .ok_or(ExecutionLimit::UnsupportedPureFunctionResult(result_type))?
        };
        results.push(SpecExpressionPath {
            value: value.into(),
            facts,
            obligations,
        });
    }
    Ok(results)
}

/// The slice a slice-valued pure application returns
/// (`design/rust-slice-values.md`, step 2b-iii-b-ii): the wide pointer whose
/// thin part is based on the application at the element's thin pointer type
/// and whose count is the application's count. Both components are named by
/// the application alone, so building it reads no fact or state.
pub(crate) fn pure_slice_application_value(
    application: &SharedPureApplication,
    element: SliceElement,
    result_type: ProgramType,
) -> Pointer {
    Pointer::new(
        Address::new(
            AddressBase::PureFunctionApplication(application.clone()),
            AddressOffset::constant(0),
        ),
        element.thin_pointer_type(),
    )
    .with_application_count(application)
    .with_type(result_type)
}

/// Instantiate the body's pointer origins with this call's actual values.
/// A missing or conflicting origin keeps the result opaque and unclassified.
pub(super) fn pure_pointer_result_class(
    result: Option<&PurePointerResult>,
    arguments: &[PureFunctionArgument],
) -> (bool, Option<ObjectTypeEvidence>) {
    pure_pointer_result_class_from(result, |index| arguments.get(index))
}

fn pure_pointer_result_class_from<'a>(
    result: Option<&PurePointerResult>,
    argument: impl Fn(usize) -> Option<&'a PureFunctionArgument>,
) -> (bool, Option<ObjectTypeEvidence>) {
    let Some(result) = result else {
        return (false, None);
    };
    if result.classes.len() > 1 {
        return (false, None);
    }
    let mut class = result
        .classes
        .first()
        .cloned()
        .map(ObjectTypeEvidence::from);
    let mut all_null = class.is_none();
    for index in &result.arguments {
        let Some(
            PureFunctionArgument::Value(ProgramValue::Pointer(pointer))
            | PureFunctionArgument::ArrayRef {
                pointer: ProgramValue::Pointer(pointer),
                ..
            },
        ) = argument(*index)
        else {
            return (false, None);
        };
        if pointer.is_null() {
            continue;
        }
        all_null = false;
        let Some(argument_class) = pointer.object_origin_evidence().cloned() else {
            return (false, None);
        };
        if class
            .as_ref()
            .is_some_and(|class| class.class != argument_class.class)
        {
            return (false, None);
        }
        class = Some(match class {
            Some(class) => class.merge(&argument_class),
            None => argument_class,
        });
    }
    (all_null, class)
}

/// Retain original-class evidence, recover it at an exact declared block
/// base, or prove null. Incompatible evidence is replaced only for null;
/// a destination cast supplies no class.
pub(crate) fn refine_object_pointer_argument(
    value: &mut ProgramValue,
    object_class: &crate::kernel::effective_type::CAccessClass,
    memory: &SymbolicMemory,
    assumptions: &PureFactContext,
) -> bool {
    refine_object_pointer_argument_with_null(
        value,
        object_class,
        memory,
        assumptions,
        |facts, pointer| {
            facts.decide_boolean_operand(
                StoredConditionTerm::address_equal(pointer, &Address::null()).producer_view(),
            ) == Some(true)
        },
    )
}

/// The explicit theorem operation may use recorded null equality, not search
/// ownership anchors to decide an argument's nominal object class.
pub(crate) fn refine_object_pointer_argument_using_facts(
    value: &mut ProgramValue,
    object_class: &crate::kernel::effective_type::CAccessClass,
    memory: &SymbolicMemory,
    assumptions: &PureFactContext,
) -> bool {
    refine_object_pointer_argument_with_null(
        value,
        object_class,
        memory,
        assumptions,
        |facts, pointer| {
            facts.exact_written_condition_value(&StoredConditionTerm::address_equal(
                pointer,
                &Address::null(),
            )) == Some(true)
        },
    )
}

fn refine_object_pointer_argument_with_null(
    value: &mut ProgramValue,
    object_class: &crate::kernel::effective_type::CAccessClass,
    memory: &SymbolicMemory,
    assumptions: &PureFactContext,
    proves_null: impl FnOnce(&PureFactContext, &Address) -> bool,
) -> bool {
    let ProgramValue::Pointer(pointer) = value else {
        return false;
    };
    if pointer.is_null()
        || pointer
            .object_type_evidence()
            .is_some_and(|evidence| evidence.has_class(object_class))
    {
        return true;
    }
    let names_declared_object = |value: &Pointer| {
        [value.address(), value.provenance()]
            .into_iter()
            .any(|object| {
                matches!(object.offset.view(), OffsetView::Constant(0))
                    && memory.declared_class(object).as_ref() == Some(object_class)
            })
    };
    if pointer.object_type_evidence().is_none()
        && (assumptions
            .equality_graph
            .has_object_type(pointer.address(), object_class)
            || names_declared_object(pointer)
            || {
                // Complete-value equality can identify the declared object
                // even when strict replay carries a symbolic result. Use
                // the retained witness only for this class check.
                let witness = assumptions
                    .equality_graph
                    .admitted
                    .pointer_value_classes
                    .representative(pointer);
                witness != *pointer && names_declared_object(&witness)
            }
            // A proved `is_a<T>(p)` names its pointer without evidence of its
            // own, so it is found as that exact fact, in its pointer's class.
            || assumptions.equality_graph.knows_pointer_predicate(
                &crate::kernel::object_types::checked_call_type_fact(
                    &ProgramValue::Pointer(pointer.clone()),
                    object_class,
                ),
            )
            // A pointer the facts prove null meets the requirement too. It
            // keeps its written address rather than being respelled as null.
            || proves_null(assumptions, pointer.address()))
    {
        *pointer = pointer
            .clone()
            .with_object_class(Some(object_class.clone()));
        return true;
    }
    false
}

fn evaluate_spec_algebraic_argument_paths_in(
    scope: SpecScope<'_>,
    expression: &SpecAlgebraicExpression,
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Vec<SpecPureFunctionArgumentPath>> {
    Ok(
        evaluate_spec_algebraic_at_state_with_bindings_in(scope, expression, assumptions, budget)?
            .into_iter()
            .map(|path| SpecPureFunctionArgumentPath {
                value: match path.value {
                    AlgebraicResult::Imported(root) => {
                        SpecCallArgument::Native(PureFunctionArgument::algebraic(
                            AlgebraicResult::Imported(root).into_native_compat(),
                        ))
                    }
                    AlgebraicResult::Shared(root) => SpecCallArgument::Shared(root),
                },
                facts: path.facts,
                obligations: path.obligations,
            })
            .collect(),
    )
}

fn evaluate_spec_pure_function_argument_paths_in(
    scope: SpecScope<'_>,
    argument: &SpecPureFunctionArgument,
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Vec<SpecPureFunctionArgumentPath>> {
    let state = scope.state;
    let loop_entry_state = scope.loop_entry_state;
    match argument {
        SpecPureFunctionArgument::ObjectPointer {
            argument,
            object_class,
        } => {
            let paths = evaluate_spec_pure_function_argument_paths_in(
                scope,
                argument,
                assumptions,
                budget,
            )?;
            Ok(paths
                .into_iter()
                .filter_map(|mut path| {
                    let retained = match &path.value {
                        SpecCallArgument::Shared(root) => Some(root.clone()),
                        _ => None,
                    };
                    if let Some(root) = &retained {
                        path.value = SpecCallArgument::Native(root.old_pointer_argument()?.clone());
                    }
                    let value = match &mut path.value {
                        SpecCallArgument::Native(
                            PureFunctionArgument::Value(value)
                            | PureFunctionArgument::ArrayRef { pointer: value, .. },
                        ) => value,
                        _ => return None,
                    };
                    let context =
                        assumptions_with_path_context(assumptions, &path.facts, &path.obligations);
                    if !refine_object_pointer_argument(
                        value,
                        object_class,
                        scope.state.memory(),
                        &context,
                    ) {
                        // Existing incompatible evidence is never retyped,
                        // and a C cast never selects this domain.
                        if !matches!(value, ProgramValue::Pointer(pointer)
                            if pointer.object_type_evidence().is_none())
                        {
                            return None;
                        }
                        *value = value
                            .clone()
                            .with_pointer_object_class(Some(object_class.clone()));
                        // A held resource's selected body or an assumed
                        // interface proposition introduces the domain as a
                        // fact below. Anywhere else the argument owes it:
                        // the facts discharge `is_a<T>(p)` or leave it to
                        // checking, but never decide whether the call exists.
                        if !budget.recover_resource_call_types {
                            add_proof_obligation(
                                &mut path.obligations,
                                &context,
                                crate::kernel::object_types::checked_call_type_fact(
                                    value,
                                    object_class,
                                ),
                            )?;
                        }
                    }
                    if budget.recover_resource_call_types {
                        path.facts.push(ExecutionPureFact::certified(
                            crate::kernel::object_types::checked_call_type_fact(
                                value,
                                object_class,
                            ),
                        ));
                    }
                    if let Some(root) = retained {
                        let ProgramValue::Pointer(pointer) = value else {
                            return None;
                        };
                        path.value =
                            SpecCallArgument::Shared(root.refined_pointer_argument(pointer));
                    }
                    Some(path)
                })
                .collect())
        }
        SpecPureFunctionArgument::Integer(expression) => Ok(
            evaluate_spec_integer_expression_paths_in(scope, expression, assumptions, budget)?
                .into_iter()
                .map(|path| SpecPureFunctionArgumentPath {
                    value: SpecCallArgument::Native(PureFunctionArgument::Integer(
                        path.value.old_form(),
                    )),
                    facts: path.facts,
                    obligations: path.obligations,
                })
                .collect(),
        ),
        SpecPureFunctionArgument::Value(expression) => {
            let paths = evaluate_spec_expression_paths_with_algebraic_bindings_in(
                scope,
                expression,
                assumptions,
                budget,
            )?;
            Ok(paths
                .into_iter()
                .map(|path| SpecPureFunctionArgumentPath {
                    value: SpecCallArgument::from_value(path.value),
                    facts: path.facts,
                    obligations: path.obligations,
                })
                .collect())
        }
        SpecPureFunctionArgument::Algebraic(expression) => {
            evaluate_spec_algebraic_argument_paths_in(scope, expression, assumptions, budget)
        }
        SpecPureFunctionArgument::ArrayRef {
            point: source,
            pointer,
            element_type,
        } => {
            // A function that reads no memory reads its arrays at no state.
            let source = match source {
                None => None,
                Some(SpecPoint::Current) => Some(state.program_point()),
                Some(SpecPoint::FunctionEntry | SpecPoint::LoopEntry) => {
                    let Some(entry) = loop_entry_state else {
                        return Ok(Vec::new());
                    };
                    Some(entry.program_point())
                }
                Some(SpecPoint::At(point)) => Some(point.clone()),
            };
            Ok(evaluate_spec_expression_paths_with_algebraic_bindings_in(
                scope,
                pointer,
                assumptions,
                budget,
            )?
            .into_iter()
            .map(|path| {
                let version = source
                    .as_ref()
                    .map(|source| array_ref_argument_point(source, &path.value));
                let value = if budget.machine_result_production_disabled
                    || !path.value.program_type().is_pointer()
                {
                    SpecCallArgument::Native(PureFunctionArgument::ArrayRef {
                        point: version.clone(),
                        pointer: path.value.into_native(),
                        element_type: *element_type,
                    })
                } else {
                    SpecCallArgument::Shared(KernelTerm::shared_array_reference(
                        version,
                        path.value.common_operand(),
                        *element_type,
                    ))
                };
                SpecPureFunctionArgumentPath {
                    value,
                    facts: path.facts,
                    obligations: path.obligations,
                }
            })
            .collect())
        }
    }
}

/// Use an indexed external array version when the recorded suffix preserves
/// it, including across calls confined to automatic objects.
fn array_ref_argument_point(source: &ProgramPoint, value: &SpecValue) -> ProgramPoint {
    let pointer = value.shared_pointer().or_else(|| {
        let PureFunctionArgument::Value(ProgramValue::Pointer(pointer)) =
            value.shared()?.written_argument()?
        else {
            return None;
        };
        Some(pointer.shared())
    });
    let Some(pointer) = pointer else {
        return source.clone();
    };
    let block = pointer.node().address.atom();
    if let Some(version) = indexed_array_version(source, block) {
        return version;
    }
    let start = source.parameter_read_start(block);
    // A certified view can name the array at this point even when the
    // index has no earlier version for its storage.
    if start.has_certified_read_view() {
        return start.for_exact_read();
    }
    let version = crate::kernel::resource_tracker::last_same_version_point(
        crate::kernel::resource_tracker::TrackedResource::Block(block),
        &start,
    );
    // The legacy block selector has only a memory view. If it stops at the
    // recorded start itself, keep the point from which that view came.
    match version {
        Some(version) if version.seen_memory().arena_id() != start.seen_memory().arena_id() => {
            version
        }
        _ => start,
    }
}

/// The array version a predicate argument selects when evaluated at `source`.
pub(crate) fn predicate_array_read_point(
    source: ProgramPoint,
    pointer: Option<&Pointer>,
) -> ProgramPoint {
    // With no earlier indexed version, the array is read at the source itself.
    pointer
        .and_then(|pointer| indexed_array_version(&source, &pointer.address().base))
        .unwrap_or_else(|| source.for_exact_read())
}

fn indexed_array_version(source: &ProgramPoint, block: &AddressBase) -> Option<ProgramPoint> {
    crate::instrumentation::measure_operation(
        "kernel",
        "canonical form",
        "array-ref indexed version",
        || {
            let version = source.indexed_array_version(block)?;
            crate::instrumentation::record_deterministic_work(1);
            Some(version)
        },
    )
}

pub(in crate::kernel) fn program_value_bitvector_term(
    value: &ProgramValue,
) -> Option<OldMachineTerm> {
    match program_value_bitvector_input(value.numeric_value())? {
        MachineOperandView::Old(word) => Some(word.clone()),
        MachineOperandView::Shared(root) => KernelTermExport::condition_machine_operand(root).ok(),
    }
}

/// Borrow the scalar's written bitvector, including the legacy Bool and float
/// bit patterns. A caller must explicitly project a complete pointer word.
pub(in crate::kernel) fn program_value_bitvector_input(
    value: &ProgramValue,
) -> Option<MachineOperandView<'_>> {
    match value {
        ProgramValue::Bool(word) => Some(word.operand_view()),
        ProgramValue::Float32(word) => Some(MachineOperandView::Old(word.old_form())),
        ProgramValue::Float64(word) => Some(MachineOperandView::Old(word.old_form())),
        _ => value.written_integer_operand().map(|(_, word)| word),
    }
}

pub(super) fn integer_machine_bounds(
    destination: MachineIntegerType,
) -> (IntegerTerm, IntegerTerm) {
    let (lower, upper) = destination.format().bounds();
    (IntegerTerm::constant(lower), IntegerTerm::constant(upper))
}

fn program_value_from_bitvector_term(
    program_type: ProgramType,
    term: OldMachineTerm,
) -> Option<ProgramValue> {
    ProgramValue::from_bitvector_term(program_type, term)
}

fn evaluate_spec_pointer_offset_paths_in(
    scope: SpecScope<'_>,
    pointer: &SpecExpression,
    elements: &SpecExpression,
    byte_width: u32,
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Vec<SpecExpressionPath>> {
    let mut paths = Vec::new();
    for pointer_path in evaluate_spec_expression_paths_with_algebraic_bindings_in(
        scope,
        pointer,
        assumptions,
        budget,
    )? {
        let ty = pointer_path.value.program_type();
        if ty.is_slice_pointer() {
            budget
                .dropped_runtime_error
                .get_or_insert(RuntimeError::ThinPointerRequired {
                    operation: "pointer arithmetic",
                });
            continue;
        }
        if !ty.is_pointer() {
            continue;
        }
        let Some(pointer) = pointer_path.value.pointer() else {
            continue;
        };
        let element_assumptions = assumptions_with_path_context(
            assumptions,
            &pointer_path.facts,
            &pointer_path.obligations,
        );
        for element_path in evaluate_spec_expression_paths_with_algebraic_bindings_in(
            scope,
            elements,
            &element_assumptions,
            budget,
        )? {
            let Some(displacement) = pointer_index_displacement(&element_path.value, byte_width)
            else {
                continue;
            };
            let Some((facts, obligations)) = merge_execution_pure_facts_and_obligations_under(
                &pointer_path.facts,
                &pointer_path.obligations,
                &element_path.facts,
                &element_path.obligations,
                assumptions,
                &element_assumptions,
            ) else {
                continue;
            };
            let address = pointer.address();
            let offset = AddressOffset::add(address.offset.clone(), displacement);
            paths.push(SpecExpressionPath {
                value: ProgramValue::Pointer(
                    pointer.clone().with_address(address.with_offset(offset)),
                )
                .into(),
                facts,
                obligations,
            });
        }
    }
    Ok(paths)
}

fn narrowing_bound_description(condition: crate::kernel::BooleanOperandView<'_>) -> Option<String> {
    if let Some((operator, [left, right])) =
        crate::kernel::machine_integer::comparison::written_integer_comparison(condition)
    {
        let op = match operator {
            IntegerComparisonOperator::LessEqual => "<=",
            IntegerComparisonOperator::GreaterEqual => ">=",
            _ => return None,
        };
        return Some(format!("{} {op} {}", left.as_const()?, right.as_const()?));
    }
    let (format, relation, [left, right]) = condition.comparison()?;
    let op = match relation {
        CompareRelation::LessEqual => "<=",
        CompareRelation::GreaterEqual => ">=",
        _ => return None,
    };
    Some(match format {
        MachineIntegerType::Int32 => format!(
            "{} {op} {}",
            left.word32_constant()? as i32,
            right.word32_constant()? as i32
        ),
        MachineIntegerType::Int64 => format!(
            "{} {op} {}",
            left.int64_constant()?,
            right.int64_constant()?
        ),
        MachineIntegerType::UInt64 if relation == CompareRelation::LessEqual => {
            format!(
                "{} <= {}",
                left.uint64_constant()?,
                right.uint64_constant()?
            )
        }
        _ => return None,
    })
}

/// A specification cannot use the value of a conversion whose range bound
/// is intrinsically false. Keep that bound's diagnostic before path merging
/// removes the impossible value path; otherwise lowering reports only zero
/// paths, losing both the destination range and the constant that failed it.
fn refuted_narrowing_error(obligations: &[ProofObligation]) -> Option<RuntimeError> {
    for obligation in obligations {
        let Some(context) = obligation
            .context()
            .filter(|context| context.contains("narrowing"))
        else {
            continue;
        };
        let Proposition::ConditionIs(condition, true) = obligation.proposition() else {
            continue;
        };
        if PureFactContext::decide_intrinsic_operand(condition.producer_view()) != Some(false) {
            continue;
        }
        let comparison = narrowing_bound_description(condition.producer_view());
        let reason = comparison.map_or_else(
            || "the range prerequisite is false".to_string(),
            |comparison| format!("{comparison} is false"),
        );
        return Some(RuntimeError::FunctionContract(format!(
            "{context}: {reason}"
        )));
    }
    None
}

/// The value paths of a C-level evaluation, for a specification that reads
/// them. A path that ended in a runtime error or undefined behavior carries
/// no value and is dropped. When every path did, the first error, or else the
/// first undefined behavior, is recorded on the budget:
/// a proposition with no evaluation path is reported by count, and the count
/// says nothing about why (a load of the wrong width, a read no resource
/// permits). Zero paths stays an ordinary answer here, since a requirement
/// that lowers to no path is retained as an obligation downstream.
fn spec_value_paths_in(
    paths: Vec<ExpressionPath>,
    budget: &mut SpecEvaluation<'_>,
) -> Vec<SpecExpressionPath> {
    spec_execution_value_paths_in(
        paths
            .into_iter()
            .map(|path| path.map_value(SpecValue::Native)),
        budget,
    )
}

fn spec_execution_value_paths_in(
    paths: impl IntoIterator<Item = ExpressionPath<SpecValue>>,
    budget: &mut SpecEvaluation<'_>,
) -> Vec<SpecExpressionPath> {
    let mut first_error = None;
    let mut first_undefined_behavior = None;
    let mut values = Vec::new();
    for path in paths {
        if let Some(error) = refuted_narrowing_error(&path.obligations) {
            first_error.get_or_insert(error);
            continue;
        }
        match path.outcome {
            ExpressionOutcome::Value(value) => values.push(SpecExpressionPath {
                value: if budget.machine_result_production_disabled {
                    value
                } else {
                    value
                        .retain_algebraic_result()
                        .retain_float_result()
                        .retain_boolean_result()
                },
                facts: path.facts,
                obligations: path.obligations,
            }),
            ExpressionOutcome::RuntimeError(error) => {
                first_error.get_or_insert(error);
            }
            ExpressionOutcome::UndefinedBehavior(behavior) => {
                first_undefined_behavior.get_or_insert(behavior);
            }
        }
    }
    if values.is_empty() {
        if let Some(error) = first_error {
            budget.dropped_runtime_error.get_or_insert(error);
        } else if let Some(behavior) = first_undefined_behavior {
            budget.dropped_undefined_behavior.get_or_insert(behavior);
        }
    }
    values
}

fn spec_expression_pointer_step_width(
    state: &ExecutionState,
    expression: &SpecExpression,
) -> Option<u32> {
    match expression {
        SpecExpression::Value(value) => value
            .program_type()
            .pointee_type()
            .map(ProgramType::byte_width),
        SpecExpression::ObjectAddress(address) => address
            .value_type
            .pointer_to()
            .map(|_| address.value_type.byte_width()),
        SpecExpression::ProgramExpression(expression) => {
            program_expression_pointer_step_width(state, expression)
        }
        SpecExpression::PointerOffset { byte_width, .. } => Some(*byte_width),
        SpecExpression::Add(left, right) => spec_expression_pointer_step_width(state, left)
            .or_else(|| spec_expression_pointer_step_width(state, right)),
        SpecExpression::Subtract(left, _) => spec_expression_pointer_step_width(state, left),
        _ => None,
    }
}

impl SpecDivision {
    fn of(budget: &SpecEvaluation<'_>) -> Self {
        if budget.program_definedness {
            Self::CDefined
        } else {
            Self::Total
        }
    }
}

/// Logical arithmetic retains its domain independently of the current facts.
/// Pointer and floating operations keep their type-specific evaluator.
fn apply_spec_arithmetic(
    op: crate::kernel::MachineBinaryOp,
    left: ProgramValue,
    right: ProgramValue,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
    apply: impl Fn(
        ProgramValue,
        ProgramValue,
        ExecutionFacts,
        Vec<ProofObligation>,
        &PureFactContext,
    ) -> Vec<ExpressionPath>,
) -> Vec<ExpressionPath> {
    apply_spec_arithmetic_with(
        op,
        SpecDivision::Total,
        left,
        right,
        facts,
        obligations,
        assumptions,
        apply,
    )
}

#[allow(clippy::too_many_arguments)]
fn apply_spec_arithmetic_with(
    op: crate::kernel::MachineBinaryOp,
    division: SpecDivision,
    left: ProgramValue,
    right: ProgramValue,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
    apply: impl Fn(
        ProgramValue,
        ProgramValue,
        ExecutionFacts,
        Vec<ProofObligation>,
        &PureFactContext,
    ) -> Vec<ExpressionPath>,
) -> Vec<ExpressionPath> {
    if let Some(mut path) = crate::kernel::eval::apply_spec_machine_arithmetic(
        op,
        division,
        &left,
        &right,
        &facts,
        &obligations,
    ) {
        apply_held_resource_domain_policy(&mut path.obligations[obligations.len()..], assumptions);
        return vec![path];
    }
    apply(left, right, facts, obligations, assumptions)
}

fn apply_held_resource_domain_policy(
    obligations: &mut [ProofObligation],
    assumptions: &PureFactContext,
) {
    // A held body's projection assumes the domain its fold established.
    // Keep the debt while distinguishing it from a new proof obligation.
    // Ordinary entry requirements, calls and folds retain mandatory domains.
    if assumptions.should_assume_held_resource_domains() {
        for obligation in obligations {
            if obligation.evaluation_domain {
                obligation.assumable = true;
            }
        }
    }
}

fn evaluate_spec_scalar_binary_paths_in(
    expression: &SpecExpression,
    scope: SpecScope<'_>,
    left: &SpecExpression,
    right: &SpecExpression,
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
    apply: impl Fn(
        ProgramValue,
        ProgramValue,
        ExecutionFacts,
        Vec<ProofObligation>,
    ) -> Vec<ExpressionPath>,
) -> ExecutionResult<Vec<SpecExpressionPath>> {
    let mut paths = Vec::new();
    for left_path in
        evaluate_spec_expression_paths_with_algebraic_bindings_in(scope, left, assumptions, budget)?
    {
        let right_assumptions =
            assumptions_with_path_context(assumptions, &left_path.facts, &left_path.obligations);
        for right_path in evaluate_spec_expression_paths_with_algebraic_bindings_in(
            scope,
            right,
            &right_assumptions,
            budget,
        )? {
            let Some((facts, obligations)) = merge_execution_pure_facts_and_obligations_under(
                &left_path.facts,
                &left_path.obligations,
                &right_path.facts,
                &right_path.obligations,
                assumptions,
                &right_assumptions,
            ) else {
                continue;
            };
            if left_path.value.program_type() == ProgramType::Bool
                || right_path.value.program_type() == ProgramType::Bool
            {
                // Decision D2: a `Bool` is not a number.
                return Err(ExecutionLimit::BoolArithmetic);
            }
            if let Some(mut result) = shared_machine::apply_expression_values(
                expression,
                &left_path.value,
                &right_path.value,
                budget,
            ) {
                apply_held_resource_domain_policy(&mut result.obligations, assumptions);
                let mut obligations = obligations;
                obligations.extend(result.obligations);
                paths.push(SpecExpressionPath {
                    facts: shared_machine::result_facts(
                        expression,
                        &result.value,
                        facts,
                        assumptions,
                    ),
                    value: result.value.into(),
                    obligations,
                });
                continue;
            }
            paths.extend(spec_value_paths_in(
                apply(
                    left_path.value.clone().into_native(),
                    right_path.value.into_native(),
                    facts,
                    obligations,
                ),
                budget,
            ));
        }
    }
    Ok(paths)
}

fn evaluate_spec_scalar_unary_paths_in(
    scope: SpecScope<'_>,
    expression: &SpecExpression,
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
    apply: impl Fn(ProgramValue, ExecutionFacts, Vec<ProofObligation>) -> Vec<ExpressionPath>,
) -> ExecutionResult<Vec<SpecExpressionPath>> {
    evaluate_spec_scalar_unary_paths_retaining_type_in(
        scope,
        expression,
        assumptions,
        budget,
        None,
        None,
        apply,
    )
}

// A same-format cast changes neither a retained machine value nor its debts.
// Bitwise NOT retains its ordinary promotion or annotated narrow format.
fn evaluate_spec_scalar_unary_paths_retaining_type_in(
    scope: SpecScope<'_>,
    expression: &SpecExpression,
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
    retained_type: Option<ProgramType>,
    bitwise_not: Option<Option<MachineIntegerType>>,
    apply: impl Fn(ProgramValue, ExecutionFacts, Vec<ProofObligation>) -> Vec<ExpressionPath>,
) -> ExecutionResult<Vec<SpecExpressionPath>> {
    let mut paths = Vec::new();
    for mut path in evaluate_spec_expression_paths_with_algebraic_bindings_in(
        scope,
        expression,
        assumptions,
        budget,
    )? {
        if !budget.machine_result_production_disabled
            && let Some(narrow) = bitwise_not
            && let Some(value) = shared_machine::bitwise_not(&path.value, narrow)
        {
            path.value = value.into();
            paths.push(path);
            continue;
        }
        if !budget.machine_result_production_disabled
            && retained_type
                .is_some_and(|target| shared_machine::call_cast_refused(&path.value, target))
        {
            budget
                .dropped_runtime_error
                .get_or_insert(RuntimeError::TypeMismatch);
            continue;
        }
        if let Some(target) = retained_type
            && let Some(value) = shared_machine::cast_in_evaluation(
                &path.value,
                target,
                !budget.machine_result_production_disabled,
            )
        {
            path.value = value.into();
            paths.push(path);
            continue;
        }
        if !budget.machine_result_production_disabled
            && matches!(path.value, SpecValue::Shared(_))
            && retained_type == Some(path.value.program_type())
            && !path.value.program_type().is_pointer()
        {
            paths.push(path);
            continue;
        }
        if let Some(target) = retained_type
            && target.is_pointer()
            && !target.is_slice_pointer()
            && !matches!(target, ProgramType::FunctionPointer(_))
            && path.value.shared().is_some()
            && !path.value.is_pointer_integer()
            && let Some((MachineIntegerType::Int64 | MachineIntegerType::UInt64, word)) =
                path.value.machine()
        {
            let outcome = crate::kernel::eval::cast_plain_lp64_operand_to_pointer(
                word,
                target,
                &mut path.obligations,
                assumptions,
                None,
            )
            .map(ExpressionOutcome::Value)
            .unwrap_or_else(ExpressionOutcome::RuntimeError);
            paths.extend(spec_value_paths_in(
                vec![ExpressionPath {
                    outcome,
                    facts: path.facts,
                    obligations: path.obligations,
                }],
                budget,
            ));
            continue;
        }
        // A thin pointer cast to a thin pointer type reads the retained
        // handle in place; the result keeps its producer.
        if !budget.machine_result_production_disabled
            && let Some(target) = retained_type
            && target.is_pointer()
            && !target.is_slice_pointer()
            && let Some(root) = path.value.shared()
            && let Some(pointer) = path.value.pointer()
            && !pointer.is_wide()
        {
            let cast = crate::kernel::eval::cast_pointer_value(pointer.clone(), target);
            let value: SpecValue = root.refined_pointer_argument(&cast).into();
            paths.extend(spec_execution_value_paths_in(
                [ExpressionPath {
                    outcome: ExpressionOutcome::Value(value),
                    facts: path.facts,
                    obligations: path.obligations,
                }],
                budget,
            ));
            continue;
        }
        // An explicit pointer cast can change bounds metadata even when its
        // type is unchanged. Let the existing cast producer select that payload,
        // then retain its producer and unchanged address children.
        let retained_pointer = (!budget.machine_result_production_disabled
            && retained_type.is_some_and(|target| target.is_pointer()))
        .then(|| path.value.clone());
        let results = apply(path.value.into_native(), path.facts, path.obligations);
        if let Some(source) = retained_pointer {
            paths.extend(spec_execution_value_paths_in(
                results
                    .into_iter()
                    .map(|path| path.map_value(|value| source.retain_checked_pointer(value))),
                budget,
            ));
        } else {
            paths.extend(spec_value_paths_in(results, budget));
        }
    }
    Ok(paths)
}

/// Project the thin pointer before asking for any written form of the count.
fn slice_data_value(value: SpecValue) -> Option<SpecValue> {
    if !value.program_type().is_slice_pointer() {
        return None;
    }
    if let Some(root) = value.shared()
        && let Some(slice) = root.pointer_payload()
    {
        return Some(KernelTerm::shared_pointer_value(slice.as_ptr()).into());
    }
    // Older inputs can carry a written pointer argument rather than a pointer producer.
    match value.into_native() {
        ProgramValue::Pointer(slice) if slice.is_wide() => {
            Some(ProgramValue::Pointer(slice.as_ptr()).into())
        }
        _ => None,
    }
}

/// `slice::from_raw_parts(data, count)`: the wide pointer with thin part
/// `data` and element count `count` (`Pointer::with_element_count`), built
/// directly; it owes nothing and adds no fact. The operands are evaluated in
/// order, as a binary operator's are. A wide `data` is refused, naming
/// `.as_ptr()`; a thin pointer no slice has, such as `void *`, or a count
/// that is not a `u64`, is a type mismatch.
fn evaluate_spec_slice_from_raw_parts_paths_in(
    scope: SpecScope<'_>,
    data: &SpecExpression,
    count: &SpecExpression,
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Vec<SpecExpressionPath>> {
    let mut paths = Vec::new();
    for data_path in
        evaluate_spec_expression_paths_with_algebraic_bindings_in(scope, data, assumptions, budget)?
    {
        let count_assumptions =
            assumptions_with_path_context(assumptions, &data_path.facts, &data_path.obligations);
        for count_path in evaluate_spec_expression_paths_with_algebraic_bindings_in(
            scope,
            count,
            &count_assumptions,
            budget,
        )? {
            let Some((facts, obligations)) = merge_execution_pure_facts_and_obligations_under(
                &data_path.facts,
                &data_path.obligations,
                &count_path.facts,
                &count_path.obligations,
                assumptions,
                &count_assumptions,
            ) else {
                continue;
            };
            let data_type = data_path.value.program_type();
            let outcome = if data_type.is_slice_pointer() {
                ExpressionOutcome::RuntimeError(RuntimeError::ThinPointerRequired {
                    operation: "`slice::from_raw_parts`",
                })
            } else if SliceElement::of_thin_pointer_type(data_type).is_none()
                || count_path.value.program_type() != ProgramType::UInt64
            {
                ExpressionOutcome::RuntimeError(RuntimeError::TypeMismatch)
            } else if !budget.machine_result_production_disabled
                && let Some(count) = count_path.value.shared()
                && let Some(data) = data_path.value.shared_pointer()
            {
                ExpressionOutcome::Value(
                    KernelTerm::shared_pointer_value(data.with_element_count(count.clone())).into(),
                )
            } else {
                slice_from_raw_parts_outcome(
                    data_path.value.clone().into_native(),
                    count_path.value.into_native(),
                )
                .map_value(SpecValue::Native)
            };
            paths.extend(spec_execution_value_paths_in(
                [ExpressionPath {
                    outcome,
                    facts,
                    obligations,
                }],
                budget,
            ));
        }
    }
    Ok(paths)
}

fn evaluate_spec_pointer_with_address_paths_in(
    scope: SpecScope<'_>,
    pointer: &SpecExpression,
    address: &SpecExpression,
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Vec<SpecExpressionPath>> {
    let mut paths = Vec::new();
    for pointer_path in evaluate_spec_expression_paths_with_algebraic_bindings_in(
        scope,
        pointer,
        assumptions,
        budget,
    )? {
        let address_assumptions = assumptions_with_path_context(
            assumptions,
            &pointer_path.facts,
            &pointer_path.obligations,
        );
        for address_path in evaluate_spec_expression_paths_with_algebraic_bindings_in(
            scope,
            address,
            &address_assumptions,
            budget,
        )? {
            let Some((facts, obligations)) = merge_execution_pure_facts_and_obligations_under(
                &pointer_path.facts,
                &pointer_path.obligations,
                &address_path.facts,
                &address_path.obligations,
                assumptions,
                &address_assumptions,
            ) else {
                continue;
            };
            let outcome = pointer_with_address_outcome(
                pointer_path.value.clone().into_native(),
                address_path.value.into_native(),
            )
            .map_value(SpecValue::Native);
            paths.extend(spec_execution_value_paths_in(
                [ExpressionPath {
                    outcome,
                    facts,
                    obligations,
                }],
                budget,
            ));
        }
    }
    Ok(paths)
}

/// `with_address(pointer, address)` of evaluated operands: the pointer at
/// the word's address, keeping its provenance, bounds, qualifiers and type.
/// An operand that is no pointer, or a word that is no `uint64`, is a type mismatch.
pub(in crate::kernel) fn pointer_with_address_outcome(
    pointer: ProgramValue,
    address: ProgramValue,
) -> ExpressionOutcome {
    let (ProgramValue::Pointer(pointer), ProgramValue::UInt64(word)) =
        (pointer, address.numeric_value())
    else {
        return ExpressionOutcome::RuntimeError(RuntimeError::TypeMismatch);
    };
    // An explicit address observation already carries the address it names.
    let address = MachineOperandView::Shared(word.operand_root())
        .integer_address()
        .and_then(|address| address.borrow_written_address())
        .cloned()
        .unwrap_or_else(|| Address::from_word_address(word.clone()));
    ExpressionOutcome::Value(ProgramValue::Pointer(pointer.with_address(address)))
}

/// The slice `slice::from_raw_parts(data, count)` builds from its evaluated
/// operands, shared by the spec and program operations: a wide `data` is
/// refused, naming `.as_ptr()`; a thin pointer no slice has, such as
/// `void *`, or a count that is not a `u64`, is a type mismatch.
pub(in crate::kernel) fn slice_from_raw_parts_outcome(
    data: ProgramValue,
    count: ProgramValue,
) -> ExpressionOutcome {
    // A count is a `u64` read as its number, as an argument word that
    // carries its integer value and an address is.
    let count = match count {
        ProgramValue::PointerInteger(_) => count.numeric_value().clone(),
        count => count,
    };
    match (data, count) {
        (ProgramValue::Pointer(data), _) if data.is_wide() => {
            ExpressionOutcome::RuntimeError(RuntimeError::ThinPointerRequired {
                operation: "`slice::from_raw_parts`",
            })
        }
        (ProgramValue::Pointer(data), ProgramValue::UInt64(count))
            if SliceElement::of_thin_pointer_type(data.program_type()).is_some() =>
        {
            ExpressionOutcome::Value(ProgramValue::Pointer(
                data.with_retained_element_count(count),
            ))
        }
        _ => ExpressionOutcome::RuntimeError(RuntimeError::TypeMismatch),
    }
}

/// `value` where `requirement` holds. The requirement is owed as an
/// evaluation domain, as a divisor's nonzero condition is, and adds no fact:
/// a proof that has not established it is refused, never assumed.
fn evaluate_spec_requires_paths_in(
    scope: SpecScope<'_>,
    requirement: &SpecProposition,
    value: &SpecExpression,
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Vec<SpecExpressionPath>> {
    let mut paths = Vec::new();
    let requirement_paths = {
        lower_spec_proposition_at_state_with_algebraic_bindings_in(
            scope,
            requirement,
            assumptions,
            budget,
        )
    }?;
    for requirement_path in requirement_paths {
        let mut obligations = requirement_path.obligations;
        if !assumptions.proves_exact(&requirement_path.proposition) {
            obligations.push(ProofObligation::evaluation_domain(
                requirement_path.proposition,
            ));
        }
        let value_assumptions =
            assumptions_with_path_context(assumptions, &requirement_path.facts, &obligations);
        for value_path in evaluate_spec_expression_paths_with_algebraic_bindings_in(
            scope,
            value,
            &value_assumptions,
            budget,
        )? {
            // A slice built under a requirement, a Rust subslice, is named
            // here as the form that built it.
            if matches!(value, SpecExpression::SliceFromRawParts { .. })
                && let ProgramValue::Pointer(slice) = value_path.value.native().as_ref()
            {
                required_constructions::record_required_construction(slice);
            }
            if let Some((facts, obligations)) = merge_execution_pure_facts_and_obligations_under(
                &requirement_path.facts,
                &obligations,
                &value_path.facts,
                &value_path.obligations,
                assumptions,
                &value_assumptions,
            ) {
                paths.push(SpecExpressionPath {
                    value: value_path.value,
                    facts,
                    obligations,
                });
            }
        }
    }
    Ok(paths)
}

// A C ternary used in a specification denotes a value over the entry
// state. Use the specification conditional producer so neither arm's
// condition becomes a fact about that state.
fn evaluate_spec_program_expression_paths_in(
    scope: SpecScope<'_>,
    expression: &ProgramExpression,
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Vec<SpecExpressionPath>> {
    if let ProgramExpression::Ternary {
        condition,
        then_branch,
        else_branch,
    } = expression
    {
        budget.consume_expression_step()?;
        let evaluate_operand = |operand: &ProgramExpression,
                                assumptions: &PureFactContext,
                                budget: &mut SpecEvaluation<'_>| {
            let paths =
                evaluate_spec_program_expression_paths_in(scope, operand, assumptions, budget)?;
            // An executable guard must stay scoped to its own case.
            if paths.iter().any(|path| {
                path.facts
                    .iter()
                    .any(|fact| !fact.is_certified() && !fact.is_logical_read_equation())
            }) {
                return Err(ExecutionLimit::Paths);
            }
            Ok(paths)
        };
        let condition_paths = evaluate_operand(condition, assumptions, budget)?
            .into_iter()
            .map(|path| {
                Ok(SpecPropositionPath {
                    conjuncts: None,
                    proposition: path.value.program_truth_claim()?,
                    facts: path.facts,
                    obligations: path.obligations,
                    introductions: Vec::new(),
                })
            })
            .collect::<ExecutionResult<Vec<_>>>()?;
        return join_spec_if_paths_in(
            condition_paths,
            assumptions,
            budget,
            |truth, assumptions, budget| {
                let branch = if truth { then_branch } else { else_branch };
                evaluate_operand(branch, assumptions, budget)
            },
        );
    }
    let _specification = crate::kernel::eval::SpecificationReadScope::enter();
    let native_state = scope.native_expression_state(expression);
    let paths = evaluate_expression_value_paths(&native_state, expression, assumptions, budget)?;
    let retain_results = !budget.machine_result_production_disabled;
    Ok(spec_execution_value_paths_in(
        paths.into_iter().map(|path| {
            path.map_value(|value| {
                let value = if retain_results {
                    value.retain_boolean_result()
                } else {
                    value
                };
                if retain_results
                    && (value.machine().is_some()
                        || value.float().is_some()
                        || value.shared().is_some_and(|root| {
                            matches!(root.ty(), KernelType::Bool | KernelType::Algebraic(_))
                                || root.pointer_payload().is_some()
                                || matches!(root.node(), KernelTermNode::ProgramParameter { .. })
                        }))
                {
                    value
                } else {
                    SpecValue::Native(value.into_native())
                }
            })
        }),
        budget,
    ))
}

fn evaluate_spec_if_paths_in(
    scope: SpecScope<'_>,
    condition: &SpecProposition,
    then_branch: &SpecExpression,
    else_branch: &SpecExpression,
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Vec<SpecExpressionPath>> {
    let previous_guard = std::mem::replace(&mut budget.conditional_guard, true);
    let condition_paths = lower_spec_proposition_at_state_with_algebraic_bindings_in(
        scope,
        condition,
        assumptions,
        budget,
    );
    budget.conditional_guard = previous_guard;
    join_spec_if_paths_in(
        condition_paths?,
        assumptions,
        budget,
        |truth, assumptions, budget| {
            let branch = if truth { then_branch } else { else_branch };
            evaluate_spec_expression_paths_with_algebraic_bindings_in(
                scope,
                branch,
                assumptions,
                budget,
            )
        },
    )
}

/// Whether logical lowering retains the guard, and whether that guard is a
/// closed 32-bit equality whose selected arm determines the result type.
fn spec_if_comparison_retention(
    condition: &StoredConditionTerm,
    checked_reads: bool,
) -> (bool, bool) {
    let view = condition.operand_view();
    if matches!(
        condition.root().map(KernelTerm::node),
        Some(KernelTermNode::BoolEqual { .. })
    ) || view.float_comparison().is_some_and(|(_, _, operands)| {
        operands
            .iter()
            .all(|operand| operand.literal_bits().is_some())
    }) {
        return (true, false);
    }
    if crate::kernel::machine_integer::comparison::is_bounded_machine_comparison(view) {
        return (true, false);
    }
    let Some((format, relation, [left, right])) = view.comparison() else {
        return (false, false);
    };
    let closed = [left, right].into_iter().all(|operand| {
        operand
            .written_literal()
            .and_then(|literal| literal.constant_at(format))
            .is_some()
    });
    if !matches!(
        format,
        MachineIntegerType::Int32
            | MachineIntegerType::UInt32
            | MachineIntegerType::Int64
            | MachineIntegerType::UInt64
    ) {
        // Closed literals below a word are retained as written, as a
        // rewrite rebuilds them: checking, not lowering, decides them.
        return (closed, false);
    }
    if matches!((left.variable(), right.variable()), (Some(a), Some(b)) if a == b) {
        return (true, false);
    }
    if format.format().bits() == 64 && relation == CompareRelation::Equal {
        return (
            [left, right].into_iter().all(|operand| {
                operand.uint64_constant().is_some() || operand.int64_constant().is_some()
            }),
            false,
        );
    }
    let closed_word_equality =
        closed && format.format().bits() == 32 && relation == CompareRelation::Equal;
    (
        closed && (!closed_word_equality || !checked_reads),
        closed_word_equality,
    )
}

/// The arm lowering selects for a spec `if` whose guard is `condition`, or
/// `None` when it keeps the conditional: a retained comparison guard keeps
/// both arms, and any other guard whose truth the guard alone decides
/// selects its arm.
fn spec_if_guard_truth(condition: &Proposition, retained_comparison: bool) -> Option<bool> {
    if retained_comparison {
        None
    } else {
        constant_spec_condition_value(condition)
    }
}

/// The arm logical lowering selects for a spec `if` over machine-integer
/// arms guarded by `condition`, or `None` when it keeps the conditional.
/// `if flag(x) == flag(x) { a } else { b }` lowers to `a`. A producer that
/// rebuilds a conditional with a changed guard selects its arm by this, so
/// the result is the term lowering builds from its spelling.
pub(in crate::kernel) fn logical_spec_if_arm(condition: &StoredConditionTerm) -> Option<bool> {
    let (retained_comparison, _) = spec_if_comparison_retention(condition, false);
    spec_if_guard_truth(
        &Proposition::ConditionIs(condition.clone(), true),
        retained_comparison,
    )
}

fn join_spec_if_paths_in(
    condition_paths: Vec<SpecPropositionPath>,
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
    mut evaluate_branch: impl FnMut(
        bool,
        &PureFactContext,
        &mut SpecEvaluation<'_>,
    ) -> ExecutionResult<Vec<SpecExpressionPath>>,
) -> ExecutionResult<Vec<SpecExpressionPath>> {
    let mut paths = Vec::new();
    for condition_path in condition_paths {
        let branch_assumptions = assumptions_with_path_context(
            assumptions,
            &condition_path.facts,
            &condition_path.obligations,
        );
        // A retained comparison guard is part of the conditional's syntax even
        // when its operands determine its truth intrinsically. Checking may
        // select an arm; logical lowering retains both guarded values.
        let (retained_comparison, closed_word_equality) = match &condition_path.proposition {
            Proposition::ConditionIs(condition, _)
                if !budget.machine_result_production_disabled =>
            {
                spec_if_comparison_retention(condition, budget.checked_reads)
            }
            _ => (false, false),
        };
        let condition_truth = spec_if_guard_truth(&condition_path.proposition, retained_comparison);

        let branch_paths = match condition_truth {
            Some(truth) => evaluate_branch(truth, &branch_assumptions, budget)?,
            None => {
                // Each arm is evaluated only where the condition selects it,
                // as with `implies` and `or`, so its evaluation obligations
                // are owed only there. `if d != 0 { a / d } else { 0 }` is then
                // defined whatever the facts. The arms are lowered under the
                // same assumptions, so their terms do not depend on the guard.
                let condition = &condition_path.proposition;
                let negated_condition = negated_lowered_condition(condition);
                let scalar = |path: &SpecExpressionPath| {
                    path.value.machine().is_some_and(|(format, _)| {
                        matches!(
                            format,
                            MachineIntegerType::Int32
                                | MachineIntegerType::UInt32
                                | MachineIntegerType::Int64
                                | MachineIntegerType::UInt64
                        )
                    }) || (!closed_word_equality && path.value.boolean().is_some())
                };
                let mut evaluate = |truth| evaluate_branch(truth, &branch_assumptions, budget);
                let (then_paths, else_paths) = if retained_comparison
                    && let Some(truth) = constant_spec_condition_value(condition)
                {
                    let selected = evaluate(truth)?;
                    // Other result families keep their existing selected-arm
                    // representation. Do not evaluate their unselected arm.
                    let other = if selected.first().is_some_and(scalar) {
                        evaluate(!truth)?
                    } else {
                        Vec::new()
                    };
                    if truth {
                        (selected, other)
                    } else {
                        (other, selected)
                    }
                } else {
                    (evaluate(true)?, evaluate(false)?)
                };
                let scalar_arms =
                    then_paths
                        .first()
                        .zip(else_paths.first())
                        .is_some_and(|(left, right)| {
                            scalar(left)
                            && scalar(right)
                            // A closed 32-bit equality previously used its selected
                            // arm's type. Joining mixed machine types would promote it.
                            && (!closed_word_equality
                                || left.value.program_type() == right.value.program_type())
                        });
                if retained_comparison
                    && !scalar_arms
                    && let Some(truth) = constant_spec_condition_value(condition)
                {
                    if truth { then_paths } else { else_paths }
                } else {
                    let mut branch_paths = Vec::new();
                    for then_path in then_paths {
                        let then_obligations = obligations_owed_under(
                            &then_path.obligations,
                            condition,
                            |guard, owed| Proposition::Implies(Box::new(guard), Box::new(owed)),
                        );
                        for else_path in &else_paths {
                            let else_obligations = obligations_owed_under(
                                &else_path.obligations,
                                &negated_condition,
                                |_, owed| {
                                    Proposition::Or(Box::new(condition.clone()), Box::new(owed))
                                },
                            );
                            let Some((facts, obligations)) =
                                merge_execution_pure_facts_and_obligations(
                                    &then_path.facts,
                                    &then_obligations,
                                    &else_path.facts,
                                    &else_obligations,
                                    &branch_assumptions,
                                )
                            else {
                                continue;
                            };
                            let Some(value) = SpecValue::conditional(
                                &condition_path.proposition,
                                &then_path.value,
                                &else_path.value,
                                !budget.machine_result_production_disabled,
                            )?
                            else {
                                if then_path.value.program_type().is_pointer()
                                    && else_path.value.program_type().is_pointer()
                                {
                                    budget.dropped_symbolic_pointer_conditional = true;
                                }
                                continue;
                            };
                            branch_paths.push(SpecExpressionPath {
                                value,
                                facts,
                                obligations,
                            });
                        }
                    }
                    branch_paths
                }
            }
        };

        for branch_path in branch_paths {
            if let Some((facts, obligations)) = merge_execution_pure_facts_and_obligations_under(
                &condition_path.facts,
                &condition_path.obligations,
                &branch_path.facts,
                &branch_path.obligations,
                assumptions,
                &branch_assumptions,
            ) {
                paths.push(SpecExpressionPath {
                    value: if budget.machine_result_production_disabled {
                        branch_path.value
                    } else {
                        branch_path.value.retain_pointer_result()
                    },
                    facts,
                    obligations,
                });
            }
        }
    }
    Ok(paths)
}

/// The lowered negation of a lowered condition, as an execution spells the
/// branch it did not take.
fn negated_lowered_condition(condition: &Proposition) -> Proposition {
    match condition {
        Proposition::ConditionIs(term, value) => Proposition::condition_is(term.clone(), !value),
        Proposition::Not(body) => body.as_ref().clone(),
        proposition => Proposition::Not(Box::new(proposition.clone())),
    }
}

/// The obligations of a conditional arm, owed only where `guard` selects that
/// arm: one the guard itself states is met there, and every other becomes
/// `guarded(guard, obligation)`.
fn obligations_owed_under(
    obligations: &[ProofObligation],
    guard: &Proposition,
    guarded: impl Fn(Proposition, Proposition) -> Proposition,
) -> Vec<ProofObligation> {
    obligations
        .iter()
        .filter(|obligation| obligation.proposition() != guard)
        .cloned()
        .map(|obligation| {
            obligation.map_proposition(|proposition| guarded(guard.clone(), proposition))
        })
        .collect()
}

fn simple_integer_if_arm(expression: &SpecIntegerExpression) -> bool {
    matches!(
        expression,
        SpecIntegerExpression::Term(term)
            if term.as_constant().is_some() || term.as_variable().is_some()
    )
}

/// Constructor trees with literal or bound fields require no evaluation
/// domain. Partial operations and calls still use the selected-arm evaluator.
fn simple_algebraic_if_arm(expression: &SpecAlgebraicExpression) -> bool {
    use walk::{SpecNode, Visit, spec_tree_all};
    spec_tree_all(SpecNode::Algebraic(expression), |node| {
        crate::instrumentation::record_deterministic_work(1);
        match node {
            SpecNode::Algebraic(value) => match value.node {
                SpecAlgebraicExpressionNode::Variable(_)
                | SpecAlgebraicExpressionNode::Binding(_) => Visit::Skip,
                SpecAlgebraicExpressionNode::Constructor { .. } => Visit::Descend,
                _ => Visit::Stop(()),
            },
            SpecNode::AlgebraicValue(_) => Visit::Descend,
            SpecNode::Integer(value) if simple_integer_if_arm(value) => Visit::Skip,
            SpecNode::Expression(SpecExpression::Value(_)) => Visit::Skip,
            _ => Visit::Stop(()),
        }
    })
}

fn retains_closed_value_if(proposition: &Proposition) -> bool {
    matches!(proposition, Proposition::ConditionIs(condition, _)
        if crate::kernel::proof::fact_reasoning::literal_value_if_guard(condition.producer_view()).is_some())
}

/// Preserve a closed guard over simple arms in a logical comparison.
fn evaluate_spec_algebraic_if_paths_in(
    scope: SpecScope<'_>,
    algebraic_type: &AlgebraicType,
    condition: &SpecProposition,
    then_branch: &SpecAlgebraicExpression,
    else_branch: &SpecAlgebraicExpression,
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
    retain_closed: bool,
) -> ExecutionResult<Vec<SpecAlgebraicPath>> {
    if then_branch.algebraic_type != *algebraic_type
        || else_branch.algebraic_type != *algebraic_type
    {
        return Err(ExecutionLimit::Paths);
    }
    let mut paths = Vec::new();
    for condition_path in lower_spec_proposition_at_state_with_algebraic_bindings_in(
        scope,
        condition,
        assumptions,
        budget,
    )? {
        let branch_assumptions = assumptions_with_path_context(
            assumptions,
            &condition_path.facts,
            &condition_path.obligations,
        );
        let retain_closed = retain_closed && retains_closed_value_if(&condition_path.proposition);
        let branch_paths = match (!retain_closed)
            .then(|| constant_spec_condition_value(&condition_path.proposition))
            .flatten()
        {
            Some(truth) => evaluate_spec_algebraic_at_state_with_bindings_in(
                scope,
                if truth { then_branch } else { else_branch },
                &branch_assumptions,
                budget,
            )?,
            None => {
                let (condition, expected) =
                    conditional_guard(&condition_path.proposition).ok_or(ExecutionLimit::Paths)?;
                let shared_guard = (retain_closed || !budget.machine_result_production_disabled)
                    .then(|| condition.kernel_operand());
                // Each arm's obligations are owed only where it is selected,
                // as [`evaluate_spec_if_paths_in`] scopes a scalar arm's.
                let lowered_condition = &condition_path.proposition;
                let negated_condition = negated_lowered_condition(lowered_condition);
                let then_paths = evaluate_spec_algebraic_at_state_with_bindings_in(
                    scope,
                    then_branch,
                    &branch_assumptions,
                    budget,
                )?;
                let else_paths = evaluate_spec_algebraic_at_state_with_bindings_in(
                    scope,
                    else_branch,
                    &branch_assumptions,
                    budget,
                )?;
                let mut branch_paths = Vec::new();
                for then_path in then_paths {
                    let then_obligations = obligations_owed_under(
                        &then_path.obligations,
                        lowered_condition,
                        |guard, owed| Proposition::Implies(Box::new(guard), Box::new(owed)),
                    );
                    for else_path in &else_paths {
                        let else_obligations = obligations_owed_under(
                            &else_path.obligations,
                            &negated_condition,
                            |_, owed| {
                                Proposition::Or(Box::new(lowered_condition.clone()), Box::new(owed))
                            },
                        );
                        let Some((facts, obligations)) = merge_execution_pure_facts_and_obligations(
                            &then_path.facts,
                            &then_obligations,
                            &else_path.facts,
                            &else_obligations,
                            &branch_assumptions,
                        ) else {
                            continue;
                        };
                        let (then_value, else_value) = if expected {
                            (then_path.value.clone(), else_path.value.clone())
                        } else {
                            (else_path.value.clone(), then_path.value.clone())
                        };
                        branch_paths.push(SpecAlgebraicPath {
                            value: if let Some(guard) = &shared_guard {
                                let arguments = [
                                    guard.clone(),
                                    then_value.into_kernel(),
                                    else_value.into_kernel(),
                                ];
                                AlgebraicResult::Shared(if retain_closed {
                                    KernelTerm::algebraic_if_raw(algebraic_type.clone(), arguments)
                                } else {
                                    KernelTerm::algebraic_if(arguments)
                                })
                            } else {
                                AlgebraicTerm::if_then_else_stored(
                                    condition.clone(),
                                    then_value.into_native_compat(),
                                    else_value.into_native_compat(),
                                )
                                .into()
                            },
                            facts,
                            obligations,
                        });
                    }
                }
                branch_paths
            }
        };
        for branch_path in branch_paths {
            if let Some((facts, obligations)) = merge_execution_pure_facts_and_obligations_under(
                &condition_path.facts,
                &condition_path.obligations,
                &branch_path.facts,
                &branch_path.obligations,
                assumptions,
                &branch_assumptions,
            ) {
                paths.push(SpecAlgebraicPath {
                    value: branch_path.value,
                    facts,
                    obligations,
                });
            }
        }
    }
    Ok(paths)
}

/// Preserve a closed guard over simple arms in a logical comparison.
fn evaluate_spec_integer_if_paths_in(
    scope: SpecScope<'_>,
    condition: &SpecProposition,
    then_branch: &SpecIntegerExpression,
    else_branch: &SpecIntegerExpression,
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
    retain_closed: bool,
) -> ExecutionResult<Vec<SpecIntegerPath>> {
    let mut paths = Vec::new();
    for condition_path in {
        lower_spec_proposition_at_state_with_algebraic_bindings_in(
            scope,
            condition,
            assumptions,
            budget,
        )
    }? {
        let branch_assumptions = assumptions_with_path_context(
            assumptions,
            &condition_path.facts,
            &condition_path.obligations,
        );
        let retain_closed = retain_closed && retains_closed_value_if(&condition_path.proposition);
        let branch_paths = match (!retain_closed)
            .then(|| constant_spec_condition_value(&condition_path.proposition))
            .flatten()
        {
            Some(truth) => evaluate_spec_integer_expression_paths_in(
                scope,
                if truth { then_branch } else { else_branch },
                &branch_assumptions,
                budget,
            )?,
            None => {
                let (condition, expected) =
                    conditional_guard(&condition_path.proposition).ok_or(ExecutionLimit::Paths)?;
                let condition = condition.kernel_operand();
                // Each arm's obligations are owed only where it is selected,
                // as [`evaluate_spec_if_paths_in`] scopes a scalar arm's.
                let lowered_condition = &condition_path.proposition;
                let negated_condition = negated_lowered_condition(lowered_condition);
                let then_paths = evaluate_spec_integer_expression_paths_in(
                    scope,
                    then_branch,
                    &branch_assumptions,
                    budget,
                )?;
                let else_paths = evaluate_spec_integer_expression_paths_in(
                    scope,
                    else_branch,
                    &branch_assumptions,
                    budget,
                )?;
                let mut branch_paths = Vec::new();
                for then_path in then_paths {
                    let then_obligations = obligations_owed_under(
                        &then_path.obligations,
                        lowered_condition,
                        |guard, owed| Proposition::Implies(Box::new(guard), Box::new(owed)),
                    );
                    for else_path in &else_paths {
                        let else_obligations = obligations_owed_under(
                            &else_path.obligations,
                            &negated_condition,
                            |_, owed| {
                                Proposition::Or(Box::new(lowered_condition.clone()), Box::new(owed))
                            },
                        );
                        let Some((facts, obligations)) = merge_execution_pure_facts_and_obligations(
                            &then_path.facts,
                            &then_obligations,
                            &else_path.facts,
                            &else_obligations,
                            &branch_assumptions,
                        ) else {
                            continue;
                        };
                        let (then_value, else_value) = if expected {
                            (then_path.value.clone(), else_path.value.clone())
                        } else {
                            (else_path.value.clone(), then_path.value.clone())
                        };
                        branch_paths.push(SpecIntegerPath {
                            value: if retain_closed {
                                IntegerResult::from_kernel(KernelTerm::integer_if_raw([
                                    condition.clone(),
                                    then_value.into_kernel(),
                                    else_value.into_kernel(),
                                ]))
                            } else {
                                IntegerResult::conditional(
                                    condition.clone(),
                                    then_value,
                                    else_value,
                                )
                            },
                            facts,
                            obligations,
                        });
                    }
                }
                branch_paths
            }
        };
        for branch_path in branch_paths {
            if let Some((facts, obligations)) = merge_execution_pure_facts_and_obligations_under(
                &condition_path.facts,
                &condition_path.obligations,
                &branch_path.facts,
                &branch_path.obligations,
                assumptions,
                &branch_assumptions,
            ) {
                paths.push(SpecIntegerPath {
                    value: branch_path.value,
                    facts,
                    obligations,
                });
            }
        }
    }
    Ok(paths)
}

fn evaluate_spec_range_fold_paths_in(
    scope: SpecScope<'_>,
    start_expression: &SpecExpression,
    end_expression: &SpecExpression,
    initial: &SpecExpression,
    accumulator: &BindingName,
    item: &BindingName,
    body: &SpecExpression,
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Vec<SpecExpressionPath>> {
    let mut paths = Vec::new();
    let mut state_independent = None;
    for start_path in evaluate_spec_expression_paths_with_algebraic_bindings_in(
        scope,
        start_expression,
        assumptions,
        budget,
    )? {
        let start = start_path.value;
        if start.program_type() != ProgramType::Int32 {
            continue;
        };
        let start_assumptions =
            assumptions_with_path_context(assumptions, &start_path.facts, &start_path.obligations);
        for end_path in evaluate_spec_expression_paths_with_algebraic_bindings_in(
            scope,
            end_expression,
            &start_assumptions,
            budget,
        )? {
            let end = end_path.value;
            if end.program_type() != ProgramType::Int32 {
                continue;
            };
            let Some((bound_facts, bound_obligations)) =
                merge_execution_pure_facts_and_obligations_under(
                    &start_path.facts,
                    &start_path.obligations,
                    &end_path.facts,
                    &end_path.obligations,
                    assumptions,
                    &start_assumptions,
                )
            else {
                continue;
            };
            let bound_assumptions =
                assumptions_with_path_context(assumptions, &bound_facts, &bound_obligations);
            for initial_path in evaluate_spec_expression_paths_with_algebraic_bindings_in(
                scope,
                initial,
                &bound_assumptions,
                budget,
            )? {
                let Some((facts, obligations)) = merge_execution_pure_facts_and_obligations_under(
                    &bound_facts,
                    &bound_obligations,
                    &initial_path.facts,
                    &initial_path.obligations,
                    assumptions,
                    &bound_assumptions,
                ) else {
                    continue;
                };
                let Some(path) = evaluate_spec_range_fold_body_path_in(
                    scope,
                    start.clone(),
                    end.clone(),
                    initial_path.value,
                    accumulator,
                    item,
                    body,
                    || {
                        *state_independent.get_or_insert_with(|| {
                            [start_expression, end_expression, initial, body]
                                .into_iter()
                                .all(super::functions::spec_expression_is_state_independent)
                        })
                    },
                    facts,
                    obligations,
                    assumptions,
                    budget,
                )?
                else {
                    continue;
                };
                paths.push(path);
            }
        }
    }
    Ok(paths)
}

// Typed lambda application introduces lexical lets and identity casts.
// Look through those aliases before testing the scoped callback's root.
fn spec_fold_projection_candidate(body: &SpecExpression) -> bool {
    match body {
        SpecExpression::ProgramExpression(ProgramExpression::Variable(_)) => true,
        SpecExpression::Value(value) => value
            .int32_word()
            .and_then(MachineOperandView::word32_constant)
            .is_some(),
        SpecExpression::ProgramExpression(ProgramExpression::Value(value)) => value
            .int32_word()
            .and_then(MachineOperandView::word32_constant)
            .is_some(),
        SpecExpression::Cast(value, ProgramType::Int32) => spec_fold_projection_candidate(value),
        SpecExpression::Let { value, body, .. } => {
            spec_fold_projection_candidate(value) && spec_fold_projection_candidate(body)
        }
        _ => false,
    }
}

fn evaluate_spec_range_fold_body_path_in(
    scope: SpecScope<'_>,
    start: SpecValue,
    end: SpecValue,
    initial: SpecValue,
    accumulator: &BindingName,
    item: &BindingName,
    body: &SpecExpression,
    state_independent: impl FnOnce() -> bool,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
    budget: &mut SpecEvaluation<'_>,
) -> ExecutionResult<Option<SpecExpressionPath>> {
    let constant = |value: &SpecValue| value.machine()?.1.written_word32();
    let endpoints = (constant(&start), constant(&end));
    let same_bound = || {
        int32_fold_operand(&start)
            .zip(int32_fold_operand(&end))
            .is_some_and(|(start, end)| crate::kernel::shared_machine_syntax_equal(&start, &end))
    };
    let empty = match endpoints {
        (Some(start), Some(end)) => (end as i32) <= (start as i32),
        _ => same_bound(),
    };
    let short = endpoints.0.zip(endpoints.1).is_some_and(|(start, end)| {
        KernelFold::is_short_nonempty_int32_range(start as i32, end as i32)
    });
    let projection_candidate = !empty
        && endpoints.0.is_some()
        && endpoints.1.is_some()
        && spec_fold_projection_candidate(body);
    let mut retained = None;
    if (empty || short || projection_candidate) && state_independent() {
        // The scoped callback supplies the written term. Empty and total
        // callbacks owe no iteration obligations. Other short folds still
        // evaluate the concrete iterations below to check definedness.
        let body_scope = symbolic_int32_fold_scope(scope, accumulator, item);
        let body_paths = match evaluate_spec_expression_paths_with_algebraic_bindings_in(
            body_scope.as_scope(),
            body,
            &PureFactContext::new(),
            budget,
        ) {
            Ok(paths) => paths,
            Err(ExecutionLimit::Paths | ExecutionLimit::DisjunctionRightUndefined) if short => {
                Vec::new()
            }
            Err(limit) => return Err(limit),
        };
        if let [body_path] = body_paths.as_slice()
            && let Some(value) = symbolic_spec_range_fold_value(
                start.clone(),
                end.clone(),
                initial.clone(),
                accumulator,
                item,
                body_path.value.clone(),
            )
        {
            if empty
                || (projection_candidate
                    && body_path.facts.is_empty()
                    && body_path.obligations.is_empty()
                    && value.shared().is_some_and(|root| {
                        matches!(root.node(), KernelTermNode::Fold(fold)
                            if fold.has_projection_or_literal_body())
                    }))
            {
                return Ok(Some(SpecExpressionPath {
                    value,
                    facts,
                    obligations,
                }));
            }
            if short {
                retained = Some(value);
            }
        }
    }
    match endpoints {
        (Some(start), Some(end)) => {
            let mut value = initial;
            let mut facts = facts;
            let mut obligations = obligations;
            for index in concrete_spec_fold_range(start as i32, end as i32) {
                let mut body_scope = bindings::Scope::new(scope, [accumulator, item]);
                body_scope.bind_program_local(accumulator, value);
                body_scope.bind_program_local(item, int32(index as u32).into());
                let body_assumptions =
                    assumptions_with_path_context(assumptions, &facts, &obligations);
                let mut body_paths = evaluate_spec_expression_paths_with_algebraic_bindings_in(
                    body_scope.as_scope(),
                    body,
                    &body_assumptions,
                    budget,
                )?;
                let Some(body_path) = body_paths.pop() else {
                    return Ok(None);
                };
                if !body_paths.is_empty() {
                    return Ok(None);
                }
                let Some((next_facts, next_obligations)) =
                    merge_execution_pure_facts_and_obligations_under(
                        &facts,
                        &obligations,
                        &body_path.facts,
                        &body_path.obligations,
                        assumptions,
                        &body_assumptions,
                    )
                else {
                    return Ok(None);
                };
                value = body_path.value;
                facts = next_facts;
                obligations = next_obligations;
            }
            Ok(Some(SpecExpressionPath {
                value: retained.unwrap_or(value),
                facts,
                obligations,
            }))
        }
        _ => {
            let body_scope = symbolic_int32_fold_scope(scope, accumulator, item);
            let body_assumptions = assumptions_with_path_context(assumptions, &facts, &obligations);
            let mut body_paths = evaluate_spec_expression_paths_with_algebraic_bindings_in(
                body_scope.as_scope(),
                body,
                &body_assumptions,
                budget,
            )?;
            let Some(body_path) = body_paths.pop() else {
                return Ok(None);
            };
            if !body_paths.is_empty() {
                return Ok(None);
            }
            let Some((facts, obligations)) = merge_execution_pure_facts_and_obligations(
                &facts,
                &obligations,
                &body_path.facts,
                &body_path.obligations,
                assumptions,
            ) else {
                return Ok(None);
            };
            let legacy_empty = empty.then(|| int32_fold_operand(&initial)).flatten();
            let Some(value) = symbolic_spec_range_fold_value(
                start,
                end,
                initial,
                accumulator,
                item,
                body_path.value,
            ) else {
                return Ok(None);
            };
            let value = legacy_empty.map(SpecValue::Shared).unwrap_or(value);
            Ok(Some(SpecExpressionPath {
                value,
                facts,
                obligations,
            }))
        }
    }
}

fn symbolic_int32_fold_scope<'a>(
    scope: SpecScope<'a>,
    accumulator: &BindingName,
    item: &BindingName,
) -> bindings::Scope<'a> {
    let mut body_scope = bindings::Scope::new(scope, [accumulator, item]);
    body_scope.bind_program_local(
        accumulator,
        ProgramValue::int32_variable(spec_fold_bound_variable(accumulator, 0)).into(),
    );
    body_scope.bind_program_local(
        item,
        ProgramValue::int32_variable(spec_fold_bound_variable(item, 1)).into(),
    );
    body_scope
}

pub(super) fn concrete_spec_fold_range(start: i32, end: i32) -> std::ops::Range<i32> {
    if start <= end {
        start..end
    } else {
        start..start
    }
}

/// How many specification fold binders the process may allocate: one per
/// written binder name and role.
pub(super) const SPEC_FOLD_BINDER_LIMIT: u64 = 1 << 40;

pub(super) fn spec_fold_bound_variable(name: &BindingName, salt: u64) -> Variable {
    type Bindings = (u64, BTreeMap<(BindingName, u64), Variable>);
    static VARIABLES: std::sync::OnceLock<std::sync::Mutex<Bindings>> = std::sync::OnceLock::new();
    crate::instrumentation::record_deterministic_work(1);
    let mut bindings = VARIABLES
        .get_or_init(|| std::sync::Mutex::new((0, BTreeMap::new())))
        .lock()
        .unwrap();
    let key = (name.clone(), salt);
    if let Some(variable) = bindings.1.get(&key) {
        return *variable;
    }
    assert!(
        bindings.0 < SPEC_FOLD_BINDER_LIMIT,
        "specification fold binder identities exhausted"
    );
    let variable = Variable::spec_fold_binder(bindings.0);
    bindings.0 += 1;
    bindings.1.insert(key, variable);
    variable
}

fn int32_fold_operand(value: &SpecValue) -> Option<KernelTerm> {
    let (format, operand) = value.machine()?;
    (format == MachineIntegerType::Int32)
        .then(|| KernelTerm::retained_machine_operand(format, operand))
}

pub(super) fn symbolic_spec_range_fold_value(
    start: SpecValue,
    end: SpecValue,
    initial: SpecValue,
    accumulator: &BindingName,
    item: &BindingName,
    body_value: SpecValue,
) -> Option<SpecValue> {
    let start = int32_fold_operand(&start)?;
    let end = int32_fold_operand(&end)?;
    let initial = int32_fold_operand(&initial)?;
    let body = int32_fold_operand(&body_value)?;
    Some(SpecValue::Shared(
        KernelFold::new(
            KernelFoldIndex::Int32,
            spec_fold_bound_variable(accumulator, 0),
            spec_fold_bound_variable(item, 1),
            [start, end, initial, body],
        )
        .expect("int32 fold producer")
        .with_names([BinderName::binding(accumulator), BinderName::binding(item)])
        .into_term(),
    ))
}

/// Preserve the producer's selected guard and carry outer negations in its polarity.
fn conditional_guard(proposition: &Proposition) -> Option<(StoredConditionTerm, bool)> {
    fold_conditional_guard(proposition, |conjunction, left, right| {
        let word = |value| KernelTerm::int32_literal(u32::from(value));
        let select = |guard: StoredConditionTerm, yes, no| match guard.operand_view().constant() {
            Some(true) => yes,
            Some(false) => no,
            None if yes == no => yes,
            None => KernelTerm::machine_if_shared(
                MachineIntegerType::Int32,
                [guard.kernel_operand(), yes, no],
            ),
        };
        let value = compound_guard_word(conjunction, left, right, word, select);
        let root = KernelTerm::boolean_comparison(
            MachineIntegerType::Int32,
            CompareRelation::Equal,
            [value, word(true)],
        );
        StoredConditionTerm::from_root(root).expect("logical compound guard")
    })
}

fn fold_conditional_guard(
    proposition: &Proposition,
    combine: fn(
        bool,
        (StoredConditionTerm, bool),
        (StoredConditionTerm, bool),
    ) -> StoredConditionTerm,
) -> Option<(StoredConditionTerm, bool)> {
    crate::instrumentation::record_deterministic_work(1);
    match proposition {
        Proposition::Not(body) => {
            let (condition, expected) = fold_conditional_guard(body, combine)?;
            Some((condition, !expected))
        }
        Proposition::And(left, right) | Proposition::Or(left, right) => Some((
            combine(
                matches!(proposition, Proposition::And(..)),
                fold_conditional_guard(left, combine)?,
                fold_conditional_guard(right, combine)?,
            ),
            true,
        )),
        Proposition::SequenceMembership { .. } => {
            fold_conditional_guard(&sequence_membership_view(proposition)?, combine)
        }
        _ => proposition_as_stored_single_condition(proposition),
    }
}

/// Encode a compound guard as the int32 word tested against one. Both
/// representations use the same arm order and short-circuit value.
fn compound_guard_word<C, W>(
    conjunction: bool,
    (left, left_expected): (C, bool),
    (right, right_expected): (C, bool),
    word: impl Fn(bool) -> W,
    select: impl Fn(C, W, W) -> W,
) -> W {
    let right = select(right, word(right_expected), word(!right_expected));
    let short_circuit = word(!conjunction);
    if conjunction == left_expected {
        select(left, right, short_circuit)
    } else {
        select(left, short_circuit, right)
    }
}

/// Turn a compound scalar guard into one existing condition without changing
/// its meaning under ambient facts. Each logical node owns its children once;
/// the selected value's arms are not copied through the guard tree.
#[cfg(test)]
fn compound_spec_value_condition(proposition: &Proposition) -> Option<(StoredConditionTerm, bool)> {
    fold_conditional_guard(proposition, |conjunction, left, right| {
        let word = |value| OldMachineTerm::constant(u32::from(value));
        let value = compound_guard_word(
            conjunction,
            left,
            right,
            word,
            OldMachineTerm::if_then_else_stored,
        );
        StoredConditionTerm::int32_equal(value, word(true))
    })
}

/// The only mixed integer arms admitted by a specification conditional are
/// the two 32-bit carriers. Their result carries the unsigned word.
fn conditional_machine_format(
    left: MachineIntegerType,
    right: MachineIntegerType,
) -> Option<MachineIntegerType> {
    use MachineIntegerType::{Int32, UInt32};
    match (left, right) {
        (Int32, UInt32) | (UInt32, Int32) => Some(UInt32),
        _ if left == right => Some(left),
        _ => None,
    }
}

fn native_boolean_conditional(
    proposition: &Proposition,
    yes: &OldMachineTerm,
    no: &OldMachineTerm,
) -> Option<ProgramValue> {
    let (guard, expected) = conditional_guard(proposition)?;
    let (yes, no) = if expected { (yes, no) } else { (no, yes) };
    let mut import = KernelTermImport::for_exact_field_inputs();
    let root = KernelTerm::boolean_if([
        guard.kernel_operand(),
        import.truth_of_bool_word(yes),
        import.truth_of_bool_word(no),
    ]);
    Some(ProgramValue::of_stored_bool(
        StoredConditionTerm::from_root(root).expect("Boolean conditional"),
    ))
}

/// Written reference for the specification conditional parity tests.
#[cfg(test)]
pub(super) fn conditional_spec_value(
    proposition: &Proposition,
    then_value: ProgramValue,
    else_value: ProgramValue,
) -> Option<ProgramValue> {
    if then_value == else_value {
        return Some(then_value);
    }
    let guard = || {
        proposition_as_stored_single_condition(proposition)
            .or_else(|| compound_spec_value_condition(proposition))
    };
    let integer_arm = |value: ProgramValue| {
        let format = MachineIntegerType::from_program_type(value.program_type())?;
        Some((format, program_value_bitvector_term(&value)?))
    };
    match (then_value, else_value) {
        (ProgramValue::Bool(yes), ProgramValue::Bool(no)) => {
            native_boolean_conditional(proposition, yes.old_form(), no.old_form())
        }
        (left, right) => {
            let (left_format, yes) = integer_arm(left)?;
            let (right_format, no) = integer_arm(right)?;
            let format = conditional_machine_format(left_format, right_format)?;
            let (condition, expected) = guard()?;
            let (yes, no) = if expected { (yes, no) } else { (no, yes) };
            crate::kernel::wrap_exact_machine_value(
                format,
                OldMachineTerm::if_then_else_stored(condition, yes, no),
            )
        }
    }
}

// A single-condition probe retains the producer handles. Only consumers that
// need the native spelling pay for the operand trees.
pub(super) enum SingleCondition {
    Stored(StoredConditionTerm),
    AlgebraicEqual(StoredAlgebraicTerm, StoredAlgebraicTerm),
}

impl SingleCondition {
    pub(super) fn into_stored(self) -> StoredConditionTerm {
        match self {
            Self::Stored(condition) => condition,
            Self::AlgebraicEqual(left, right) => {
                let root = KernelTerm::algebraic_equal_raw([
                    left.kernel_operand(),
                    right.kernel_operand(),
                ]);
                StoredConditionTerm::from_root(root).expect("algebraic equality")
            }
        }
    }

    pub(super) fn logical_operand(&self) -> Option<crate::kernel::BooleanOperandView<'_>> {
        let Self::Stored(field) = self else {
            return None;
        };
        let operand = field.producer_view();
        operand.is_bool_value_form().then_some(operand)
    }

    pub(super) fn algebraic_operands(&self) -> Option<[StoredAlgebraicTerm; 2]> {
        match self {
            Self::AlgebraicEqual(a, b) => Some([a.clone(), b.clone()]),
            Self::Stored(_) => None,
        }
    }

    pub(super) fn try_written(&self) -> Option<&StoredConditionTerm> {
        match self {
            Self::Stored(condition) => condition.is_pointer_equality().then_some(condition),
            Self::AlgebraicEqual(..) => None,
        }
    }
}

pub(super) fn single_condition(proposition: &Proposition) -> Option<(SingleCondition, bool)> {
    match proposition {
        Proposition::ConditionIs(condition, truth) => {
            Some((SingleCondition::Stored(condition.clone()), *truth))
        }
        Proposition::SequenceMembership { element, sequence } => {
            let mut comparisons = sequence_member_comparisons(element, sequence);
            match (comparisons.next(), comparisons.next()) {
                (None, _) => Some((
                    SingleCondition::Stored(StoredConditionTerm::constant(false)),
                    true,
                )),
                (Some(comparison), None) => single_condition(&comparison),
                (_, Some(_)) => None,
            }
        }
        Proposition::Equal(Term::Algebraic(left), Term::Algebraic(right)) => Some((
            SingleCondition::AlgebraicEqual(left.clone(), right.clone()),
            true,
        )),
        Proposition::Not(body) => {
            let (condition, value) = single_condition(body)?;
            Some((condition, !value))
        }
        _ => None,
    }
}

pub(crate) fn is_single_normalization_condition(proposition: &Proposition) -> bool {
    single_condition(proposition).is_some()
}

pub(super) fn proposition_as_stored_single_condition(
    proposition: &Proposition,
) -> Option<(StoredConditionTerm, bool)> {
    single_condition(proposition).map(|(leaf, truth)| (leaf.into_stored(), truth))
}

/// The truth value a lowered specification condition establishes on its own,
/// or `None` when deciding it would need an ambient fact.
///
/// This checks intrinsic truth: context-free builtin solving of the
/// lowered proposition, plus the frozen condition checker on the empty
/// context for a bare `ConditionIs`, which is where a retained comparison of
/// two constants is decided. Nothing here reads the surrounding proof
/// context, so a specification `if` lowers to the same shape wherever it is
/// written and wherever it is applied; a condition that holds only under
/// ambient facts is chosen by a proof step, not by lowering.
///
/// A compound condition, `and`, `or` and `not`, is settled part by part:
/// each part is decided once, as written, as a single condition is, and the
/// parts combine as their connective does. An `and` is false when one part
/// is false and true when every part is; an `or` mirrors it. Work is linear
/// in the condition's size, however deeply it nests.
pub(super) fn constant_spec_condition_value(proposition: &Proposition) -> Option<bool> {
    crate::instrumentation::record_deterministic_work(1);
    match proposition {
        Proposition::And(left, right) => connective_value(left, right, false),
        Proposition::Or(left, right) => connective_value(left, right, true),
        Proposition::Not(body) => constant_spec_condition_value(body).map(|value| !value),
        _ => single_spec_condition_value(proposition),
    }
}

/// The value of a connective over `left` and `right` whose parts are each
/// settled once: `deciding` is the value one part settles the whole to
/// (`false` for `and`, `true` for `or`), and the whole is the other value
/// when both parts are.
fn connective_value(left: &Proposition, right: &Proposition, deciding: bool) -> Option<bool> {
    let left = constant_spec_condition_value(left);
    if left == Some(deciding) {
        return left;
    }
    let right = constant_spec_condition_value(right);
    if right == Some(deciding) {
        return right;
    }
    (left == Some(!deciding) && right == Some(!deciding)).then_some(!deciding)
}

/// [`constant_spec_condition_value`] of one condition that is no `and`,
/// `or` or `not`.
fn single_spec_condition_value(proposition: &Proposition) -> Option<bool> {
    // An opaque logical call needs a premise or an explicit unfold. Its
    // truth alone cannot select a branch during context-free lowering.
    if let Proposition::ConditionIs(condition, _) = proposition
        && matches!(
            condition.root().map(KernelTerm::node),
            Some(KernelTermNode::Call { .. })
        )
    {
        return None;
    }
    if let Proposition::ConditionIs(condition, expected) = proposition
        && let Some(KernelTermNode::BoolEqual { arguments }) =
            condition.root().map(KernelTerm::node)
        && arguments
            .iter()
            .any(|arg| matches!(arg.node(), KernelTermNode::Call { .. }))
    {
        let [left, right] = arguments
            .each_ref()
            .map(crate::kernel::BooleanOperandView::Shared);
        // The empty fact context has no truth for the call. An equation
        // containing it can still be reflexive as written or after a read
        // in an argument is replaced by the value stored there.
        if left.syntax_equal(right) {
            return Some(*expected);
        }
        let Proposition::ConditionIs(resolved, truth) =
            crate::kernel::eval::comparison_form(proposition)?
        else {
            return None;
        };
        return PureFactContext::decide_intrinsic_operand(resolved.producer_view())
            .map(|value| value == truth);
    }
    if solve_builtin_prop(proposition) {
        return Some(true);
    }
    if disprove_builtin_prop(proposition) {
        return Some(false);
    }
    match proposition {
        // A read names its version point, so a guard over it is decided as
        // written, never by the value a store left in its cell.
        Proposition::ConditionIs(condition, value) => {
            PureFactContext::decide_intrinsic_operand_as_written(condition.producer_view())
                .map(|decided| decided == *value)
        }
        _ => None,
    }
}

/// Whether one of two values is a `bool` and the other an integer, which
/// decision D2 (Stage 5) refuses to compare or to join.
fn bool_beside_integer(left: &ProgramValue, right: &ProgramValue) -> bool {
    let is_integer = |value: &ProgramValue| {
        !matches!(value, ProgramValue::Bool(_))
            && MachineIntegerType::from_program_type(value.numeric_value().program_type()).is_some()
    };
    (matches!(left, ProgramValue::Bool(_)) && is_integer(right))
        || (is_integer(left) && matches!(right, ProgramValue::Bool(_)))
}

/// The claim that a `ProgramValue::Bool` word has truth `value`. A specification
/// `Bool` (the cast `b as uint8`, rule C1) is the claim on `b` itself; any
/// other word, a C `bool` value this stage still holds as an integer, is
/// C's test of it against zero, `w != 0` for `true` and `w == 0` for
/// `false`, the same test a C branch on the value makes.
fn bool_word_truth_proposition(word: &ProgramValue, value: bool) -> Option<Proposition> {
    let ProgramValue::Bool(term) = word else {
        return None;
    };
    // A word that is not a cast (a havocked carrier) holds C's test
    // `w != 0` at `uint8`: the claim is that test, the very condition the
    // program's own test of the local decides, so the two are one fact.
    Some(StoredConditionTerm::bool_word_truth_claim(
        term.old_form(),
        value,
    ))
}

/// A comparison with a `bool` operand (Stage 5). `Bool` has equality and
/// nothing else, and is not an integer (decision D2): an order, or a
/// comparison with an integer, is refused. Two `Bool` values are equal when
/// they have the same truth (rule L-Eq), and a comparison with `true` or
/// `false` is the claim on the other operand. A `Bool` word that is not a
/// cast (a `match` whose arms are `Bool` values, a havocked carrier) holds
/// the truth C's test `w != 0` at `uint8` gives it (rule C1), so it is
/// compared through that truth too, never as a raw word.
fn bool_comparison_proposition(
    left: &ProgramValue,
    operator: ComparisonOperator,
    right: &ProgramValue,
) -> Option<ExecutionResult<Proposition>> {
    let is_bool = |value: &ProgramValue| matches!(value, ProgramValue::Bool(_));
    if !is_bool(left) && !is_bool(right) {
        return None;
    }
    if bool_beside_integer(left, right) {
        return Some(Err(ExecutionLimit::BoolComparedWithInteger));
    }
    if !is_bool(left) || !is_bool(right) {
        return None;
    }
    let equal = match operator {
        ComparisonOperator::Equal => true,
        ComparisonOperator::NotEqual => false,
        _ => return Some(Err(ExecutionLimit::BoolOrdered)),
    };
    let (ProgramValue::Bool(left_term), ProgramValue::Bool(right_term)) = (left, right) else {
        unreachable!("both operands are `bool`");
    };
    let literal = OldMachineTerm::bool_constant_value;
    match (
        literal(left_term.old_form()),
        literal(right_term.old_form()),
    ) {
        // Two literals keep their comparison; checking decides it
        // (`closed_condition_value`).
        (Some(left), Some(right)) => {
            return Some(Ok(Proposition::condition_is(
                StoredConditionTerm::boolean_equal_raw(
                    StoredConditionTerm::constant(left),
                    StoredConditionTerm::constant(right),
                ),
                equal,
            )));
        }
        (Some(constant), None) => {
            return bool_word_truth_proposition(right, constant == equal).map(Ok);
        }
        (None, Some(constant)) => {
            return bool_word_truth_proposition(left, constant == equal).map(Ok);
        }
        (None, None) => {}
    }
    // Rule L-Eq over the operands' truths, each read at its root. Two casts
    // compare their `Bool`s. When either word is not a cast (a `match` whose
    // arms are carriers, a havocked carrier), both truths are C's test
    // `w != 0` at `uint8` (`nonzero_bool_word`), exact for a cast by rule
    // C1a: the two tests are then one class once their words are, as when
    // the `match` reduces to the other side's cast, and the `match` stays
    // inside its test for that reduction.
    let words = [left_term, right_term];
    let operands = if words.iter().all(|word| word.cast_operand().is_some()) {
        words.map(|word| word.truth())
    } else {
        words.map(|word| StoredConditionTerm::nonzero_bool_word(word.old_form()).kernel_operand())
    };
    let condition = KernelTerm::boolean_equal(operands);
    Some(Ok(Proposition::condition_is(
        StoredConditionTerm::from_root(condition).expect("Boolean equality"),
        equal,
    )))
}

fn program_float_comparison(
    left: FloatOperandView<'_>,
    operator: ComparisonOperator,
    right: FloatOperandView<'_>,
) -> Option<Proposition> {
    let format = left.format();
    if format != right.format() {
        return None;
    }
    // Program values also reduce a constant conditional supplied as a float input.
    let root = if let Some(a) = left.constant_bits()
        && let Some(b) = right.constant_bits()
    {
        KernelTerm::boolean_literal(format.compare_bits(a, b, operator))
    } else {
        KernelTerm::float_compare(
            format,
            operator,
            [left.retained_operand(), right.retained_operand()],
        )
        .ok()?
    };
    Some(Proposition::condition_is(
        StoredConditionTerm::from_root(root)?,
        true,
    ))
}

/// The comparison `left operator right` of two pointers, read from their
/// written views; a retained handle is borrowed in place
/// ([`ExecutionValue::pointer`]).
pub(super) fn pointer_comparison_proposition(
    left: &Pointer,
    operator: ComparisonOperator,
    right: &Pointer,
) -> Option<Proposition> {
    if !left.is_null()
        && !right.is_null()
        && left
            .program_type()
            .pointer_types_compatible(right.program_type())
        && matches!(
            operator,
            ComparisonOperator::Equal | ComparisonOperator::NotEqual
        )
    {
        let condition = StoredConditionTerm::pointer_equal(left, right);
        return Some(Proposition::condition_is(
            condition,
            operator == ComparisonOperator::Equal,
        ));
    }
    if !(left
        .program_type()
        .pointer_types_compatible(right.program_type())
        || left.is_null()
        || right.is_null())
    {
        return None;
    }
    let (condition, value) = match operator {
        ComparisonOperator::Equal => (
            pointer_equality_condition(left.address().clone(), right.address().clone()),
            true,
        ),
        ComparisonOperator::NotEqual => (
            pointer_equality_condition(left.address().clone(), right.address().clone()),
            false,
        ),
        ComparisonOperator::LessThan
        | ComparisonOperator::LessEqual
        | ComparisonOperator::GreaterThan
        | ComparisonOperator::GreaterEqual
            if left.base == right.base =>
        {
            let left = byte_offset_from_pointer_offset(&left.offset)?;
            let right = byte_offset_from_pointer_offset(&right.offset)?;
            (pointer_order_condition(left, right, operator), true)
        }
        ComparisonOperator::LessThan
        | ComparisonOperator::LessEqual
        | ComparisonOperator::GreaterThan
        | ComparisonOperator::GreaterEqual => return None,
    };
    Some(Proposition::condition_is(condition, value))
}

pub(super) fn program_value_comparison_proposition(
    left: &ProgramValue,
    operator: ComparisonOperator,
    right: &ProgramValue,
) -> Option<Proposition> {
    let left = left.numeric_value();
    let right = right.numeric_value();
    // Two values of one abstract type have equality and nothing else.
    match (left, right) {
        (ProgramValue::Parameter(a), ProgramValue::Parameter(b))
            if a.algebraic_type == b.algebraic_type
                && matches!(
                    operator,
                    ComparisonOperator::Equal | ComparisonOperator::NotEqual
                ) =>
        {
            return Some(Proposition::condition_is(
                StoredConditionTerm::algebraic_equal(a, b),
                operator == ComparisonOperator::Equal,
            ));
        }
        (ProgramValue::Parameter(_), _) | (_, ProgramValue::Parameter(_)) => return None,
        _ => {}
    }
    if let (ProgramValue::Pointer(a), ProgramValue::Pointer(b)) = (left, right) {
        return pointer_comparison_proposition(a, operator, b);
    }
    if matches!(left, ProgramValue::Int128(_) | ProgramValue::UInt128(_))
        || matches!(right, ProgramValue::Int128(_) | ProgramValue::UInt128(_))
    {
        // An unsuffixed literal (an `int32` constant) compared with a
        // 128-bit value takes that value's format, by C's conversion, as it
        // does against a 64-bit value: `0 < v` is `0i128 < v`.
        let wide_literal = |value: &ProgramValue, other: &ProgramValue| -> Option<ProgramValue> {
            let ProgramValue::Int32(word) = value else {
                return None;
            };
            let word = word.export_written_word()?;
            word.as_const()?;
            let convert = |ty| {
                crate::kernel::machine_integer::conversion::convert_term(
                    MachineIntegerType::Int32,
                    ty,
                    word.clone(),
                )
            };
            match other {
                ProgramValue::Int128(_) => crate::kernel::wrap_exact_machine_value(
                    MachineIntegerType::Int128,
                    convert(MachineIntegerType::Int128),
                ),
                ProgramValue::UInt128(_) => crate::kernel::wrap_exact_machine_value(
                    MachineIntegerType::UInt128,
                    convert(MachineIntegerType::UInt128),
                ),
                _ => None,
            }
        };
        let (left, right) = match (wide_literal(left, right), wide_literal(right, left)) {
            (Some(literal), _) => (literal, right.clone()),
            (_, Some(literal)) => (left.clone(), literal),
            _ => (left.clone(), right.clone()),
        };
        return crate::kernel::eval::wide_integer_comparison_condition(operator, &left, &right)
            .map(|condition| Proposition::condition_is(condition, true));
    }
    let pointer_condition = match (left, right) {
        (ProgramValue::Pointer(pointer), ProgramValue::Int32(bits))
        | (ProgramValue::Int32(bits), ProgramValue::Pointer(pointer))
            if MachineOperandView::Shared(bits.operand_root()).word32_constant() == Some(0) =>
        {
            match operator {
                ComparisonOperator::Equal => {
                    Some((pointer_is_null_condition(pointer.address().clone()), true))
                }
                ComparisonOperator::NotEqual => {
                    Some((pointer_is_null_condition(pointer.address().clone()), false))
                }
                ComparisonOperator::LessThan
                | ComparisonOperator::LessEqual
                | ComparisonOperator::GreaterThan
                | ComparisonOperator::GreaterEqual => None,
            }
        }
        _ => None,
    };
    if let Some((condition, value)) = pointer_condition {
        return Some(Proposition::condition_is(condition, value));
    }

    let target_type = if matches!(left, ProgramValue::Float64(_))
        || matches!(right, ProgramValue::Float64(_))
    {
        Some(ProgramType::Float64)
    } else if matches!(left, ProgramValue::Float32(_)) || matches!(right, ProgramValue::Float32(_))
    {
        Some(ProgramType::Float32)
    } else {
        None
    };
    if let Some(target_type) = target_type {
        if matches!(
            operator,
            ComparisonOperator::Equal | ComparisonOperator::NotEqual
        ) {
            return FloatOperandView::from_value(left)?.exact_equality(
                FloatOperandView::from_value(right)?,
                operator == ComparisonOperator::Equal,
            );
        }
        let mut obligations = Vec::new();
        let left = coerce_program_value_to_type(
            left.clone(),
            target_type,
            &mut obligations,
            &PureFactContext::new(),
        )?;
        let right = coerce_program_value_to_type(
            right.clone(),
            target_type,
            &mut obligations,
            &PureFactContext::new(),
        )?;
        if !obligations.is_empty() {
            return None;
        }
        let left = FloatOperandView::from_value(&left)?;
        let right = FloatOperandView::from_value(&right)?;
        return program_float_comparison(left, operator, right);
    }

    if matches!(left, ProgramValue::UInt64(_)) || matches!(right, ProgramValue::UInt64(_)) {
        let left = program_value_uint64_term(left)?;
        let right = program_value_uint64_term(right)?;
        let condition = match operator {
            ComparisonOperator::Equal | ComparisonOperator::NotEqual => {
                StoredConditionTerm::uint64_equal(left, right)
            }
            ComparisonOperator::LessThan => StoredConditionTerm::uint64_less_than(left, right),
            ComparisonOperator::LessEqual => StoredConditionTerm::uint64_less_equal(left, right),
            ComparisonOperator::GreaterThan => {
                StoredConditionTerm::uint64_greater_than(left, right)
            }
            ComparisonOperator::GreaterEqual => {
                StoredConditionTerm::uint64_greater_equal(left, right)
            }
        };
        return Some(Proposition::condition_is(
            condition,
            !matches!(operator, ComparisonOperator::NotEqual),
        ));
    }
    if matches!(left, ProgramValue::Int64(_)) || matches!(right, ProgramValue::Int64(_)) {
        let left = program_value_int64_term(left)?;
        let right = program_value_int64_term(right)?;
        let condition = match operator {
            ComparisonOperator::Equal | ComparisonOperator::NotEqual => {
                StoredConditionTerm::int64_equal(left, right)
            }
            ComparisonOperator::LessThan => {
                crate::kernel::StoredConditionTerm::int64_signed_less_than(left, right)
            }
            ComparisonOperator::LessEqual => {
                crate::kernel::StoredConditionTerm::int64_signed_less_equal(left, right)
            }
            ComparisonOperator::GreaterThan => {
                crate::kernel::StoredConditionTerm::int64_signed_greater_than(left, right)
            }
            ComparisonOperator::GreaterEqual => {
                crate::kernel::StoredConditionTerm::int64_signed_greater_equal(left, right)
            }
        };
        return Some(Proposition::condition_is(
            condition,
            !matches!(operator, ComparisonOperator::NotEqual),
        ));
    }

    // Two values of one 8- or 16-bit format compare natively at it: a
    // specification comparison retains its operands' format. An `int32`
    // literal compared with a narrow value takes that value's format when
    // it fits (`x == 0` on a `uint8` is `x == 0u8`); a written conversion
    // (`x as int32 == 7`) is an `int32` operand and stays promoted. Only a
    // C expression promotes narrow operands (`apply_program_comparison`).
    if let Some((format, [a, b])) = native_narrow_comparison_operands(left, right) {
        let (relation, value) = match operator {
            ComparisonOperator::Equal => (CompareRelation::Equal, true),
            ComparisonOperator::NotEqual => (CompareRelation::Equal, false),
            ComparisonOperator::LessThan => (CompareRelation::LessThan, true),
            ComparisonOperator::LessEqual => (CompareRelation::LessEqual, true),
            ComparisonOperator::GreaterThan => (CompareRelation::GreaterThan, true),
            ComparisonOperator::GreaterEqual => (CompareRelation::GreaterEqual, true),
        };
        return Some(Proposition::condition_is(
            StoredConditionTerm::machine_compare_views(format, relation, [a.view(), b.view()]),
            value,
        ));
    }
    // A 32-bit comparison reads its operands at its own format: at
    // `uint32` when either operand is one, a narrow operand widened to
    // `uint32` and an `int32` operand through σ, as the comparison's
    // format converts them; at `int32` otherwise.
    let unsigned =
        matches!(left, ProgramValue::UInt32(_)) || matches!(right, ProgramValue::UInt32(_));
    let format = if unsigned {
        MachineIntegerType::UInt32
    } else {
        MachineIntegerType::Int32
    };
    let left = program_value_word32_term(left, format)?;
    let right = program_value_word32_term(right, format)?;
    let (condition, value) = match operator {
        ComparisonOperator::Equal | ComparisonOperator::NotEqual => (
            if unsigned {
                StoredConditionTerm::uint32_equal(left, right)
            } else {
                StoredConditionTerm::int32_equal(left, right)
            },
            matches!(operator, ComparisonOperator::Equal),
        ),
        ComparisonOperator::LessThan => (
            if unsigned {
                StoredConditionTerm::unsigned_less_than(left, right)
            } else {
                StoredConditionTerm::signed_less_than(left, right)
            },
            true,
        ),
        ComparisonOperator::LessEqual => (
            if unsigned {
                StoredConditionTerm::unsigned_less_equal(left, right)
            } else {
                StoredConditionTerm::signed_less_equal(left, right)
            },
            true,
        ),
        ComparisonOperator::GreaterThan => (
            if unsigned {
                StoredConditionTerm::unsigned_greater_than(left, right)
            } else {
                StoredConditionTerm::signed_greater_than(left, right)
            },
            true,
        ),
        ComparisonOperator::GreaterEqual => (
            if unsigned {
                StoredConditionTerm::unsigned_greater_equal(left, right)
            } else {
                StoredConditionTerm::signed_greater_equal(left, right)
            },
            true,
        ),
    };
    Some(Proposition::condition_is(condition, value))
}

/// An operand of a native narrow specification comparison: a value's own
/// operand root, or the narrow literal an `int32` literal becomes.
enum NarrowComparisonOperand<'a> {
    Value(MachineOperandView<'a>),
    Literal(OldMachineTerm),
}

impl NarrowComparisonOperand<'_> {
    fn view(&self) -> MachineOperandView<'_> {
        match self {
            Self::Value(view) => *view,
            Self::Literal(word) => MachineOperandView::Old(word),
        }
    }
}

/// The format and operands of a specification comparison made natively at
/// 8 or 16 bits: two values of one narrow format, or a narrow value and an
/// `int32` literal its format holds, which becomes that format's constant.
/// One match on each side. A value stays its operand root.
fn native_narrow_comparison_operands<'a>(
    left: &'a ProgramValue,
    right: &'a ProgramValue,
) -> Option<(MachineIntegerType, [NarrowComparisonOperand<'a>; 2])> {
    let narrow = |value: &'a ProgramValue| {
        let (format, operand) = value.written_integer_operand()?;
        (format.format().bits() < 32).then_some((format, NarrowComparisonOperand::Value(operand)))
    };
    let literal = |format: MachineIntegerType, value: &ProgramValue| match value {
        ProgramValue::Int32(literal_word)
            if let Some((crate::kernel::MachineIntegerType::Int32, bits)) =
                &MachineOperandView::Shared(literal_word.operand_root()).written_literal_bits() =>
        {
            narrow_comparison_literal(format, *bits).map(NarrowComparisonOperand::Literal)
        }
        _ => None,
    };
    match (narrow(left), narrow(right)) {
        (Some((format, a)), Some((other, b))) => (format == other).then_some((format, [a, b])),
        (Some((format, a)), None) => Some((format, [a, literal(format, right)?])),
        (None, Some((format, b))) => Some((format, [literal(format, left)?, b])),
        (None, None) => None,
    }
}

fn narrow_comparison_literal(format: MachineIntegerType, bits: u128) -> Option<OldMachineTerm> {
    let value = i128::from(constant_u32(bits) as i32);
    let (low, high) = format.format().bounds();
    (num_bigint::BigInt::from(value) >= low && num_bigint::BigInt::from(value) <= high)
        .then(|| OldMachineTerm::narrow_constant(format, value as u128))
}

/// The term an integer operand of at most 32 bits has at the comparison's
/// 32-bit `format`: its own word at that format, σ of the other 32-bit
/// format's word, a narrow value's widening, or a `Bool`'s cast (rule C1).
pub(crate) fn program_value_word32_term(
    value: &ProgramValue,
    format: MachineIntegerType,
) -> Option<OldMachineTerm> {
    match value.numeric_value() {
        ProgramValue::PointerInteger(_) => unreachable!("numeric projection"),
        value @ (ProgramValue::Bool(_)
        | ProgramValue::Int8(_)
        | ProgramValue::Int16(_)
        | ProgramValue::Int32(_)
        | ProgramValue::UInt8(_)
        | ProgramValue::UInt16(_)
        | ProgramValue::UInt32(_)) => {
            crate::kernel::eval::promote_program_path_value(value.clone(), format)
        }
        ProgramValue::Int128(_)
        | ProgramValue::UInt128(_)
        | ProgramValue::Void
        | ProgramValue::Int64(_)
        | ProgramValue::UInt64(_)
        | ProgramValue::Pointer(_)
        | ProgramValue::Parameter(_)
        | ProgramValue::Float32(_)
        | ProgramValue::Float64(_) => None,
    }
}

/// The word an integer operand has at `int64`: its own word, a 32-bit
/// word's extension, or a narrow value's or `Bool`'s conversion.
fn program_value_int64_term(value: &ProgramValue) -> Option<OldMachineTerm> {
    match value.numeric_value() {
        ProgramValue::PointerInteger(_) => unreachable!("numeric projection"),
        ProgramValue::Int64(_) => program_value_bitvector_term(value),
        ProgramValue::Int32(value) => value
            .export_written_word()
            .map(OldMachineTerm::int64_from_32),
        ProgramValue::UInt32(value) => value
            .export_written_word()
            .map(OldMachineTerm::int64_from_uint32),
        value @ (ProgramValue::Bool(_)
        | ProgramValue::Int8(_)
        | ProgramValue::Int16(_)
        | ProgramValue::UInt8(_)
        | ProgramValue::UInt16(_)) => crate::kernel::eval::promote_program_path_value(
            value.clone(),
            MachineIntegerType::Int64,
        ),
        ProgramValue::Int128(_)
        | ProgramValue::UInt128(_)
        | ProgramValue::Void
        | ProgramValue::UInt64(_)
        | ProgramValue::Pointer(_)
        | ProgramValue::Parameter(_)
        | ProgramValue::Float32(_)
        | ProgramValue::Float64(_) => None,
    }
}

/// The word an integer operand has at `uint64`, modulo 2^64: its own word,
/// a 32-bit word's conversion, or a narrow value's or `Bool`'s.
fn program_value_uint64_term(value: &ProgramValue) -> Option<OldMachineTerm> {
    match value.numeric_value() {
        ProgramValue::PointerInteger(_) => unreachable!("numeric projection"),
        ProgramValue::UInt64(_) => program_value_bitvector_term(value),
        ProgramValue::Int64(_) => {
            program_value_bitvector_term(value).map(OldMachineTerm::uint64_from_int64)
        }
        ProgramValue::Int32(value) => value
            .export_written_word()
            .map(OldMachineTerm::uint64_from_int32),
        ProgramValue::UInt32(value) => value
            .export_written_word()
            .map(OldMachineTerm::uint64_from_32),
        ProgramValue::Bool(word) => Some(OldMachineTerm::bool_word_as(
            MachineIntegerType::UInt64,
            word.old_form(),
        )),
        value @ (ProgramValue::Int8(_)
        | ProgramValue::Int16(_)
        | ProgramValue::UInt8(_)
        | ProgramValue::UInt16(_)) => {
            let (format, operand) = value.written_integer_operand()?;
            Some(OldMachineTerm::machine_integer_cast(
                format,
                MachineIntegerType::UInt64,
                operand.written_predicate_operand().into_owned(),
            ))
        }
        ProgramValue::Int128(_)
        | ProgramValue::UInt128(_)
        | ProgramValue::Void
        | ProgramValue::Pointer(_)
        | ProgramValue::Parameter(_)
        | ProgramValue::Float32(_)
        | ProgramValue::Float64(_) => None,
    }
}

#[cfg(test)]
mod integer_budget_tests;

#[cfg(test)]
mod lowering_head_origin_tests;

#[cfg(test)]
mod spec_pointer_subtraction_tests;

#[cfg(test)]
mod no_value_path_tests;

#[cfg(test)]
mod integer_capture_condition_tests;

#[cfg(test)]
mod wide_scalar_conversion_tests;

#[cfg(test)]
mod integer_truncation_tests;

#[cfg(test)]
mod compound_conditional_tests;

#[cfg(test)]
mod binding_tests;
#[cfg(test)]
mod identity_cast_tests;
#[cfg(test)]
mod narrowing_cast_tests;
#[cfg(test)]
mod signedness_cast_tests;
#[cfg(test)]
mod widening_cast_tests;

#[cfg(test)]
mod resource_call_type_tests;

#[cfg(test)]
mod pointer_integer_observation_tests {
    use super::*;

    #[test]
    fn integer_specifications_observe_bits_without_a_pointer_record() {
        let context = PureFactContext::new();
        let pointer = Pointer::new(
            Address::symbolic(Variable(994_001)),
            ProgramType::Int32Pointer,
        );
        let word = crate::kernel::eval::cast_program_value_to_type(
            ProgramValue::Pointer(pointer),
            ProgramType::UInt64,
            crate::kernel::eval::IntegerConversion::Modular,
            &mut Vec::new(),
            &context,
        )
        .unwrap();
        assert!(crate::kernel::resource_arguments_proven_equal(
            &AlgebraicValue::Program(word.clone()),
            &AlgebraicValue::Program(word.numeric_value().clone()),
            &context,
        ));
        let state = ExecutionState::new().with_local("word", word.clone());
        for expression in [
            SpecExpression::value(word.clone()),
            SpecExpression::ProgramExpression(ProgramExpression::Variable("word".into())),
        ] {
            let paths = evaluate_spec_expression_paths_with_bindings(
                &state,
                &expression,
                &context,
                &BTreeMap::new(),
                &mut ExecutionBudget::new(),
            )
            .unwrap();
            assert_eq!(paths.len(), 1);
            assert_eq!(&paths[0].value.clone().into_native(), word.numeric_value());
            assert!(!matches!(
                paths[0].value.clone().into_native(),
                ProgramValue::PointerInteger(_)
            ));
        }
    }
}

#[cfg(test)]
mod pointer_coercion_tests;

#[cfg(test)]
mod arithmetic_domain_scaling_tests {
    use super::*;
    include!("../scaling_tests/kernel/spec/arithmetic_domains.rs");
    include!("../scaling_tests/kernel/spec/rust_shifts.rs");
    include!("../scaling_tests/kernel/spec/call_arguments.rs");
    include!("../scaling_tests/kernel/spec/guarded_definedness.rs");
    include!("../scaling_tests/kernel/spec/resource_count.rs");
}

#[cfg(test)]
mod assumed_arithmetic_domain_tests {
    use super::*;

    #[test]
    fn held_body_arithmetic_assumes_only_its_own_domain_and_preserves_the_value() {
        let inherited = ProofObligation::evaluation_domain(Proposition::condition_is(
            crate::kernel::StoredConditionTerm::constant(false),
            true,
        ));
        let evaluate = |assumptions: &PureFactContext| {
            apply_spec_arithmetic(
                crate::kernel::MachineBinaryOp::Multiply,
                crate::kernel::test_terms::int32_variable_value(994_020),
                crate::kernel::test_terms::int32_literal_value(4),
                ExecutionFacts::default(),
                vec![inherited.clone()],
                assumptions,
                apply_program_multiply,
            )
            .pop()
            .unwrap()
        };
        let checked = evaluate(&PureFactContext::new());
        let assumed = evaluate(&PureFactContext::new().assume_held_resource_domains());
        let entry = evaluate(&PureFactContext::new().assume_entry_clause_spans());
        assert!(entry.obligations.iter().all(|debt| !debt.is_assumable()));
        assert_eq!(checked.outcome, assumed.outcome);
        assert_eq!(checked.obligations.len(), 2);
        assert_eq!(assumed.obligations.len(), 2);
        assert!(!assumed.obligations[0].is_assumable());
        assert!(assumed.obligations[1].is_assumable());
        assert!(checked.obligations.iter().all(|debt| !debt.is_assumable()));
        for (checked, assumed) in checked.obligations.iter().zip(&assumed.obligations) {
            assert_eq!(checked.proposition(), assumed.proposition());
        }
    }
}

#[cfg(test)]
mod shared_fold_operand_tests {
    use super::*;
    use crate::kernel::{
        KernelTerm, KernelTermExport, KernelTermImport, KernelType, MachineBinaryOp,
        VerificationSession,
    };

    #[test]
    fn empty_fold_literal_checks_retain_shared_endpoints() {
        let _session = VerificationSession::enter();
        for (format, start, end, empty) in [
            (MachineIntegerType::Int32, 2, 1, true),
            (MachineIntegerType::Int32, 1, 2, false),
            (MachineIntegerType::UInt64, 2, 1, true),
            (MachineIntegerType::UInt64, 1, 2, false),
        ] {
            let endpoint = |value| {
                let literal = if format == MachineIntegerType::UInt64 {
                    OldMachineTerm::uint64_constant(value)
                } else {
                    OldMachineTerm::constant(value as u32)
                };
                let root = KernelTermImport::default().machine(MachineIntegerType::Int32, &literal);
                SharedIntegerRangeEndpoint::intern(OldMachineTerm::var(Variable(998000)))
                    .with_shared_operand(root)
                    .unwrap()
            };
            let (start, end) = (endpoint(start), endpoint(end));
            let index = if format == MachineIntegerType::UInt64 {
                IntegerRangeFoldIndex::UInt64 { start, end }
            } else {
                IntegerRangeFoldIndex::Int32 { start, end }
            };
            let exports = KernelTermExport::machine_export_count();
            assert_eq!(integer_range_fold_index_is_empty(&index.into()), empty);
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }

    #[test]
    fn fold_accumulator_scope_reads_both_stored_integer_comparison_operands() {
        let _session = VerificationSession::enter();
        let left = Variable(998003);
        let right = Variable(998004);
        let field = crate::kernel::IntegerComparisonOperator::LessThan.written(
            IntegerTerm::var(left).into(),
            IntegerTerm::var(right).into(),
        );
        let proposition = Proposition::condition_is(field.clone(), false);
        assert!(proposition_mentions_integer_variable(&proposition, left));
        assert!(proposition_mentions_integer_variable(&proposition, right));
        assert!(!proposition_mentions_integer_variable(
            &proposition,
            Variable(998005)
        ));
    }

    #[test]
    fn fold_scope_borrows_the_written_uint64_read_or_name() {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::UInt64;
        let kind = LoadKind::of_type(ProgramType::UInt64).unwrap();
        let accumulator = Variable(998006);
        let ordinary = Variable(998007);
        let point = ProgramPoint::starting_at(&SymbolicMemory::new()).for_exact_read();
        let plain = Address::null();
        let dependent = Address::new(
            AddressBase::PureFunctionApplication(SharedPureApplication::intern(
                "fold_read_address".into(),
                vec![PureFunctionArgument::Integer(
                    IntegerTerm::var(accumulator).into(),
                )],
            )),
            AddressOffset::constant(0),
        );
        let register = |address: &Address| {
            crate::kernel::eval::load_variable_for_exact_cell(&point, address, kind, 8)
        };
        let independent_name = register(&plain);
        let dependent_name = register(&dependent);
        let missing_name = Variable(crate::kernel::eval::LOAD_VARIABLE_RANGE.end - 1);
        assert!(crate::kernel::eval::registered_load_point_for_variable(&missing_name).is_none());
        let store = |root| StoredProgramValue::from(StoredMachineTerm::from_root(root).unwrap());
        let goal = |value| Proposition::Predicate {
            name: "fold_goal".into(),
            arguments: vec![Term::ProgramValue(value)],
        };
        for (name, expected) in [
            (ordinary, false),
            (independent_name, false),
            (dependent_name, true),
            (missing_name, true),
        ] {
            let root = KernelTerm::variable(KernelType::Program(ProgramType::UInt64), name);
            let value = store(root.clone());
            let exports = KernelTermExport::machine_export_count();
            assert_eq!(
                proposition_mentions_integer_variable(&goal(value.clone()), accumulator),
                expected
            );
            let view = value.machine_word(format).unwrap();
            assert_eq!(view.variable(), Some(&name));
            assert!(
                matches!(view, MachineOperandView::Shared(producer) if producer.id() == root.id())
            );
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert!(!value.retained().has_written_machine_output());
        }

        let root = KernelTerm::scalar_read_descriptor(format, &point, &plain, kind).unwrap();
        let value = store(root.clone());
        let exports = KernelTermExport::machine_export_count();
        // The structural read keeps the conservative answer even though the
        // registered name for its cell was answered by the address query.
        assert!(proposition_mentions_integer_variable(
            &goal(value.clone()),
            accumulator
        ));
        let (selected, cell, decoding) = value
            .machine_word(format)
            .unwrap()
            .written_read_parts()
            .unwrap();
        assert!(selected.written_read_key() == point.written_read_key());
        assert_eq!(cell, &plain);
        assert_eq!(decoding, kind);
        assert!(!root.has_cached_machine_leaf());
        assert_eq!(KernelTermExport::machine_export_count(), exports);

        let tagged = ProgramValue::UInt64(
            crate::kernel::RetainedUInt64::from_numeric_address_word(OldMachineTerm::var(
                dependent_name,
            ))
            .expect("written numeric address name"),
        )
        .complete_word(plain);
        assert!(proposition_mentions_integer_variable(
            &goal(tagged.into()),
            accumulator
        ));
    }

    #[test]
    fn shared_carrier_query_keeps_conservative_composite_answer() {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let variable = Variable(998001);
        let leaf = KernelTerm::variable(KernelType::Program(ProgramType::Int32), variable);
        let root = KernelTerm::machine_binary_shared(
            format,
            MachineBinaryOp::Add,
            [leaf.clone(), leaf.clone()],
        );
        let shared = SharedMachineIntegerTerm::from_shared(format, root).unwrap();
        assert!(!shared.has_boxed_operand());
        let exports = KernelTermExport::machine_export_count();
        assert!(integer_carrier_in_integer(
            &IntegerTerm::Machine(shared),
            Variable(998002)
        ));
        assert!(!integer_carrier_in_integer(
            &IntegerTerm::Machine(SharedMachineIntegerTerm::from_shared(format, leaf).unwrap()),
            Variable(998002)
        ));
        assert!(integer_carrier_in_integer(
            &IntegerTerm::Variable(variable),
            variable
        ));
        assert!(!integer_carrier_in_integer(
            &IntegerTerm::Variable(variable),
            Variable(998002)
        ));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    mod scaling_tests {
        use super::*;
        include!("../scaling_tests/kernel/spec/shared_fold_operand_tests.rs");
    }
}

#[cfg(test)]
mod conditional_tests;

#[cfg(test)]
mod execution_handoff_tests;

#[cfg(test)]
mod float_comparison_tests;

#[cfg(test)]
mod slice_application_tests;

#[cfg(test)]
mod slice_operation_tests;

#[cfg(test)]
mod pointer_with_address_tests;

#[cfg(test)]
mod mutex_held_tests;
