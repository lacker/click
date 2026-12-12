//! `close()` on an `Integer` fact whose atoms observe machine values.
//!
//! Selected-premise arithmetic reads linear `Integer` claims. A proof about `to_integer(i)`
//! usually also needs what the program knows about `i` itself: `i < n` for
//! two `uint64` values says `to_integer(i) < to_integer(n)`, and a `uint64`
//! is never negative. Those facts reach that arithmetic as the steps a proof would
//! write by hand: each connected machine order fact is carried to `Integer`
//! by `close()` (a comparison of observations is the native comparison),
//! and each unsigned value's observation gets its type range by `close()`.
//! Planning uses the original and carried facts, retaining only the bridges
//! the resulting proof needs. Expansion writes ordinary Integer law
//! applications, explicit range proofs, and `close()` observation identities;
//! legacy certificate routes remain for unmigrated forms. Planning is untrusted.

use super::wide_arithmetic::{
    Carrier, Relation, have, operation_identity, relate, relation_parts, to_integer, type_range,
};
use super::*;
#[cfg(test)]
use crate::kernel::binary_node;
use crate::kernel::{CompareRelation, OverflowOperation};
use crate::surface::checking::{IntegerRefutation, refute_integer_goal};

// Arithmetic subgoals reuse the outer memory search. Nested arithmetic
// scopes preserve that choice until the outermost bridge returns.
thread_local! {
    static ACTIVE_MACHINE_EQUALITY_BRIDGE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

pub(super) fn machine_equality_bridge_active() -> bool {
    ACTIVE_MACHINE_EQUALITY_BRIDGE.with(std::cell::Cell::get)
}

struct MachineEqualityBridgeScope {
    previous: bool,
}

impl MachineEqualityBridgeScope {
    fn enter() -> Self {
        Self {
            previous: ACTIVE_MACHINE_EQUALITY_BRIDGE.with(|active| active.replace(true)),
        }
    }
}

impl Drop for MachineEqualityBridgeScope {
    fn drop(&mut self) {
        ACTIVE_MACHINE_EQUALITY_BRIDGE.with(|active| active.set(self.previous));
    }
}

/// How many rewrites `close()`'s connected-equality chain takes before closing.
const REWRITE_DEPTH: usize = 3;

/// How many connected equalities the search offers, and how many checked
/// rewrites it tries in all. A large connected component fails promptly
/// instead of exploring every short chain of its equalities.
const REWRITE_EQUALITIES: usize = 64;
const REWRITE_ATTEMPTS: usize = 256;

/// How many rewritten goals the search decides as `close()` does, after the
/// cheap closers miss: the typed atomic closure, then `close()` unfolding and
/// computing what a rewrite exposes. Each such goal spends one unit.
const REWRITE_SOLVE_CLOSURES: usize = 8;

/// How many rewrites `close()`'s single-rewrite strategy tries, each followed
/// by `close()`: a goal that restates a fact through one equation.
const SINGLE_REWRITES: usize = 16;

/// How many connected constructor equations `close()` pairs.
const CONSTRUCTOR_EQUATIONS: usize = 16;

/// How many connected function facts `close()` reads a goal out of, and how
/// many leaves of one definition's conditional tree it splits down to.
const DEFINITION_FACTS: usize = 16;
const DEFINITION_LEAVES: usize = 16;
/// How many applications at a definition's ends `close()` follows into their
/// own definitions on the way to one end.
const DEFINITION_UNFOLDS: usize = 4;

/// The machine type an order fact compares.
#[derive(Clone, Copy, Eq, PartialEq)]
enum MachineOrder {
    Int32,
    Wide(Carrier),
    /// A 64-bit equality. The kernel's equality does not say whether its
    /// operands are signed, so its bridges are tried for `uint64` and then
    /// `int64`; the other type's application is refused.
    Equal64,
}

impl MachineOrder {
    fn of(proposition: &Proposition) -> Option<Self> {
        if let Some(carrier) = Carrier::of(proposition) {
            return Some(Self::Wide(carrier));
        }
        match proposition.machine_comparison_kind()? {
            (MachineIntegerType::Int32, relation, _) if relation != CompareRelation::Equal => {
                Some(Self::Int32)
            }
            (
                MachineIntegerType::Int32 | MachineIntegerType::UInt32,
                CompareRelation::Equal,
                true,
            ) => Some(Self::Int32),
            (MachineIntegerType::Int64, CompareRelation::Equal, true) => Some(Self::Equal64),
            _ => None,
        }
    }

    fn typed_literals(self, expression: &SyntaxTerm) -> SyntaxTerm {
        match self {
            Self::Int32 | Self::Equal64 => expression.clone(),
            Self::Wide(carrier) => carrier.typed_literals(expression),
        }
    }

    /// The type range of a value's observation, as Integer literals, for
    /// the types a carried order reads ranges of.
    fn range(self) -> Option<(String, String)> {
        let ty = match self {
            Self::Int32 => crate::kernel::MachineIntegerType::Int32,
            Self::Wide(carrier) => carrier.machine_type(),
            Self::Equal64 => return None,
        };
        let (minimum, maximum) = crate::kernel::machine_integer::range::range(ty);
        Some((minimum.to_string(), maximum.to_string()))
    }
}

/// One carried fact: how it is established and its source spelling.
struct Carried {
    establish: Establish,
    surface: SyntaxProposition,
}

enum Establish {
    /// A fixed sequence of steps.
    Steps(Vec<ProofStep>),
    /// The term-by-term observation of `left + right` or `left - right`:
    /// a signed operation once it is defined, which `close()` proves when it is
    /// not already a fact, and an unsigned one once it stays in range.
    Operation {
        operation: SyntaxTerm,
        left: SyntaxTerm,
        right: SyntaxTerm,
        subtract: bool,
        /// The operation's machine format.
        format: crate::kernel::MachineIntegerFormat,
    },
}

/// The format of the machine `+` or `-` whose observation an identity
/// `to_integer(a op b) == to_integer(a) op to_integer(b)` states.
fn observed_operation_format(
    identity: &Proposition,
) -> Option<crate::kernel::MachineIntegerFormat> {
    let Some((crate::kernel::IntegerComparisonOperator::Equal, [left, right], true)) =
        &identity.written_integer_comparison()
    else {
        return None;
    };
    [left, right].into_iter().find_map(|side| {
        crate::kernel::machine_integer::identity::additive_mathematical(side)
            .map(|(ty, _)| ty.format())
    })
}

#[cfg(test)]
thread_local! {
    static BRIDGE_ESTABLISHMENTS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    /// Rewritten goals a connected chain search decided as `close()` does.
    static CHAIN_SOLVE_DECISIONS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    /// Connected chain searches entered.
    static CHAIN_SEARCHES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    /// Checked rewrite steps a connected chain search applied.
    static CHAIN_REWRITE_STEPS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    /// Steps whose goal differed from the one the applicability scan predicted.
    static CHAIN_PREDICTION_MISSES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    /// The goals the steps reached, with the depth left after each.
    static CHAIN_EXPLORED: std::cell::RefCell<Vec<(search::RewriteGoalKey, usize)>> =
        const { std::cell::RefCell::new(Vec::new()) };
    /// Turns off the skip of a rewrite whose predicted goal was explored.
    static CHAIN_SEEN_SKIP_DISABLED: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

thread_local! {
    // A bridge may ask for this operation's definedness or no-wrap bound.
    // Proving that prerequisite can find the same operation among connected
    // machine facts. Re-entering its bridge cannot establish new evidence.
    static ACTIVE_OPERATION_BRIDGES: std::cell::RefCell<Vec<SyntaxTerm>> = const { std::cell::RefCell::new(Vec::new()) };
}

struct OperationBridgeScope;

impl OperationBridgeScope {
    fn enter(operation: &SyntaxTerm) -> Option<Self> {
        ACTIVE_OPERATION_BRIDGES.with(|active| {
            let mut active = active.borrow_mut();
            if active.contains(operation) {
                return None;
            }
            active.push(operation.clone());
            Some(Self)
        })
    }
}

impl Drop for OperationBridgeScope {
    fn drop(&mut self) {
        ACTIVE_OPERATION_BRIDGES.with(|active| {
            active.borrow_mut().pop();
        });
    }
}

/// The type range of the observation of `value`, a machine value of
/// `format`.
fn range_items(value: &SyntaxTerm, format: crate::kernel::MachineIntegerFormat) -> Vec<Carried> {
    let (minimum, maximum) = format.bounds();
    let (minimum, maximum) = (minimum.to_string(), maximum.to_string());
    [
        relate(
            integer_literal(&minimum),
            to_integer(value),
            Relation::LessEqual,
        ),
        relate(
            to_integer(value),
            integer_literal(&maximum),
            Relation::LessEqual,
        ),
    ]
    .into_iter()
    .map(|bound| Carried {
        establish: Establish::Steps(vec![have(bound.clone(), vec![type_range(bound.clone())])]),
        surface: bound,
    })
    .collect()
}

/// What `close()`'s connected-equality chain may still spend.
struct RewriteBudget {
    attempts: usize,
    solve_closures: usize,
    /// Whether a goal that one rewrite makes false by computation ends the
    /// search after one closer attempt. Each rewrite cites a fact, so that
    /// goal is equivalent to the original one in this context: only a
    /// contradiction in the context can close it.
    stops_at_refutation: bool,
}

/// How the rewrite search closes each goal it reaches.
#[derive(Clone, Copy)]
pub(in crate::surface::proof) enum RewriteClosers<'p> {
    /// Check the goal against the context, then try a bounded nested `close()`.
    Ambient,
    /// The early goal-local route: direct/typed closure and optional
    /// function unfolding, without restarting all of `close()` before arithmetic.
    GoalLocal { allow_function_unfold: bool },
    /// Try direct, typed atomic, and goal-local closure on the premises that
    /// `close()` selected, without restarting premise selection.
    Selected,
    /// Try a goal-local or atomic proof from the listed premises.
    Listed(&'p [(Proposition, SyntaxProposition)]),
    /// A replayable rewrite chain closes with the selected fact or direct
    /// computation once its rewrites have exposed it.
    ExactListed(&'p [(Proposition, SyntaxProposition)]),
}

/// Whether `kernel` is an equality the `rewrite` step can use.
fn is_rewrite_equality(kernel: &Proposition) -> bool {
    // Retained machine comparisons use exact Integer observations. They are
    // the same machine equalities this strategy already accepts, not a new
    // class of mathematical Integer rewrite candidates.
    if let Some((op, operands, truth)) = kernel.written_integer_comparison() {
        return truth
            && op == crate::kernel::IntegerComparisonOperator::Equal
            && crate::kernel::machine_integer::comparison::structural_integer_comparison_view(
                op,
                operands.each_ref(),
            )
            .is_some_and(|view| view.format.format().bits() <= 64);
    }
    if let Some((format, relation, truth)) = kernel.machine_comparison_kind() {
        return truth
            && relation == CompareRelation::Equal
            && matches!(
                format,
                MachineIntegerType::Int8
                    | MachineIntegerType::UInt8
                    | MachineIntegerType::Int16
                    | MachineIntegerType::UInt16
                    | MachineIntegerType::Int32
                    | MachineIntegerType::UInt32
                    | MachineIntegerType::Int64
            );
    }
    matches!(kernel, Proposition::ConditionIs(field, true) if field.is_pointer_equality())
        || matches!(
            kernel,
            Proposition::Equal(Term::Algebraic(_), Term::Algebraic(_))
        )
}

/// An equality in both directions, each with its kernel form.
fn oriented_forms(
    kernel: Proposition,
    surface: SyntaxProposition,
) -> Vec<(Proposition, SyntaxProposition)> {
    // Arithmetic operands need an explicit observation when reparsed under
    // Integer arithmetic. Ordinary equalities retain their source spelling.
    let machine_arithmetic = crate::kernel::machine_integer::representation::is_ring_operation;
    let arithmetic = |mut operand: &SyntaxTerm| {
        loop {
            match operand {
                SyntaxTerm::Old(inner)
                | SyntaxTerm::At {
                    expression: inner, ..
                } => operand = inner,
                SyntaxTerm::Add(..)
                | SyntaxTerm::Subtract(..)
                | SyntaxTerm::Multiply(..)
                | SyntaxTerm::Negate(_) => return true,
                SyntaxTerm::ProgramExpression(
                    ProgramExpression::Add(..)
                    | ProgramExpression::Subtract(..)
                    | ProgramExpression::Multiply(..),
                ) => return true,
                SyntaxTerm::ProgramExpression(ProgramExpression::Value(value)) => {
                    return value
                        .retained()
                        .numeric_value()
                        .value()
                        .written_machine()
                        .is_some_and(|(_, word)| machine_arithmetic(word.written_input_view()));
                }
                _ => return false,
            }
        }
    };
    let mut written = &surface;
    while let SyntaxProposition::At { proposition, .. } | SyntaxProposition::Not(proposition) =
        written
    {
        written = proposition;
    }
    let surface = if matches!(written,
        SyntaxProposition::Comparison { left, right, .. } if arithmetic(left) || arithmetic(right))
    {
        super::smart_closures::observed_native_surface_comparison(&kernel, &surface)
    } else {
        surface
    };
    let reverse = crate::kernel::proof::equality_rewrite::reverse_equality(&kernel).zip(
        super::fixed_state_proofs::reverse_surface_equality(&surface),
    );
    // A null-pointer source would not replay (a round-trip gap on the
    // pointer list); see `rewrite_source_is_null_pointer`.
    std::iter::once((kernel, surface))
        .chain(reverse)
        .filter(|(kernel, _)| {
            !crate::kernel::proof::equality_rewrite::rewrite_source_is_null_pointer(kernel)
        })
        .collect()
}

/// Preserve a native equality's carrier without turning it into an Integer
/// observation. This also makes arithmetic in a recorded source round-trip.
fn explicit_native_rewrite_equality(
    kernel: &Proposition,
    surface: &SyntaxProposition,
) -> Option<SyntaxProposition> {
    let (format, _, _) = kernel.machine_comparison_kind()?;
    fn cast(operand: &SyntaxTerm, format: crate::kernel::MachineIntegerType) -> SyntaxTerm {
        SyntaxTerm::CUnary {
            operand: Box::new(operand.clone()),
            op: CUnaryOp::Cast(CastShape::new(
                format.program_type(),
                crate::kernel::IntegerCastMode::CConversion,
            )),
        }
    }
    match surface {
        SyntaxProposition::Comparison {
            left,
            operator,
            right,
        } => Some(SyntaxProposition::Comparison {
            left: cast(left, format),
            operator: *operator,
            right: cast(right, format),
        }),
        SyntaxProposition::At {
            selector,
            proposition,
        } => Some(SyntaxProposition::At {
            selector: selector.clone(),
            proposition: Box::new(explicit_native_rewrite_equality(kernel, proposition)?),
        }),
        _ => None,
    }
}

/// `l == r` for an equality spelled `at(S, l) == at(S, r)` or `at(S, l == r)`.
fn unanchored_equality(surface: &SyntaxProposition) -> Option<SyntaxProposition> {
    match surface {
        SyntaxProposition::At { proposition, .. } => Some(proposition.as_ref().clone()),
        SyntaxProposition::Comparison {
            left:
                SyntaxTerm::At {
                    selector: left_selector,
                    expression: left,
                },
            operator,
            right:
                SyntaxTerm::At {
                    selector: right_selector,
                    expression: right,
                },
        } if left_selector == right_selector => Some(SyntaxProposition::Comparison {
            left: left.as_ref().clone(),
            operator: *operator,
            right: right.as_ref().clone(),
        }),
        _ => None,
    }
}

/// The two sides of an algebraic equality fact.
fn is_constructor(term: &crate::kernel::AlgebraicTerm) -> bool {
    matches!(
        term.node,
        crate::kernel::AlgebraicTermNode::Constructor { .. }
    )
}

/// An `Integer` literal, negative ones as a negation of their magnitude.
fn integer_literal(text: &str) -> SyntaxTerm {
    match text.strip_prefix('-') {
        Some(magnitude) => {
            SyntaxTerm::Negate(Box::new(SyntaxTerm::IntegerLiteral(magnitude.into())))
        }
        None => SyntaxTerm::IntegerLiteral(text.into()),
    }
}

/// The sums and differences observed by `to_integer(...)` in `expression`.
fn observed_operations(expression: &SyntaxTerm, found: &mut Vec<SyntaxTerm>) {
    if let SyntaxTerm::Call { name, arguments } = expression
        && name == "to_integer"
        && let [argument] = arguments.as_slice()
        && matches!(argument, SyntaxTerm::Add(..) | SyntaxTerm::Subtract(..))
        && !found.contains(argument)
    {
        found.push(argument.clone());
    }
    match expression {
        SyntaxTerm::Add(left, right)
        | SyntaxTerm::Subtract(left, right)
        | SyntaxTerm::Multiply(left, right) => {
            observed_operations(left, found);
            observed_operations(right, found);
        }
        SyntaxTerm::Negate(value) => observed_operations(value, found),
        SyntaxTerm::Call { arguments, .. } => {
            for argument in arguments {
                observed_operations(argument, found);
            }
        }
        _ => {}
    }
}

fn proposition_operations(proposition: &SyntaxProposition) -> Vec<SyntaxTerm> {
    let mut found = Vec::new();
    if let SyntaxProposition::Comparison { left, right, .. } = proposition {
        observed_operations(left, &mut found);
        observed_operations(right, &mut found);
    }
    found
}

impl<'a> Proof<'a> {
    /// The specification functions in scope for this proof.
    pub(in crate::surface::proof) fn spec_functions(&self) -> &'a ClickFunctionEnvironment {
        match self.context.as_ref() {
            ProofContext::Pure(context) => context.spec_definitions.functions,
            ProofContext::FixedState(context) => context.spec_definitions.functions,
            ProofContext::Execution(context) => context.spec_definitions.functions,
        }
    }
}

/// The proof `if`s `close()` writes through a definition, and their ends.
enum DefinitionPlan {
    Split {
        condition: SyntaxProposition,
        then_plan: Box<DefinitionPlan>,
        else_plan: Box<DefinitionPlan>,
    },
    /// An end, reached through `unfolds`: the applications of the ends
    /// followed into their definitions, each unfolded after the fact's own.
    End {
        unfolds: Vec<ClickFunctionApplication>,
        value: SyntaxTerm,
    },
}

/// What each end of a [`DefinitionPlan`] refutes: the fact `f(args) == k`,
/// by `f(args) != k` read from the definition with the goal false.
/// The goal a definition's conditions are compared with: as written, and
/// as lowered here.
struct DefinitionGoal<'g> {
    text: String,
    surface: &'g SyntaxProposition,
    kernel: &'g Proposition,
}

/// Whether two propositions are comparisons with the same operator, or
/// otherwise of the same kind: a lowered comparison is tried only then.
fn same_shape(left: &SyntaxProposition, right: &SyntaxProposition) -> bool {
    match (left, right) {
        (
            SyntaxProposition::Comparison { operator: left, .. },
            SyntaxProposition::Comparison {
                operator: right, ..
            },
        ) => left == right,
        _ => std::mem::discriminant(left) == std::mem::discriminant(right),
    }
}

struct DefinitionRefutation {
    application: ClickFunctionApplication,
    differs: SyntaxProposition,
    fact: SyntaxProposition,
}

/// An integer constant, or a `bool` one as `1` or `0`: a definition's end
/// and the value a fact gives its application.
fn definition_end_value(expression: &SyntaxTerm) -> Option<i128> {
    integer_literal_value(expression)
        .or_else(|| crate::surface::bool_literal_value(expression).map(i128::from))
}

/// A written literal is untyped where a raised one is a typed constant;
/// both name the same value.
fn integer_literal_value(expression: &SyntaxTerm) -> Option<i128> {
    match expression {
        SyntaxTerm::IntegerLiteral(text) => text.parse().ok(),
        SyntaxTerm::ProgramExpression(crate::kernel::ProgramExpression::Value(value)) => {
            value.machine_literal()?.to_i128()
        }
        _ => None,
    }
}

/// Whether either side of a written comparison is a sum or a difference.
fn writes_sum_or_difference(left: &SyntaxTerm, right: &SyntaxTerm) -> bool {
    [left, right]
        .into_iter()
        .any(|side| matches!(side, SyntaxTerm::Add(..) | SyntaxTerm::Subtract(..)))
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/surface/proof/selected_arithmetic.rs");
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn retained_machine_rewrite_candidates_keep_the_native_scope() {
        use crate::kernel::{IntegerTerm, KernelTerm, KernelType, SharedMachineIntegerTerm};
        let _session = crate::kernel::VerificationSession::enter();
        for format in [
            MachineIntegerType::Int8,
            MachineIntegerType::UInt8,
            MachineIntegerType::Int16,
            MachineIntegerType::UInt16,
            MachineIntegerType::Int32,
            MachineIntegerType::UInt32,
            MachineIntegerType::Int64,
            MachineIntegerType::UInt64,
            MachineIntegerType::Int128,
            MachineIntegerType::UInt128,
        ] {
            let side = |id| {
                IntegerTerm::Machine(
                    SharedMachineIntegerTerm::from_shared(
                        format,
                        KernelTerm::variable(
                            KernelType::Program(format.program_type()),
                            Variable(id),
                        ),
                    )
                    .unwrap(),
                )
                .into()
            };
            let equality =
                crate::kernel::IntegerComparisonOperator::Equal.written(side(995450), side(995451));
            assert_eq!(
                is_rewrite_equality(&Proposition::condition_is(equality.clone(), true)),
                format.format().bits() <= 64
            );
            assert!(!is_rewrite_equality(&Proposition::condition_is(
                equality, false
            )));
            assert!(!is_rewrite_equality(&Proposition::condition_is(
                crate::kernel::IntegerComparisonOperator::NotEqual
                    .written(side(995450), side(995451)),
                true
            )));
        }
        assert!(!is_rewrite_equality(&Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::Equal.written(
                IntegerTerm::Variable(Variable(995452)).into(),
                IntegerTerm::Variable(Variable(995453)).into()
            ),
            true
        )));
    }

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 2.7s in the parallel gate"]
    fn retained_shift_bounds_expand_and_replay_without_search() {
        for (premise, goal) in [
            ("(v >> 32) != 0u64", "4294967296u64 <= v"),
            ("(v >> 32) == 0u64", "v < 4294967296u64"),
            ("not ((v >> 32) != 0u64)", "v < 4294967296u64"),
        ] {
            let source = format!(
                r#"
theorem shift_bound(v: uint64) {{
    requires {premise};
    ensures {goal} by {{
        close();
    }}
}}
"#
            );
            crate::surface::verify_click_theorems(&source).unwrap();
            let line = source
                .lines()
                .position(|line| line.contains("close()"))
                .unwrap();
            let column = source.lines().nth(line).unwrap().find("close()").unwrap();
            let expanded =
                crate::surface::expand_c_tactic_source_at(&source, &[], line + 1, column + 1)
                    .unwrap();
            assert!(!expanded.contains("normalize("), "{expanded}");
            assert!(!expanded.contains("solve("), "{expanded}");
            assert!(!expanded.contains("operation_bound"), "{expanded}");
            without_implicit_solve(|| crate::surface::verify_click_theorems(&expanded)).unwrap();
            let missing = source.replace(&format!("    requires {premise};\n"), "");
            assert!(crate::surface::verify_click_theorems(&missing).is_err());
        }
    }

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.7s in the parallel gate"]
    fn listed_narrowed_length_equalities_expand_to_explicit_rewrites() {
        let source = r#"
import click::c::stdio;
theorem narrowed_length_result(n: uint64, result: int32) {
    requires stdio::padded_length(n, 3u64) == 3u64;
    requires result == (1u64 + stdio::padded_length(n, 3u64)) as int32;
    ensures result == 4 by {
        deduce(
            result == (1u64 + stdio::padded_length(n, 3u64)) as int32,
            stdio::padded_length(n, 3u64) == 3u64
        );
    }
}
"#;
        crate::surface::verify_click_theorems(source).unwrap();
        let line = source
            .lines()
            .position(|line| line.contains("deduce"))
            .unwrap();
        let column = source.lines().nth(line).unwrap().find("deduce").unwrap();
        let expanded =
            crate::surface::expand_c_tactic_source_at(source, &[], line + 1, column + 1).unwrap();
        assert!(expanded.contains("rewrite("), "{expanded}");
        without_implicit_solve(|| crate::surface::verify_click_theorems(&expanded)).unwrap();
        let missing = source
            .replace("    requires stdio::padded_length(n, 3u64) == 3u64;\n", "")
            .replace("            stdio::padded_length(n, 3u64) == 3u64;\n", "");
        assert!(crate::surface::verify_click_theorems(&missing).is_err());
    }

    fn check_listed_operation_identity(ty: &str, bound: &str, operation: &str) {
        let op = if operation.contains('+') { "+" } else { "-" };
        let source = format!(
            r#"
theorem identity(x: {ty}) {{
    requires {bound};
    ensures to_integer({operation}) == to_integer(x) {op} 1 by {{
        deduce({bound});
    }}
}}
"#
        );
        crate::surface::verify_click_theorems(&source).unwrap();
        let line = source
            .lines()
            .position(|line| line.contains("deduce"))
            .unwrap();
        let column = source.lines().nth(line).unwrap().find("deduce").unwrap();
        let expanded =
            crate::surface::expand_c_tactic_source_at(&source, &[], line + 1, column + 1).unwrap();
        assert!(!expanded.contains("normalize("), "{expanded}");
        assert!(expanded.contains("close();"), "{expanded}");
        without_implicit_solve(|| crate::surface::verify_click_theorems(&expanded)).unwrap();
        let omitted = source.replace(&format!("deduce({bound})"), "deduce()");
        assert!(
            crate::surface::verify_click_theorems(&omitted).is_err(),
            "an unlisted no-wrap bound must not be read: {omitted}"
        );
    }

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 1.1s in the parallel gate"]
    fn listed_premises_prove_signed_add_identity() {
        check_listed_operation_identity("int32", "x < 2147483647", "x + 1");
    }

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 1.1s in the parallel gate"]
    fn listed_premises_prove_signed_subtract_identity() {
        check_listed_operation_identity("int32", "x > -2147483648", "x - 1");
    }

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.9s in the parallel gate"]
    fn listed_premises_prove_unsigned_add_identity() {
        check_listed_operation_identity("uint64", "x < 18446744073709551615u64", "x + 1u64");
    }

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 1.0s in the parallel gate"]
    fn listed_premises_prove_unsigned_subtract_identity() {
        check_listed_operation_identity("uint64", "x > 0u64", "x - 1u64");
    }

    /// `close()` plans a product's in-range identity at a format other than
    /// `int32`. At `uint16` the lower bound `0 <= to_integer(a) *
    /// to_integer(b)` is no fact; it comes from the operands' type ranges by
    /// an explicit product-lower-bound library application. The expansion
    /// retains the identity separately and replays with no search.
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.8s in the parallel gate"]
    fn solve_plans_a_product_identity_from_its_operand_ranges() {
        let source = r#"
theorem product_identity(a: uint16, b: uint16) {
    requires to_integer(a) * to_integer(b) <= 65535;
    let r: uint16 = a * b;
    ensures to_integer(r) == to_integer(a) * to_integer(b) by {
        have to_integer(r) == to_integer(a) * to_integer(b) by close();
        close();
    }
}
"#;
        crate::surface::verify_click_theorems(source).unwrap();
        let line = source
            .lines()
            .position(|line| line.contains("by close()"))
            .unwrap();
        let column = source.lines().nth(line).unwrap().find("close()").unwrap();
        let expanded =
            crate::surface::expand_c_tactic_source_at(source, &[], line + 1, column + 1).unwrap();
        assert!(expanded.contains("::product_lower_bound("), "{expanded}");
        assert!(!expanded.contains("normalize("), "{expanded}");
        assert!(expanded.contains("close();"), "{expanded}");
        without_implicit_solve(|| crate::surface::verify_click_theorems(&expanded)).unwrap();
        // Without the upper bound the product may wrap; nothing gives it.
        let unbounded =
            source.replace("    requires to_integer(a) * to_integer(b) <= 65535;\n", "");
        assert!(crate::surface::verify_click_theorems(&unbounded).is_err());
    }

    /// `a <= b` and `a != b` give `a < b` by the Integer certificate's
    /// `less_than_from_not_equal` at `int64` and over `Integer`; before, only
    /// the `signed_int32` certificate had the step. The expansion replays
    /// with no search.
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 1.1s in the parallel gate"]
    fn solve_makes_a_bound_strict_by_a_disequality_at_every_format() {
        for ty in ["int64", "Integer"] {
            let source = format!(
                r#"
theorem strict(a: {ty}, b: {ty}) {{
    requires a <= b;
    requires a != b;
    ensures a < b by {{
        have a < b by close();
        close();
    }}
}}
"#
            );
            crate::surface::verify_click_theorems(&source).unwrap();
            let line = source
                .lines()
                .position(|line| line.contains("by close()"))
                .unwrap();
            let column = source.lines().nth(line).unwrap().find("close()").unwrap();
            let expanded =
                crate::surface::expand_c_tactic_source_at(&source, &[], line + 1, column + 1)
                    .unwrap();
            assert!(
                expanded.contains("click::integer::lt_of_le_of_ne"),
                "{ty}: {expanded}"
            );
            without_implicit_solve(|| crate::surface::verify_click_theorems(&expanded)).unwrap();
            let unequal = source.replace("    requires a != b;\n", "");
            assert!(
                crate::surface::verify_click_theorems(&unequal).is_err(),
                "{ty}: `a <= b` alone gives no strict bound"
            );
        }
    }

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.7s in the parallel gate"]
    fn solve_proves_an_equality_operation_identity_once() {
        // Each bound of the split equality is proved inside its own `have`,
        // which drops the identities proved there, so proving them per bound
        // would prove `to_integer(x + 1) == to_integer(x) + 1` twice.
        let source = r#"
theorem successor_identity(x: int32) {
    requires x < 2147483647;
    ensures to_integer(x + 1) == to_integer(x) + 1 by {
        have to_integer(x + 1) == to_integer(x) + 1 by close();
        close();
    }
}
"#;
        crate::surface::verify_click_theorems(source).unwrap();
        let line = source
            .lines()
            .position(|line| line.contains("by close()"))
            .unwrap();
        let column = source.lines().nth(line).unwrap().find("close()").unwrap();
        let expanded =
            crate::surface::expand_c_tactic_source_at(source, &[], line + 1, column + 1).unwrap();
        // The source's outer have and one generated identity proof.
        assert_eq!(
            expanded
                .matches("have to_integer((x + 1)) == (to_integer(x) + 1) by")
                .count(),
            2,
            "{expanded}"
        );
        crate::surface::verify_click_theorems(&expanded).unwrap();
    }

    /// `close()` reaches its simplification before splitting a plain 64-bit
    /// equality into its two bounds, each of which would run a nested search.
    #[test]
    fn selected_arithmetic_leaves_a_plain_64_bit_equality_to_general_solve() {
        let source = r#"spec enum Color { Red, Black, }
function color_bit(color: Color) -> int32 {
    match color { Color::Red => 0, Color::Black => 1, }
}
theorem low_bit_is_the_color_bit(bits: uint64, color: Color) {
    requires (bits & 1u64) == color_bit(color) as uint64;
    ensures (bits & 1u64) == color_bit(color) as uint64 by {
        have (bits & 1u64) == color_bit(color) as uint64 by close();
        close();
    }
}
"#;
        crate::surface::verify_click_theorems(source).unwrap();
        let line = source
            .lines()
            .position(|line| line.contains("by close()"))
            .unwrap();
        let column = source.lines().nth(line).unwrap().find("close()").unwrap();
        let expanded =
            crate::surface::expand_c_tactic_source_at(source, &[], line + 1, column + 1).unwrap();
        assert!(!expanded.contains("equal_from_bounds"), "{expanded}");
        crate::surface::verify_click_theorems(&expanded).unwrap();
    }

    #[test]
    fn native_function_equalities_keep_contradiction_proofs_complete() {
        crate::surface::verify_click_theorems(
            r#"spec enum Color { Red, Black, }
function color_black(color: Color) -> int32 {
    match color { Color::Red => 0, Color::Black => 1, }
}
theorem black_color_is_black(color: Color) {
    requires color_black(color) == 1;
    ensures color == Color::Black by {
        let ih = induct(color);
        match color {
            Color::Red => {
                have not(color_black(Color::Red) == 1);
                close();
            }
            Color::Black => { close(); }
        }
    }
}
"#,
        )
        .unwrap();
    }

    /// The connected-equality rewrite search is `close()`'s, so `close()` alone
    /// proves what used to need `close()`.
    #[test]
    fn solve_runs_the_connected_equality_rewrite_search() {
        crate::surface::verify_click_theorems(
            r#"spec enum Color { Red, Black, }
function color_black(color: Color) -> int32 {
    match color { Color::Red => 0, Color::Black => 1, }
}
theorem black_color_is_black(color: Color) {
    requires color_black(color) == 1;
    ensures color == Color::Black by {
        let ih = induct(color);
        match color {
            Color::Red => {
                have not(color_black(Color::Red) == 1) by close();
                close();
            }
            Color::Black => { close(); }
        }
    }
}
"#,
        )
        .unwrap();
    }

    #[test]
    fn native_rewrite_operands_survive_integer_source_expansion() {
        let used = OldMachineTerm::var(Variable(920_001));
        let capacity = OldMachineTerm::var(Variable(920_002));
        let slots = OldMachineTerm::var(Variable(920_003));
        let kernel = Proposition::condition_is(
            crate::surface::tests::raw_machine_comparison(
                MachineIntegerType::Int32,
                CompareRelation::Equal,
                &capacity,
                &binary_node!(Int32, Add, used, slots),
            ),
            true,
        );
        let name =
            |name: &str| SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name.into()));
        let surface = SyntaxProposition::Comparison {
            left: name("capacity"),
            operator: ComparisonOperator::Equal,
            right: SyntaxTerm::Add(Box::new(name("used")), Box::new(name("slots"))),
        };
        let forms = oriented_forms(kernel, surface);
        assert_eq!(forms.len(), 2);
        let rewrite =
            crate::surface::printing::format_partial_tactic_sequence(&[ProofTactic::Rewrite(
                forms[0].1.clone(),
            )]);
        let source = format!(
            r#"
            theorem zero_remainder(used: int32, capacity: int32, slots: int32) {{
                requires defined(used + slots);
                requires defined(slots - capacity);
                requires to_integer(capacity) == to_integer(used) + to_integer(slots);
                requires used == 0;
                ensures to_integer(slots - capacity) == 0 by {{
                    have to_integer(slots - capacity) == 0 by {{
                        {rewrite}
                        rewrite(used, 0);
                        close();
                    }}
                    close();
                }}
            }}
        "#
        );
        crate::surface::verify_click_theorems(&source).unwrap();
    }
}

// Discovery methods are deliberately not methods of Proof.

// Source spelling adapters for the kernel ProofSearch interface.
mod search;

#[cfg(test)]
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: definition refutation expansion and strict replay"]
fn definition_refutation_expands_with_branch_equations() {
    use crate::surface::{
        expand_c_claim_source_by_label, verify_c_sources, without_implicit_solve,
    };
    for source in [
        r#"
        function choose(x: int32, y: int32) -> int32 {
            if x == 0 { if y == 0 { 1 } else { 2 } } else { 0 }
        }
        theorem forced(x: int32, y: int32) {
            requires choose(x, y) == 1;
            ensures y == 0;
        }
        "#,
        r#"
        import click::list;
        theorem forced(v: int32, x: int32) {
            requires list::contains(List<int32>::Cons(v, List<int32>::Nil), x);
            ensures v == x;
        }
        "#,
    ] {
        let expanded = expand_c_claim_source_by_label(
            source,
            &[],
            &crate::surface::claim_labels::claim(source, &[], "ensures"),
        )
        .unwrap_or_else(|error| panic!("{}\n{source}", error.message()));
        assert!(expanded.contains("reveal("), "{expanded}");
        assert!(!expanded.contains("contradiction("), "{expanded}");
        assert!(!expanded.contains("normalize("), "{expanded}");
        assert!(!expanded.contains("solve("), "{expanded}");
        without_implicit_solve(|| verify_c_sources(&expanded, &[]))
            .unwrap_or_else(|error| panic!("{}\n{expanded}", error.message()));
    }
}
