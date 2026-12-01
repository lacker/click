use super::*;
use crate::kernel::MachineBinaryOp;
use crate::kernel::MachineIntegerType;
use crate::kernel::StoredConditionTerm;
use crate::kernel::binary_node;
use crate::kernel::binary_term;
use crate::kernel::{CompareRelation, OverflowOperation};
use crate::kernel::{MachineCastSpelling, OldMachineTerm};
use crate::kernel::{PureFactContext, Variable};
use crate::kernel::{constant_u32, int32_constant};

thread_local! {
    pub(super) static GRAPH_WORK: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

fn graph_work<R>(operation: impl FnOnce() -> R) -> (R, usize) {
    GRAPH_WORK.with(|work| work.set(0));
    let result = operation();
    (result, GRAPH_WORK.with(std::cell::Cell::get))
}

fn variable(id: u64) -> OldMachineTerm {
    OldMachineTerm::Variable(Variable(91_000 + id))
}

fn constant(value: i32) -> OldMachineTerm {
    OldMachineTerm::constant(value as u32)
}

fn plus(term: &OldMachineTerm, value: i32) -> OldMachineTerm {
    binary_node!(
        Int32,
        Add,
        Box::new(term.clone()),
        Box::new(constant(value))
    )
}

fn lt(a: &OldMachineTerm, b: &OldMachineTerm) -> crate::kernel::StoredConditionTerm {
    StoredConditionTerm::signed_less_than(a.clone(), b.clone())
}

fn le(a: &OldMachineTerm, b: &OldMachineTerm) -> crate::kernel::StoredConditionTerm {
    StoredConditionTerm::signed_less_equal(a.clone(), b.clone())
}

fn add_overflows(a: &OldMachineTerm, b: &OldMachineTerm) -> StoredConditionTerm {
    StoredConditionTerm::signed_add_overflows(a.clone(), b.clone())
}

fn graph(facts: &[(crate::kernel::StoredConditionTerm, bool)]) -> DifferenceGraph {
    let mut graph = DifferenceGraph::new();
    for (condition, value) in facts {
        graph.assume_stored_condition(condition, *value);
    }
    graph
}

#[test]
fn constant_bounds_decide_orders_and_overflow() {
    let i = variable(0);
    let graph = graph(&[(le(&constant(0), &i), true), (lt(&i, &constant(4)), true)]);
    assert_eq!(graph.decide_stored(&lt(&i, &constant(4))), Some(true));
    assert_eq!(graph.decide_stored(&lt(&i, &constant(0))), Some(false));
    assert_eq!(graph.decide_stored(&lt(&i, &constant(3))), None);
    // `i + 1` cannot overflow for `0 <= i < 4`.
    assert_eq!(
        graph.decide_stored(&add_overflows(&i, &constant(1))),
        Some(false)
    );
    assert_eq!(
        graph.decide_stored(&lt(&plus(&i, 1), &constant(5))),
        Some(true)
    );
}

#[test]
fn relations_between_values_decide_through_paths() {
    let (index, n, length) = (variable(0), variable(1), variable(2));
    let graph = graph(&[(lt(&index, &n), true), (le(&n, &length), true)]);
    assert_eq!(graph.decide_stored(&lt(&index, &length)), Some(true));
    assert_eq!(graph.decide_stored(&le(&length, &index)), Some(false));
    assert_eq!(graph.decide_stored(&lt(&n, &index)), Some(false));
    assert_eq!(graph.decide_stored(&lt(&length, &n)), Some(false));
    assert_eq!(graph.decide_stored(&lt(&n, &length)), None);
}

#[test]
fn a_false_fact_states_its_negation() {
    let (x, y) = (variable(0), variable(1));
    let graph = graph(&[(lt(&x, &y), false)]);
    assert_eq!(graph.decide_stored(&le(&y, &x)), Some(true));
}

#[test]
fn a_sum_is_linked_only_when_it_cannot_wrap() {
    let x = variable(0);
    let max = constant(i32::MAX);
    // Unbounded `x`: `x + 1` may wrap, so it says nothing about `x`.
    let unbounded = graph(&[(lt(&plus(&x, 1), &constant(10)), true)]);
    assert_eq!(unbounded.decide_stored(&lt(&x, &constant(9))), None);
    assert_eq!(
        unbounded.decide_stored(&add_overflows(&x, &constant(1))),
        None
    );
    // Bounded below `INT_MAX`: the sum is exact, and its bound reaches `x`.
    let bounded = graph(&[
        (lt(&x, &max), true),
        (lt(&plus(&x, 1), &constant(10)), true),
    ]);
    assert_eq!(bounded.decide_stored(&lt(&x, &constant(9))), Some(true));
    // A bound that arrives after the sum still links it.
    let late = graph(&[
        (lt(&plus(&x, 1), &constant(10)), true),
        (lt(&x, &max), true),
    ]);
    assert_eq!(late.decide_stored(&lt(&x, &constant(9))), Some(true));
}

/// Only the absence of overflow is answered: a certain overflow stays
/// open, because proof terms that are not C read an undecided overflow as
/// a value (`DifferenceGraph::decide_overflow`).
#[test]
fn overflow_is_decided_at_the_edges_of_the_range() {
    let x = variable(0);
    let near_max = graph(&[(le(&constant(i32::MAX - 1), &x), true)]);
    assert_eq!(
        near_max.decide_stored(&add_overflows(&x, &constant(2))),
        None
    );
    assert_eq!(
        near_max.decide_stored(&add_overflows(&x, &constant(1))),
        None
    );
    let below = graph(&[(le(&x, &constant(i32::MAX - 1)), true)]);
    assert_eq!(
        below.decide_stored(&add_overflows(&x, &constant(1))),
        Some(false)
    );
}

#[test]
fn unsigned_conversion_keeps_a_nonnegative_value() {
    let i = variable(0);
    let wide = OldMachineTerm::legacy_cast(MachineCastSpelling::UInt64From32, Box::new(i.clone()));
    let length = variable(1);
    let below = OldConditionTerm::Compare {
        format: MachineIntegerType::UInt64,
        relation: CompareRelation::LessThan,
        left: Box::new(wide),
        right: Box::new(length.clone()),
    };
    let graph = graph(&[(le(&constant(0), &i), true), (below.into(), true)]);
    let length_positive = OldConditionTerm::Compare {
        format: MachineIntegerType::UInt64,
        relation: CompareRelation::LessThan,
        left: Box::new(OldMachineTerm::uint64_constant(0)),
        right: Box::new(length),
    };
    assert_eq!(graph.decide(&length_positive), Some(true));
}

#[test]
fn contradictions_are_detected_and_decide_no_order() {
    let (x, y) = (variable(0), variable(1));
    let cycle = graph(&[(lt(&x, &y), true), (lt(&y, &x), true)]);
    assert!(cycle.is_contradictory());
    assert_eq!(cycle.decide_stored(&lt(&x, &y)), None);
    let bounds = graph(&[(lt(&x, &constant(3)), true), (lt(&constant(5), &x), true)]);
    assert!(bounds.is_contradictory());
}

#[test]
fn a_clone_is_a_branch() {
    let (x, y) = (variable(0), variable(1));
    let trunk = graph(&[(lt(&x, &y), true)]);
    let mut branch = trunk.clone();
    branch.assume_stored_condition(&lt(&y, &constant(0)), true);
    assert_eq!(branch.decide_stored(&lt(&x, &constant(-1))), Some(true));
    assert_eq!(trunk.decide_stored(&lt(&x, &constant(-1))), None);
}

/// Generated fact sets over three variables bounded to [-4, 4], two constant
/// offsets of them, and constants, against every model: whatever the graph
/// decides holds in every model of the facts, and an order between two pool
/// terms that every model agrees on is decided (difference logic is
/// complete for these facts). The general decision, where it also answers,
/// agrees.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.4s in the parallel gate"]
fn decisions_hold_in_every_model_and_are_complete() {
    let variables = (0..3).map(variable).collect::<Vec<_>>();
    let mut pool = variables.clone();
    pool.push(plus(&variables[0], 1));
    pool.push(plus(&variables[1], -2));
    pool.extend([-2, 0, 3].map(constant));
    let value = |term: &OldMachineTerm, model: &[i128]| -> i128 {
        match term {
            int32_constant!(value) => i128::from(constant_u32(*value) as i32),
            binary_term!(Int32, Add, base, offset) => {
                let base = variables.iter().position(|v| v == base.as_ref()).unwrap();
                let int32_constant!(offset) = offset.as_ref() else {
                    unreachable!()
                };
                model[base] + i128::from(constant_u32(*offset) as i32)
            }
            _ => model[variables.iter().position(|v| v == term).unwrap()],
        }
    };
    let holds = |condition: &crate::kernel::StoredConditionTerm, model: &[i128]| -> bool {
        // The constructors fold a comparison of two constants.
        if let Some(value) = condition.producer_view().constant() {
            return value;
        }
        let [(_, ref lower, ref upper, strict)] = condition_orders(condition.old_form(), true)[..]
        else {
            unreachable!("{condition:?}")
        };
        let (lower, upper) = (value(lower, model), value(upper, model));
        if strict {
            lower < upper
        } else {
            lower <= upper
        }
    };
    let models = (0..9i128.pow(3))
        .map(|index| {
            (0..3)
                .map(|place| (index / 9i128.pow(place)) % 9 - 4)
                .collect::<Vec<_>>()
        })
        .collect::<Vec<_>>();
    let mut state = 0x9e37_79b9_7f4a_7c15u64;
    let mut next = |bound: usize| {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        (state % bound as u64) as usize
    };
    let (mut decided, mut compared) = (0, 0);
    for _ in 0..40 {
        let mut facts = variables
            .iter()
            .flat_map(|v| [(le(&constant(-4), v), true), (le(v, &constant(4)), true)])
            .collect::<Vec<_>>();
        for _ in 0..(1 + next(4)) {
            let (a, b) = (&pool[next(pool.len())], &pool[next(pool.len())]);
            let condition = if next(2) == 0 { lt(a, b) } else { le(a, b) };
            facts.push((condition, next(3) != 0));
        }
        let graph = graph(&facts);
        let mut context = PureFactContext::new();
        for (condition, value) in &facts {
            context = context.assume_condition_field(condition.clone(), *value);
        }
        let satisfying = models
            .iter()
            .filter(|model| {
                facts
                    .iter()
                    .all(|(fact, value)| holds(fact, model) == *value)
            })
            .collect::<Vec<_>>();
        if satisfying.is_empty() {
            continue;
        }
        assert!(
            !graph.is_contradictory(),
            "satisfiable facts reported contradictory: {facts:?}"
        );
        for a in &pool {
            for b in &pool {
                for query in [lt(a, b), le(a, b)] {
                    let truths = satisfying
                        .iter()
                        .map(|model| holds(&query, model))
                        .collect::<std::collections::BTreeSet<_>>();
                    let entailed = (truths.len() == 1).then(|| truths.contains(&true));
                    let answer = graph.decide_stored(&query);
                    assert!(
                        answer.is_none() || answer == entailed,
                        "{query:?} decided {answer:?} but the models say {entailed:?} under {facts:?}"
                    );
                    assert_eq!(
                        answer, entailed,
                        "{query:?} is entailed but undecided under {facts:?}"
                    );
                    if let (Some(answer), Some(general)) = (
                        answer,
                        context.decide_boolean_operand(query.producer_view()),
                    ) {
                        assert_eq!(answer, general, "{query:?} under {facts:?}");
                        compared += 1;
                    }
                    decided += usize::from(answer.is_some());
                }
            }
        }
    }
    assert!(
        decided > 0 && compared > 0,
        "the generated cases should decide something"
    );
}

/// A fact context's graph follows its facts: what it assumes extends the
/// graph, and a context restricted to some facts answers from those alone.
#[test]
fn a_context_graph_follows_its_facts() {
    let (i, n) = (variable(0), variable(1));
    let below = (lt(&i, &n), true);
    let bounded = (le(&n, &constant(10)), true);
    let context = PureFactContext::new()
        .assume_condition_field(below.0.clone(), below.1)
        .assume_condition_field(bounded.0.clone(), bounded.1);
    let query = lt(&i, &constant(10));
    assert_eq!(
        context.difference_decision(query.old_form(), &[]),
        Some(true)
    );
    // A path's facts not yet in the context are read on top of it.
    let unconstrained = PureFactContext::new().assume_condition_field(below.0.clone(), below.1);
    assert_eq!(
        unconstrained.difference_decision(query.old_form(), &[]),
        None
    );
    assert_eq!(
        unconstrained.difference_decision(
            query.old_form(),
            &[(bounded.0.old_form().clone(), bounded.1)]
        ),
        Some(true)
    );
    let restricted = context.restricted_to_stored_facts(&[bounded], &[]);
    assert_eq!(restricted.difference_decision(query.old_form(), &[]), None);
    assert_eq!(
        restricted.difference_decision(le(&n, &constant(10)).old_form(), &[]),
        Some(true)
    );
}

/// Generated facts over three variables whose values sit at the ends of the
/// int32 range and around zero: orders between pool terms and
/// disequalities with constants. Every overflow, division and equality
/// question about compound terms (`x - y`, `0 - x`, `x + 1`, ...) the graph
/// answers holds in every model, with the terms read as wrapping int32
/// arithmetic.
///
/// The gate checks the first 50 generated fact sets, about 100,000 graph
/// decisions; `arithmetic_decisions_hold_in_every_model_over_every_case`
/// checks all 200 in nightly (1.7 s in the parallel gate, nearly all of it
/// in the decisions themselves).
#[test]
fn arithmetic_decisions_hold_in_every_model() {
    check_arithmetic_decisions_in_every_model(50);
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.7s in the parallel gate"]
fn arithmetic_decisions_hold_in_every_model_over_every_case() {
    check_arithmetic_decisions_in_every_model(200);
}

fn check_arithmetic_decisions_in_every_model(cases: usize) {
    fn value(term: &OldMachineTerm, variables: &[OldMachineTerm], model: &[i32]) -> i32 {
        match term {
            int32_constant!(value) => constant_u32(*value) as i32,
            binary_term!(Int32, Add, a, b) => {
                value(a, variables, model).wrapping_add(value(b, variables, model))
            }
            binary_term!(Int32, Subtract, a, b) => {
                value(a, variables, model).wrapping_sub(value(b, variables, model))
            }
            binary_term!(Int32, Multiply, a, b) => {
                value(a, variables, model).wrapping_mul(value(b, variables, model))
            }
            binary_term!(Int32, BitwiseXor, a, b) => {
                value(a, variables, model) ^ value(b, variables, model)
            }
            // The pool divides only by constants other than 0 and -1.
            binary_term!(Int32, Remainder, a, b) => {
                value(a, variables, model) % value(b, variables, model)
            }
            _ => model[variables.iter().position(|v| v == term).unwrap()],
        }
    }
    let values = [i32::MIN, i32::MIN + 1, -1, 0, 1, i32::MAX - 1, i32::MAX];
    let variables = (0..3).map(variable).collect::<Vec<_>>();
    let boxed = |term: &OldMachineTerm| Box::new(term.clone());
    let mut pool = variables.clone();
    pool.push(plus(&variables[0], 1));
    pool.push(binary_node!(
        Int32,
        Subtract,
        boxed(&variables[1]),
        boxed(&constant(1))
    ));
    pool.push(binary_node!(
        Int32,
        Subtract,
        boxed(&constant(0)),
        boxed(&variables[2])
    ));
    pool.push(binary_node!(
        Int32,
        Subtract,
        boxed(&variables[0]),
        boxed(&variables[1])
    ));
    pool.push(binary_node!(
        Int32,
        Add,
        boxed(&variables[1]),
        boxed(&variables[2])
    ));
    pool.push(binary_node!(
        Int32,
        Multiply,
        boxed(&variables[0]),
        boxed(&constant(2))
    ));
    // A sign-bit flip moves a value of known sign by half the modulus.
    pool.push(binary_node!(
        Int32,
        BitwiseXor,
        boxed(&constant(i32::MIN)),
        boxed(&variables[1]),
    ));
    pool.push(binary_node!(
        Int32,
        BitwiseXor,
        boxed(&variables[2]),
        boxed(&constant(i32::MIN)),
    ));
    pool.push(binary_node!(
        Int32,
        Remainder,
        boxed(&variables[0]),
        boxed(&constant(2))
    ));
    pool.push(binary_node!(
        Int32,
        Remainder,
        boxed(&variables[1]),
        boxed(&constant(-3))
    ));
    let constants = [i32::MIN, -1, 0, 1, i32::MAX].map(constant);
    use crate::kernel::MachineOperandView as V;
    fn overflows(operation: OverflowOperation, a: i32, b: i32) -> bool {
        match operation {
            OverflowOperation::Add => a.overflowing_add(b).1,
            OverflowOperation::Subtract => a.overflowing_sub(b).1,
            OverflowOperation::Divide => a == i32::MIN && b == -1,
            OverflowOperation::Multiply => a.overflowing_mul(b).1,
            OverflowOperation::ShiftLeft => {
                (0..32).contains(&b) && a >= 0 && (i64::from(a) << b) > i64::from(i32::MAX)
            }
        }
    }
    let holds = |condition: &crate::kernel::StoredConditionTerm, model: &[i32]| -> bool {
        let v = |term: &OldMachineTerm| value(term, &variables, model);
        if let Some(value) = condition.producer_view().constant() {
            return value;
        }
        if let Some((format, operation, operands)) = condition.producer_view().overflow() {
            assert_eq!(format, MachineIntegerType::Int32);
            let [a, b] = operands.map(|operand| v(operand.written_predicate_operand().as_ref()));
            return overflows(operation, a, b);
        }
        match condition.old_form() {
            OldConditionTerm::Compare {
                format: MachineIntegerType::Int32,
                relation: CompareRelation::LessThan,
                left: a,
                right: b,
            } => v(a) < v(b),
            OldConditionTerm::Compare {
                format: MachineIntegerType::Int32,
                relation: CompareRelation::LessEqual,
                left: a,
                right: b,
            } => v(a) <= v(b),
            OldConditionTerm::Compare {
                format: MachineIntegerType::Int32,
                relation: CompareRelation::Equal,
                left: a,
                right: b,
            } => v(a) == v(b),
            OldConditionTerm::Compare {
                format: MachineIntegerType::UInt32,
                relation: CompareRelation::LessThan,
                left: a,
                right: b,
            } => (v(a) as u32) < (v(b) as u32),
            OldConditionTerm::Compare {
                format: MachineIntegerType::UInt32,
                relation: CompareRelation::LessEqual,
                left: a,
                right: b,
            } => (v(a) as u32) <= (v(b) as u32),
            other => unreachable!("{other:?}"),
        }
    };
    // `holds` for a two-operand query whose operands have the values `a`
    // and `b`.
    let holds_between = |condition: &OldConditionTerm, a: i32, b: i32| -> bool {
        match condition {
            OldConditionTerm::Compare {
                format: MachineIntegerType::Int32,
                relation: CompareRelation::LessThan,
                ..
            } => a < b,
            OldConditionTerm::Compare {
                format: MachineIntegerType::Int32,
                relation: CompareRelation::Equal,
                ..
            } => a == b,
            OldConditionTerm::Compare {
                format: MachineIntegerType::UInt32,
                relation: CompareRelation::LessThan,
                ..
            } => (a as u32) < (b as u32),
            other => unreachable!("{other:?}"),
        }
    };
    let models = (0..values.len().pow(3))
        .map(|index| {
            (0..3)
                .map(|place| values[(index / values.len().pow(place)) % values.len()])
                .collect::<Vec<_>>()
        })
        .collect::<Vec<_>>();
    let mut state = 0x2545_f491_4f6c_dd1du64;
    let mut next = |bound: usize| {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        (state % bound as u64) as usize
    };
    let mut decided = 0;
    for _ in 0..cases {
        let mut facts = Vec::new();
        for _ in 0..(1 + next(4)) {
            let a = &pool[next(pool.len())];
            let fact = match next(6) {
                0 => lt(a, &constants[next(constants.len())]),
                1 => le(&constants[next(constants.len())], a),
                2 => StoredConditionTerm::int32_equal(
                    variables[next(3)].clone(),
                    constants[next(5)].clone(),
                ),
                // A `uint32` order between pool terms or against a constant.
                3 => StoredConditionTerm::unsigned_less_than(
                    a.clone(),
                    pool[next(pool.len())].clone(),
                ),
                4 => StoredConditionTerm::unsigned_less_equal(
                    constants[next(constants.len())].clone(),
                    a.clone(),
                ),
                _ => StoredConditionTerm::written_overflow(
                    MachineIntegerType::Int32,
                    OverflowOperation::Add,
                    [V::Old(a), V::Old(&pool[next(pool.len())])],
                ),
            };
            facts.push((fact, next(3) != 0));
        }
        let graph = graph(&facts);
        let satisfying = models
            .iter()
            .filter(|model| {
                facts
                    .iter()
                    .all(|(fact, value)| holds(fact, model) == *value)
            })
            .collect::<Vec<_>>();
        if satisfying.is_empty() {
            continue;
        }
        assert!(
            !graph.is_contradictory(),
            "satisfiable facts reported contradictory: {facts:?}"
        );
        let operands = pool.iter().chain(&constants).collect::<Vec<_>>();
        // Each operand's value in each satisfying model, computed once: a
        // query compares two operands, so `holds` on the query is the same
        // comparison of these two values.
        let operand_values = satisfying
            .iter()
            .map(|model| {
                operands
                    .iter()
                    .map(|operand| value(operand, &variables, model))
                    .collect::<Vec<_>>()
            })
            .collect::<Vec<_>>();
        for (a_index, a) in operands.iter().enumerate() {
            for (b_index, b) in operands.iter().enumerate() {
                for operation in [
                    OverflowOperation::Add,
                    OverflowOperation::Subtract,
                    OverflowOperation::Divide,
                    OverflowOperation::Multiply,
                    OverflowOperation::ShiftLeft,
                ] {
                    let Some(answer) = graph.decide_overflow_operands(
                        MachineIntegerType::Int32,
                        operation,
                        [V::Old(a), V::Old(b)],
                    ) else {
                        continue;
                    };
                    decided += 1;
                    assert!(
                        operand_values.iter().all(|values| overflows(
                            operation,
                            values[a_index],
                            values[b_index],
                        ) == answer),
                        "{operation:?} on {a:?}, {b:?} decided {answer} but a model disagrees under {facts:?}",
                    );
                }
                let (a, b) = (boxed(a), boxed(b));
                for query in [
                    OldConditionTerm::Compare {
                        format: MachineIntegerType::Int32,
                        relation: CompareRelation::Equal,
                        left: a.clone(),
                        right: b.clone(),
                    },
                    OldConditionTerm::Compare {
                        format: MachineIntegerType::Int32,
                        relation: CompareRelation::LessThan,
                        left: a.clone(),
                        right: b.clone(),
                    },
                    OldConditionTerm::Compare {
                        format: MachineIntegerType::UInt32,
                        relation: CompareRelation::LessThan,
                        left: a.clone(),
                        right: b.clone(),
                    },
                ] {
                    let Some(answer) = graph.decide(&query) else {
                        continue;
                    };
                    decided += 1;
                    assert!(
                        operand_values.iter().all(|values| holds_between(
                            &query,
                            values[a_index],
                            values[b_index]
                        ) == answer),
                        "{query:?} decided {answer} but a model disagrees under {facts:?}"
                    );
                }
            }
        }
    }
    assert!(decided > 0, "the generated cases should decide something");
}

/// A disequality at an interval's end moves the end: `x != INT_MIN` rules
/// out `0 - x` and `x / y` overflowing, and `y != -1` rules out the
/// division's.
#[test]
fn a_disequality_at_a_range_end_tightens_it() {
    let (x, y) = (variable(0), variable(1));
    let divide = StoredConditionTerm::signed_divide_overflows(x.clone(), y.clone());
    let negate = StoredConditionTerm::signed_subtract_overflows(constant(0), x.clone());
    assert_eq!(graph(&[]).decide_stored(&divide), None);
    let not_min = graph(&[(
        StoredConditionTerm::int32_equal(x.clone(), constant(i32::MIN)),
        false,
    )]);
    assert_eq!(not_min.decide_stored(&negate), Some(false));
    assert_eq!(not_min.decide_stored(&divide), Some(false));
    let not_minus_one = graph(&[(
        StoredConditionTerm::int32_equal(y.clone(), constant(-1)),
        false,
    )]);
    assert_eq!(not_minus_one.decide_stored(&divide), Some(false));
    assert_eq!(
        not_minus_one.decide_stored(&StoredConditionTerm::int32_equal(y.clone(), constant(-1))),
        Some(false)
    );
    // An exclusion recorded inside the interval takes effect once a bound
    // reaches it.
    let later = graph(&[
        (
            StoredConditionTerm::int32_equal(x.clone(), constant(3)),
            false,
        ),
        (le(&constant(3), &x), true),
    ]);
    assert_eq!(later.decide_stored(&lt(&constant(3), &x)), Some(true));
    let pinned = graph(&[
        (le(&constant(3), &x), true),
        (le(&x, &constant(3)), true),
        (
            StoredConditionTerm::int32_equal(x.clone(), constant(3)),
            false,
        ),
    ]);
    assert!(pinned.is_contradictory());
    // A dead path answers only that an overflow is absent.
    assert_eq!(pinned.decide_stored(&divide), Some(false));
    assert_eq!(pinned.decide_stored(&lt(&x, &y)), None);
}

#[test]
fn tightening_bounds_skips_exclusion_runs_in_each_fork() {
    let x = variable(0);
    let mut samples = Vec::new();
    for size in [4, 16, 64, 256] {
        let mut parent = DifferenceGraph::new();
        for value in -size..=size {
            parent.assume_stored_condition(
                &StoredConditionTerm::int32_equal(x.clone(), constant(value)),
                false,
            );
        }
        let mut below = parent.clone();
        let (_, below_work) =
            graph_work(|| below.assume_stored_condition(&lt(&x, &constant(0)), true));
        assert_eq!(
            below.decide_stored(&le(&x, &constant(-size - 1))),
            Some(true)
        );

        let mut above = parent.clone();
        let (_, above_work) =
            graph_work(|| above.assume_stored_condition(&le(&constant(0), &x), true));
        assert_eq!(
            above.decide_stored(&le(&constant(size + 1), &x)),
            Some(true)
        );
        assert_eq!(above.decide_stored(&lt(&x, &constant(0))), Some(false));
        assert_eq!(parent.decide_stored(&lt(&x, &constant(0))), None);
        samples.push((below_work, above_work));

        let mut exhausted = below.clone();
        exhausted.assume_stored_condition(&le(&constant(-size), &x), true);
        assert!(exhausted.is_contradictory());
        assert!(!below.is_contradictory());
    }
    assert!(
        samples.iter().all(|work| *work == samples[0]),
        "tightening grew with the length of the excluded run: {samples:?}"
    );
}

/// A compound term a fact mentions gets a node of its own; its operands'
/// bounds still bound it. Here `y - x` is named by `0 <= (y - x) - 1`
/// before the question, and `x < y`, `0 <= x` keep `(y - x) - 1` from
/// overflowing.
#[test]
fn a_named_compound_term_keeps_its_operands_bounds() {
    let (x, y) = (variable(0), variable(1));
    let boxed = |term: &OldMachineTerm| Box::new(term.clone());
    let difference = binary_node!(Int32, Subtract, boxed(&y), boxed(&x));
    let less_one = binary_node!(Int32, Subtract, boxed(&difference), boxed(&constant(1)));
    let graph = graph(&[
        (le(&constant(0), &less_one), true),
        (lt(&x, &y), true),
        (le(&constant(0), &x), true),
    ]);
    assert_eq!(
        graph.decide_stored(&StoredConditionTerm::signed_subtract_overflows(
            difference.clone(),
            constant(1)
        )),
        Some(false)
    );
}

/// A recorded `!(a + b overflows)` answers `b + a`, and the same sum under
/// another name for an operand; a shift by a constant count and a product
/// by a constant are bounded by their operand.
#[test]
fn overflow_facts_shifts_and_products_are_read() {
    let (x, y) = (variable(0), variable(1));
    let boxed = |term: &OldMachineTerm| Box::new(term.clone());
    let recorded = graph(&[(
        StoredConditionTerm::signed_add_overflows(x.clone(), y.clone()),
        false,
    )]);
    assert_eq!(
        recorded.decide_stored(&StoredConditionTerm::signed_add_overflows(
            y.clone(),
            x.clone()
        )),
        Some(false)
    );
    let alias = variable(2);
    let renamed = graph(&[
        (
            StoredConditionTerm::signed_add_overflows(x.clone(), y.clone()),
            false,
        ),
        (
            StoredConditionTerm::int32_equal(alias.clone(), x.clone()),
            true,
        ),
    ]);
    assert_eq!(
        renamed.decide_stored(&StoredConditionTerm::signed_add_overflows(
            alias.clone(),
            y.clone()
        )),
        Some(false)
    );
    let byte = graph(&[(le(&constant(0), &x), true), (le(&x, &constant(255)), true)]);
    assert_eq!(
        byte.decide_stored(&StoredConditionTerm::signed_shift_left_overflows(
            x.clone(),
            constant(1)
        )),
        Some(false)
    );
    let doubled = binary_node!(Int32, Multiply, boxed(&x), boxed(&constant(2)));
    assert_eq!(
        byte.decide_stored(&StoredConditionTerm::signed_subtract_overflows(
            doubled.clone(),
            constant(1)
        )),
        Some(false)
    );
}

/// C's unsigned `a < b` is a `uint32` order, whose nodes read each word as
/// unsigned. With `0 <= b <= 4`, `b`'s unsigned reading is `b`, so `a <u 4`
/// puts `a`'s unsigned reading below `2^31`, which makes `a` non-negative
/// and its two readings one value: `0 <= a <= 3`.
#[test]
fn an_unsigned_order_bounds_both_readings() {
    let (a, b) = (variable(0), variable(1));
    let graph = graph(&[
        (
            StoredConditionTerm::unsigned_less_than(a.clone(), b.clone()),
            true,
        ),
        (le(&constant(0), &b), true),
        (le(&b, &constant(4)), true),
    ]);
    assert_eq!(graph.decide_stored(&le(&constant(0), &a)), Some(true));
    assert_eq!(graph.decide_stored(&le(&a, &constant(3))), Some(true));
    assert_eq!(graph.decide_stored(&lt(&a, &b)), Some(true));
    // A negative word is above every non-negative one as unsigned.
    let negative = graph_of_negative(&a);
    assert_eq!(
        negative.decide_stored(&StoredConditionTerm::unsigned_less_than(
            constant(i32::MAX),
            a.clone()
        )),
        Some(true)
    );
    assert_eq!(
        negative.decide_stored(&StoredConditionTerm::unsigned_less_equal(
            a.clone(),
            constant(7)
        )),
        Some(false)
    );
}

fn graph_of_negative(term: &OldMachineTerm) -> DifferenceGraph {
    graph(&[(lt(term, &constant(0)), true)])
}

/// A remainder by a constant is bounded by its dividend's sign and the
/// divisor, and a side with no node of its own is compared by interval:
/// `x == 0` gives `x % 2 == 0`, and `0 <= x` gives `x % 4 < 4`.
#[test]
fn a_remainder_by_a_constant_is_bounded() {
    let x = variable(0);
    let boxed = |term: &OldMachineTerm| Box::new(term.clone());
    let remainder = |k: i32| binary_node!(Int32, Remainder, boxed(&x), boxed(&constant(k)));
    let zero = graph(&[(
        StoredConditionTerm::int32_equal(x.clone(), constant(0)),
        true,
    )]);
    assert_eq!(
        zero.decide_stored(&StoredConditionTerm::int32_equal(remainder(2), constant(0))),
        Some(true)
    );
    let nonnegative = graph(&[(le(&constant(0), &x), true)]);
    assert_eq!(
        nonnegative.decide_stored(&lt(&remainder(4), &constant(4))),
        Some(true)
    );
    assert_eq!(
        nonnegative.decide_stored(&le(&constant(0), &remainder(4))),
        Some(true)
    );
    // `x % 4` can be 3: the bound is exact.
    assert_eq!(
        nonnegative.decide_stored(&le(&remainder(4), &constant(2))),
        None
    );
    assert_eq!(
        graph(&[]).decide_stored(&lt(&remainder(4), &constant(4))),
        Some(true)
    );
    assert_eq!(
        graph(&[]).decide_stored(&le(&constant(0), &remainder(4))),
        None
    );
}

/// The `int64` division guard also holds for a zero divisor (its
/// constructor folds `right == 0` to overflow), so a divisor known only to
/// be non-negative leaves it open; the `int32` guard leaves zero to a
/// separate check and is answered.
#[test]
fn an_int64_division_guard_needs_a_nonzero_divisor() {
    let (n, d) = (variable(0), variable(1));
    let int64 = OldMachineTerm::int64_constant;
    let nonnegative = graph(&[(
        crate::kernel::StoredConditionTerm::int64_signed_less_equal(int64(0), d.clone()),
        true,
    )]);
    let divide = StoredConditionTerm::int64_signed_divide_overflows(n.clone(), d.clone());
    assert_eq!(nonnegative.decide_stored(&divide), None);
    let zero = graph(&[(StoredConditionTerm::int64_equal(d.clone(), int64(0)), true)]);
    assert_eq!(zero.decide_stored(&divide), None);
    let positive = graph(&[(
        crate::kernel::StoredConditionTerm::int64_signed_less_than(int64(0), d.clone()),
        true,
    )]);
    assert_eq!(positive.decide_stored(&divide), Some(false));
    let nonzero = graph(&[
        (
            crate::kernel::StoredConditionTerm::int64_signed_less_equal(int64(0), d.clone()),
            true,
        ),
        (StoredConditionTerm::int64_equal(d.clone(), int64(0)), false),
    ]);
    assert_eq!(nonzero.decide_stored(&divide), Some(false));
    let int32 = graph(&[(le(&constant(0), &d), true)]);
    assert_eq!(
        int32.decide_stored(&StoredConditionTerm::signed_divide_overflows(n, d)),
        Some(false)
    );
}

/// A fact names a load by its load variable, the load's canonical form; a
/// question may spell the load itself. The context's graph is asked the
/// canonical question too, so `0 <= v` answers `0 <= load` for the load `v`
/// names.
#[test]
fn a_load_spelled_as_itself_reads_facts_about_its_load_variable() {
    let pointer = Address::new("difference-graph-cell".into(), AddressOffset::constant(0));
    let memory = crate::kernel::SymbolicMemory::new().with_block("difference-graph-cell", 4);
    let load = OldMachineTerm::read_named(
        crate::kernel::ProgramPoint::at(&(crate::kernel::intern_memory(memory))),
        Box::new(pointer),
        crate::kernel::LoadKind::Int32,
    );
    let named = crate::kernel::eval::canonical_term(&load);
    assert_ne!(named, load, "the load takes a load variable");
    let context = PureFactContext::new().assume_condition_field(le(&constant(0), &named), true);
    for (relation, sides, expected) in [
        (CompareRelation::LessEqual, [&constant(0), &load], true),
        (CompareRelation::LessThan, [&load, &constant(0)], false),
    ] {
        let field = StoredConditionTerm::written_machine_comparison_with_raw_reads(
            MachineIntegerType::Int32,
            relation,
            sides.map(crate::kernel::MachineOperandView::Old),
        );
        assert_eq!(context.stored_difference_decision(&field), Some(expected));
        assert!(field.root().unwrap().cached_condition_output().is_none());
    }
    assert_eq!(
        context.difference_decision(le(&constant(0), &load).old_form(), &[]),
        Some(true)
    );
    assert_eq!(
        context.difference_decision(lt(&load, &constant(0)).old_form(), &[]),
        Some(false)
    );
}

/// Pointer offsets of `int32` elements compare as their indices: equal
/// widths compare values, a constant byte offset compares the value with
/// its element count, and a byte offset no whole number of elements
/// reaches is never equal.
#[test]
fn pointer_offsets_of_int32_elements_compare_as_indices() {
    use crate::kernel::AddressOffset as O;
    let (i, j) = (variable(0), variable(1));
    let scaled = |value: &OldMachineTerm| O::scaled_int32_node(value.clone(), 4);
    let offsets_equal = |a: O, b: O| OldConditionTerm::AddressOffsetEqual(Box::new(a), Box::new(b));
    let ordered = graph(&[(lt(&i, &j), true)]);
    assert_eq!(
        ordered.decide(&offsets_equal(scaled(&i), scaled(&j))),
        Some(false)
    );
    let pinned = graph(&[(
        StoredConditionTerm::int32_equal(i.clone(), constant(3)),
        true,
    )]);
    assert_eq!(
        pinned.decide(&offsets_equal(scaled(&i), O::constant(12))),
        Some(true)
    );
    assert_eq!(
        pinned.decide(&offsets_equal(O::constant(16), scaled(&i))),
        Some(false)
    );
    assert_eq!(
        graph(&[]).decide(&offsets_equal(scaled(&i), O::constant(6))),
        Some(false)
    );
    assert_eq!(
        graph(&[]).decide(&offsets_equal(scaled(&i), scaled(&j))),
        None
    );
    // A recorded offset equality is an index equality.
    let recorded = graph(&[
        (offsets_equal(scaled(&i), scaled(&j)).into(), true),
        (le(&j, &constant(5)), true),
    ]);
    assert_eq!(recorded.decide_stored(&le(&i, &constant(5))), Some(true));
}

/// `Int64FromUInt32(x)` zero-extends `x`'s bit pattern: it equals `x` when
/// `x` is non-negative, so a Rust `u32 as i64` sum is bounded by its
/// operands' bounds, and it lies in `[0, 2^32)` whatever `x`'s sign.
#[test]
fn a_zero_extension_reads_its_operands_bounds() {
    use OldMachineTerm as T;
    let (x, y) = (variable(0), variable(1));
    let boxed = |term: &OldMachineTerm| Box::new(term.clone());
    let wide = |term: &OldMachineTerm| {
        OldMachineTerm::legacy_cast(MachineCastSpelling::Int64FromUInt32, boxed(term))
    };
    let sum = |a: &OldMachineTerm, b: &OldMachineTerm| T::Binary {
        format: MachineIntegerType::Int64,
        op: MachineBinaryOp::Add,
        left: boxed(a),
        right: boxed(b),
    };
    let at_most = |a: &OldMachineTerm, k: i64| OldConditionTerm::Compare {
        format: MachineIntegerType::Int64,
        relation: CompareRelation::LessEqual,
        left: boxed(a),
        right: Box::new(T::int64_constant(k)),
    };
    let bounded = graph(&[
        (le(&constant(0), &x), true),
        (lt(&x, &constant(255)), true),
        (le(&constant(0), &y), true),
        (le(&y, &constant(1000)), true),
    ]);
    assert_eq!(
        bounded.decide(&at_most(&sum(&wide(&x), &T::int64_constant(1)), 255)),
        Some(true)
    );
    assert_eq!(
        bounded.decide(&at_most(&sum(&wide(&x), &wide(&y)), 1254)),
        Some(true)
    );
    assert_eq!(
        bounded.decide(&at_most(&sum(&wide(&x), &wide(&y)), 1253)),
        None
    );
    // A negative `int32` pattern is a large unsigned value.
    let unknown = graph(&[]);
    assert_eq!(
        unknown.decide(&at_most(&wide(&x), i64::from(i32::MAX))),
        None
    );
    assert_eq!(
        unknown.decide(&at_most(&wide(&x), (1 << 32) - 1)),
        Some(true)
    );
    let negative = graph(&[(lt(&x, &constant(0)), true)]);
    assert_eq!(
        negative.decide(&at_most(&wide(&x), i64::from(i32::MAX))),
        Some(false)
    );
}

/// Unsigned division by a positive divisor is bounded by the operands'
/// intervals: Rust's checked `x * y` asks `x <= u64::MAX / y`.
#[test]
fn an_unsigned_quotient_by_a_positive_divisor_is_bounded() {
    use OldMachineTerm as T;
    let (x, y) = (variable(0), variable(1));
    let boxed = |term: &OldMachineTerm| Box::new(term.clone());
    let quotient = T::Binary {
        format: MachineIntegerType::UInt64,
        op: MachineBinaryOp::Divide,
        left: Box::new(T::uint64_constant(u64::MAX)),
        right: boxed(&y),
    };
    let fits = OldConditionTerm::Compare {
        format: MachineIntegerType::UInt64,
        relation: CompareRelation::LessEqual,
        left: boxed(&x),
        right: Box::new(quotient),
    };
    let pinned = graph(&[
        (
            OldConditionTerm::Compare {
                format: MachineIntegerType::Int64,
                relation: CompareRelation::Equal,
                left: boxed(&x),
                right: Box::new(T::uint64_constant(1 << 32)),
            }
            .into(),
            true,
        ),
        (
            OldConditionTerm::Compare {
                format: MachineIntegerType::Int64,
                relation: CompareRelation::Equal,
                left: boxed(&y),
                right: Box::new(T::uint64_constant(1 << 31)),
            }
            .into(),
            true,
        ),
    ]);
    assert_eq!(pinned.decide(&fits), Some(true));
    let overflowing = graph(&[
        (
            OldConditionTerm::Compare {
                format: MachineIntegerType::Int64,
                relation: CompareRelation::Equal,
                left: boxed(&x),
                right: Box::new(T::uint64_constant(1 << 33)),
            }
            .into(),
            true,
        ),
        (
            OldConditionTerm::Compare {
                format: MachineIntegerType::Int64,
                relation: CompareRelation::Equal,
                left: boxed(&y),
                right: Box::new(T::uint64_constant(1 << 31)),
            }
            .into(),
            true,
        ),
    ]);
    assert_eq!(overflowing.decide(&fits), Some(false));
    // A divisor that may be zero bounds nothing.
    assert_eq!(graph(&[]).decide(&fits), None);
}

/// A constant mask bounds an unsigned value by the mask, and an exactly
/// known value masks exactly: zlib's `adler == 1` rules out the case
/// `(adler & 65535) >= 65521`.
#[test]
fn a_constant_mask_bounds_an_unsigned_value() {
    use OldMachineTerm as T;
    let x = variable(0);
    let boxed = |term: &OldMachineTerm| Box::new(term.clone());
    let low_half = T::Binary {
        format: MachineIntegerType::UInt64,
        op: MachineBinaryOp::BitwiseAnd,
        left: boxed(&x),
        right: Box::new(T::uint64_constant(65535)),
    };
    let at_least = |k| OldConditionTerm::Compare {
        format: MachineIntegerType::UInt64,
        relation: CompareRelation::LessEqual,
        left: Box::new(T::uint64_constant(k)),
        right: Box::new(low_half.clone()),
    };
    let one = graph(&[(
        OldConditionTerm::Compare {
            format: MachineIntegerType::Int64,
            relation: CompareRelation::Equal,
            left: boxed(&x),
            right: Box::new(T::uint64_constant(65537)),
        }
        .into(),
        true,
    )]);
    assert_eq!(one.decide(&at_least(65521)), Some(false));
    assert_eq!(one.decide(&at_least(1)), Some(true));
    assert_eq!(one.decide(&at_least(2)), Some(false));
    // Unknown, the value is still at most the mask.
    assert_eq!(graph(&[]).decide(&at_least(65536)), Some(false));
    assert_eq!(graph(&[]).decide(&at_least(65535)), None);
}

/// A 64-bit word read as signed and as unsigned is one value modulo 2^64:
/// `value == u64::MAX` makes the signed reading `-1`, so `value + 1` cannot
/// overflow as `int64`. An explicit conversion between the two keeps its
/// operand the same way.
#[test]
fn signed_and_unsigned_readings_of_a_word_bound_each_other() {
    use crate::kernel::MachineIntegerType as M;
    use OldMachineTerm as T;
    let x = variable(0);
    let boxed = |term: &OldMachineTerm| Box::new(term.clone());
    let all_ones = graph(&[(
        OldConditionTerm::Compare {
            format: MachineIntegerType::Int64,
            relation: CompareRelation::Equal,
            left: boxed(&x),
            right: Box::new(T::uint64_constant(u64::MAX)),
        }
        .into(),
        true,
    )]);
    let increment_overflows = |value: &OldMachineTerm| {
        StoredConditionTerm::int64_signed_add_overflows(value.clone(), T::int64_constant(1))
    };
    assert_eq!(
        all_ones.decide_stored(&increment_overflows(&x)),
        Some(false)
    );
    let cast = T::Cast {
        spelling: MachineCastSpelling::Generic,
        value: boxed(&x),
        from: M::UInt64,
        to: M::Int64,
    };
    assert_eq!(
        all_ones.decide_stored(&increment_overflows(&cast)),
        Some(false)
    );
    // The largest signed value is its own unsigned reading, and its
    // increment overflows: nothing says otherwise.
    let largest = graph(&[(
        OldConditionTerm::Compare {
            format: MachineIntegerType::Int64,
            relation: CompareRelation::Equal,
            left: boxed(&x),
            right: Box::new(T::uint64_constant(i64::MAX as u64)),
        }
        .into(),
        true,
    )]);
    assert_eq!(largest.decide_stored(&increment_overflows(&x)), None);
}

/// Quotients, remainders, unsigned narrowing and conditional values are
/// bounded by their operands, as C++'s rounded division needs: with `n == 7`
/// and `d == 3`, `n % d` is `1`, so `(mod > 0 ? 1 : 0) == 0` is false and
/// `n / d + 1` cannot overflow.
#[test]
fn quotients_remainders_and_conditionals_are_bounded_by_their_operands() {
    use OldMachineTerm as T;
    let (n, d) = (variable(0), variable(1));
    let boxed = |term: &OldMachineTerm| Box::new(term.clone());
    let pinned = graph(&[
        (
            OldConditionTerm::Compare {
                format: MachineIntegerType::Int64,
                relation: CompareRelation::Equal,
                left: boxed(&n),
                right: Box::new(T::int64_constant(7)),
            }
            .into(),
            true,
        ),
        (
            OldConditionTerm::Compare {
                format: MachineIntegerType::Int32,
                relation: CompareRelation::Equal,
                left: boxed(&d),
                right: Box::new(T::constant(3)),
            }
            .into(),
            true,
        ),
    ]);
    let divisor = OldMachineTerm::legacy_cast(MachineCastSpelling::Int64From32, boxed(&d));
    let remainder = OldMachineTerm::legacy_cast(
        MachineCastSpelling::UInt32From64,
        Box::new(T::Binary {
            format: MachineIntegerType::Int64,
            op: MachineBinaryOp::Remainder,
            left: boxed(&n),
            right: Box::new(divisor.clone()),
        }),
    );
    let positive = OldConditionTerm::Compare {
        format: MachineIntegerType::Int32,
        relation: CompareRelation::GreaterThan,
        left: Box::new(remainder.clone()),
        right: Box::new(T::constant(0)),
    };
    assert_eq!(pinned.decide(&positive), Some(true));
    let correction = T::If {
        condition: positive.clone().into(),
        then_term: Box::new(T::constant(1)),
        else_term: Box::new(T::constant(0)),
    };
    assert_eq!(
        pinned.decide(&OldConditionTerm::Compare {
            format: MachineIntegerType::Int32,
            relation: CompareRelation::Equal,
            left: Box::new(correction),
            right: Box::new(T::constant(0))
        }),
        Some(false)
    );
    let quotient = T::Binary {
        format: MachineIntegerType::Int64,
        op: MachineBinaryOp::Divide,
        left: boxed(&n),
        right: Box::new(divisor),
    };
    assert_eq!(
        pinned.decide_stored(&StoredConditionTerm::int64_signed_add_overflows(
            quotient,
            T::int64_constant(1)
        )),
        Some(false)
    );
    // A divisor that may be zero bounds nothing, and an undecided condition
    // leaves either branch.
    let unknown = graph(&[]);
    let any_quotient = T::Binary {
        format: MachineIntegerType::Int64,
        op: MachineBinaryOp::Divide,
        left: boxed(&n),
        right: Box::new(OldMachineTerm::legacy_cast(
            MachineCastSpelling::Int64From32,
            boxed(&d),
        )),
    };
    assert_eq!(
        unknown.decide_stored(&StoredConditionTerm::int64_signed_add_overflows(
            any_quotient,
            T::int64_constant(1)
        )),
        None
    );
    let either = T::If {
        condition: positive.into(),
        then_term: Box::new(T::constant(1)),
        else_term: Box::new(T::constant(0)),
    };
    assert_eq!(
        unknown.decide(&OldConditionTerm::Compare {
            format: MachineIntegerType::Int32,
            relation: CompareRelation::Equal,
            left: Box::new(either.clone()),
            right: Box::new(T::constant(0))
        }),
        None
    );
    assert_eq!(
        unknown.decide(&OldConditionTerm::Compare {
            format: MachineIntegerType::Int32,
            relation: CompareRelation::Equal,
            left: Box::new(either),
            right: Box::new(T::constant(2))
        }),
        Some(false)
    );
}

/// An unsigned remainder is at most its dividend, and `x - x % 4` rounds
/// `x` down to a multiple of 4: with `x >= 4` it is at least 4.
#[test]
fn an_unsigned_value_rounded_down_to_a_multiple_stays_in_range() {
    use OldMachineTerm as T;
    let x = variable(0);
    let boxed = |term: &OldMachineTerm| Box::new(term.clone());
    let remainder = T::Binary {
        format: MachineIntegerType::UInt64,
        op: MachineBinaryOp::Remainder,
        left: boxed(&x),
        right: Box::new(T::uint64_constant(4)),
    };
    let rounded = T::Binary {
        format: MachineIntegerType::UInt64,
        op: MachineBinaryOp::Subtract,
        left: boxed(&x),
        right: Box::new(remainder.clone()),
    };
    let unknown = graph(&[]);
    assert_eq!(
        unknown.decide(&OldConditionTerm::Compare {
            format: MachineIntegerType::UInt64,
            relation: CompareRelation::GreaterEqual,
            left: boxed(&x),
            right: Box::new(remainder)
        }),
        Some(true)
    );
    // `x % y` by a divisor that may be zero is opaque: it bounds nothing
    // until the facts exclude zero.
    let by_variable = T::Binary {
        format: MachineIntegerType::UInt64,
        op: MachineBinaryOp::Remainder,
        left: boxed(&x),
        right: Box::new(variable(1)),
    };
    let dividend_bound = OldConditionTerm::Compare {
        format: MachineIntegerType::UInt64,
        relation: CompareRelation::LessEqual,
        left: Box::new(by_variable.clone()),
        right: boxed(&x),
    };
    assert_eq!(unknown.decide(&dividend_bound), None);
    let by_zero = OldConditionTerm::Compare {
        format: MachineIntegerType::UInt64,
        relation: CompareRelation::LessEqual,
        left: Box::new(T::Binary {
            format: MachineIntegerType::UInt64,
            op: MachineBinaryOp::Remainder,
            left: boxed(&x),
            right: Box::new(T::uint64_constant(0)),
        }),
        right: boxed(&x),
    };
    assert_eq!(unknown.decide(&by_zero), None);
    let positive = graph(&[(
        OldConditionTerm::Compare {
            format: MachineIntegerType::UInt64,
            relation: CompareRelation::LessEqual,
            left: Box::new(T::uint64_constant(1)),
            right: Box::new(variable(1)),
        }
        .into(),
        true,
    )]);
    assert_eq!(positive.decide(&dividend_bound), Some(true));
    let at_least_four = |rounded: &OldMachineTerm| OldConditionTerm::Compare {
        format: MachineIntegerType::UInt64,
        relation: CompareRelation::LessEqual,
        left: Box::new(T::uint64_constant(4)),
        right: Box::new(rounded.clone()),
    };
    assert_eq!(unknown.decide(&at_least_four(&rounded)), None);
    let large = graph(&[(
        OldConditionTerm::Compare {
            format: MachineIntegerType::UInt64,
            relation: CompareRelation::LessEqual,
            left: Box::new(T::uint64_constant(4)),
            right: boxed(&x),
        }
        .into(),
        true,
    )]);
    assert_eq!(large.decide(&at_least_four(&rounded)), Some(true));
    // One less than the bound is not enough: `x == 3` rounds to 0.
    let small = graph(&[(
        OldConditionTerm::Compare {
            format: MachineIntegerType::UInt64,
            relation: CompareRelation::LessEqual,
            left: Box::new(T::uint64_constant(3)),
            right: boxed(&x),
        }
        .into(),
        true,
    )]);
    assert_eq!(small.decide(&at_least_four(&rounded)), None);
}

/// `x ^ MIN` is bounded once `x`'s sign is: `(a - b) ^ MIN <= -1` holds
/// when `a - b >= 0`.
#[test]
fn a_sign_flip_of_known_sign_is_bounded() {
    use OldMachineTerm as T;
    let (a, b) = (variable(0), variable(1));
    let boxed = |term: &OldMachineTerm| Box::new(term.clone());
    let flipped = binary_node!(
        Int32,
        BitwiseXor,
        Box::new(T::constant(i32::MIN as u32)),
        Box::new(binary_node!(Int32, Subtract, boxed(&a), boxed(&b))),
    );
    let below_zero = OldConditionTerm::Compare {
        format: MachineIntegerType::Int32,
        relation: CompareRelation::LessEqual,
        left: Box::new(flipped),
        right: Box::new(T::constant(u32::MAX)),
    };
    let ordered = graph(&[
        (
            OldConditionTerm::Compare {
                format: MachineIntegerType::Int32,
                relation: CompareRelation::LessEqual,
                left: boxed(&b),
                right: boxed(&a),
            }
            .into(),
            true,
        ),
        (
            OldConditionTerm::Compare {
                format: MachineIntegerType::Int32,
                relation: CompareRelation::LessEqual,
                left: Box::new(T::constant(0)),
                right: boxed(&b),
            }
            .into(),
            true,
        ),
    ]);
    assert_eq!(ordered.decide(&below_zero), Some(true));
    assert_eq!(graph(&[]).decide(&below_zero), None);
}

/// A 32-bit unsigned quotient is bounded by its operands' unsigned readings:
/// Rust's checked `x * y` asks `x <= u32::MAX / y`, spelled as a signed
/// order of sign-flipped words.
#[test]
fn an_unsigned_quotient_of_words_is_bounded() {
    use OldMachineTerm as T;
    let (x, y) = (variable(0), variable(1));
    let boxed = |term: &OldMachineTerm| Box::new(term.clone());
    let flip = |term: OldMachineTerm| {
        binary_node!(
            Int32,
            BitwiseXor,
            Box::new(T::constant(i32::MIN as u32)),
            Box::new(term)
        )
    };
    let fits = OldConditionTerm::Compare {
        format: MachineIntegerType::Int32,
        relation: CompareRelation::LessEqual,
        left: Box::new(flip(x.clone())),
        right: Box::new(flip(binary_node!(
            UInt32,
            Divide,
            Box::new(T::constant(u32::MAX)),
            boxed(&y),
        ))),
    };
    let pinned = |y_value: u32| {
        graph(&[
            (
                OldConditionTerm::Compare {
                    format: MachineIntegerType::Int32,
                    relation: CompareRelation::Equal,
                    left: boxed(&x),
                    right: Box::new(T::constant(u32::MAX)),
                }
                .into(),
                true,
            ),
            (
                OldConditionTerm::Compare {
                    format: MachineIntegerType::Int32,
                    relation: CompareRelation::Equal,
                    left: boxed(&y),
                    right: Box::new(T::constant(y_value)),
                }
                .into(),
                true,
            ),
        ])
    };
    assert_eq!(pinned(1).decide(&fits), Some(true));
    assert_eq!(pinned(2).decide(&fits), Some(false));
    // A divisor that may be zero bounds nothing.
    assert_eq!(graph(&[]).decide(&fits), None);
}

/// Field offsets from equal bases are equal: with `i == j`, `&a[i].size`
/// and `&a[j].size` (`4 * i + 8` and `4 * j + 8`) name one cell, and with
/// `i < j` they do not.
#[test]
fn field_offsets_from_equal_bases_are_equal() {
    use crate::kernel::{AddressOffset as O, OffsetTree};
    let field = |index| O::raw_add(O::scale_int32(variable(index), 4), O::constant(8));
    let same_field = OldConditionTerm::AddressOffsetEqual(Box::new(field(0)), Box::new(field(1)));
    let equal = graph(&[(
        OldConditionTerm::AddressOffsetEqual(
            Box::new(O::scale_int32(variable(0), 4)),
            Box::new(O::scale_int32(variable(1), 4)),
        )
        .into(),
        true,
    )]);
    assert_eq!(equal.decide(&same_field), Some(true));
    let ordered = graph(&[(
        OldConditionTerm::Compare {
            format: MachineIntegerType::Int32,
            relation: CompareRelation::LessThan,
            left: Box::new(variable(0)),
            right: Box::new(variable(1)),
        }
        .into(),
        true,
    )]);
    assert_eq!(ordered.decide(&same_field), Some(false));
    // Different fields of equal bases are not compared this way.
    let other_field = OldConditionTerm::AddressOffsetEqual(
        Box::new(field(0)),
        Box::new(O::raw_add(O::scale_int32(variable(1), 4), O::constant(12))),
    );
    assert_eq!(graph(&[]).decide(&other_field), None);
}

/// The same field of two pointers stated equal as pointers (`this ==
/// &other`, an `AddressEqual` fact in the pointer classes, not an integer
/// equality) is one cell: `&this->size` and `&other.size` (`4 * i + 8` and
/// `4 * j + 8` in one block) are equal. Unrelated or unequal pointers
/// leave it open or decide it unequal.
#[test]
fn field_offsets_from_pointers_stated_equal_are_equal() {
    use crate::kernel::{Address, AddressOffset as O, OffsetTree};
    let base = |index| O::scale_int32(variable(index), 4);
    let argument = |index| Address::new(crate::kernel::AddressBase::ExternalArgument, base(index));
    let field = |index, bytes| O::raw_add(base(index), O::constant(bytes));
    let pointers = |a, b, value| {
        (
            crate::kernel::StoredConditionTerm::from_native_input(OldConditionTerm::AddressEqual(
                Box::new(argument(a)),
                Box::new(argument(b)),
            )),
            value,
        )
    };
    let same_field =
        OldConditionTerm::AddressOffsetEqual(Box::new(field(0, 8)), Box::new(field(1, 8)));
    assert_eq!(
        graph(&[pointers(0, 1, true)]).decide(&same_field),
        Some(true)
    );
    assert_eq!(
        graph(&[pointers(0, 1, false)]).decide(&same_field),
        Some(false)
    );
    assert_eq!(graph(&[pointers(0, 2, true)]).decide(&same_field), None);
    // Different fields of equal pointers are not compared this way.
    let other_field =
        OldConditionTerm::AddressOffsetEqual(Box::new(field(0, 8)), Box::new(field(1, 12)));
    assert_eq!(graph(&[pointers(0, 1, true)]).decide(&other_field), None);
}

/// Pointer equality facts form classes with known-unequal classes: `p` is
/// null and `q` is not, so `p != q`, and two pointers of one block are
/// equal exactly when their offsets are, so the offset question the kernel
/// asks for `p == q` is answered too.
#[test]
fn pointer_equalities_and_disequalities_compose() {
    use crate::kernel::{Address, AddressOffset as O};
    let argument = |index| {
        Address::new(
            crate::kernel::AddressBase::ExternalArgument,
            O::scaled_int32_node(variable(index), 4),
        )
    };
    let null = Address::new(
        crate::kernel::AddressBase::Concrete("null".into()),
        O::constant(0),
    );
    let equal = |a: &Address, b: &Address| {
        OldConditionTerm::AddressEqual(Box::new(a.clone()), Box::new(b.clone()))
    };
    let offsets = |a: &Address, b: &Address| {
        OldConditionTerm::AddressOffsetEqual(Box::new(a.offset.clone()), Box::new(b.offset.clone()))
    };
    let (p, q, r) = (argument(0), argument(1), argument(2));
    let split = graph(&[
        (equal(&p, &null).into(), true),
        (equal(&q, &null).into(), false),
    ]);
    assert_eq!(split.decide(&equal(&p, &q)), Some(false));
    assert_eq!(split.decide(&offsets(&p, &q)), Some(false));
    assert_eq!(split.decide(&equal(&p, &r)), None);
    // Equality is transitive across classes, and contradicts a recorded
    // disequality.
    let chained = graph(&[
        (equal(&p, &null).into(), true),
        (equal(&r, &null).into(), true),
        (equal(&q, &r).into(), false),
    ]);
    assert_eq!(chained.decide(&equal(&p, &r)), Some(true));
    assert_eq!(chained.decide(&offsets(&p, &r)), Some(true));
    assert_eq!(chained.decide(&equal(&q, &p)), Some(false));
    let contradictory = graph(&[
        (equal(&p, &q).into(), true),
        (equal(&q, &r).into(), true),
        (equal(&p, &r).into(), false),
    ]);
    assert!(contradictory.is_contradictory());
    assert_eq!(graph(&[]).decide(&equal(&p, &q)), None);
}

/// A cast between narrow integer types keeps its operand modulo the
/// destination's width. With the operand in its source type's range, a
/// known cast value leaves one preimage: `(int8) v == -56` and
/// `0 <= v <= 255` give `v == 200`. Every answer is checked against every
/// operand value the facts allow.
#[test]
fn a_narrow_cast_with_a_known_value_names_its_operand() {
    use crate::kernel::MachineIntegerType as M;
    let v = variable(0);
    let range = |kind| match kind {
        M::Int8 => (-128i64, 127i64),
        M::UInt8 => (0, 255),
        _ => unreachable!(),
    };
    let cast_value = |value: i64, destination| {
        let (low, high) = range(destination);
        (value - low).rem_euclid(high - low + 1) + low
    };
    let mut decided = 0;
    for (source, destination) in [(M::UInt8, M::Int8), (M::Int8, M::UInt8), (M::Int8, M::Int8)] {
        let (low, high) = range(source);
        let cast = OldMachineTerm::Cast {
            spelling: MachineCastSpelling::Generic,
            value: Box::new(v.clone()),
            from: source,
            to: destination,
        };
        for actual in [low, low + 1, -1, 0, 1, 100, high - 1, high] {
            if actual < low || actual > high {
                continue;
            }
            let known = cast_value(actual, destination);
            let graph = graph(&[
                (le(&constant(low as i32), &v), true),
                (le(&v, &constant(high as i32)), true),
                (
                    StoredConditionTerm::int32_equal(cast.clone(), constant(known as i32)),
                    true,
                ),
            ]);
            let models = (low..=high)
                .filter(|value| cast_value(*value, destination) == known)
                .collect::<Vec<_>>();
            for x in [low, -56, 0, actual, 200, high] {
                let Some(answer) = graph.decide_stored(&StoredConditionTerm::int32_equal(
                    v.clone(),
                    constant(x as i32),
                )) else {
                    continue;
                };
                decided += 1;
                assert!(
                    models.iter().all(|model| (*model == x) == answer),
                    "{source:?} -> {destination:?}: cast == {known} decided v == {x} {answer}"
                );
            }
        }
    }
    assert!(decided > 0);
    let unsigned = graph(&[
        (le(&constant(0), &v), true),
        (le(&v, &constant(255)), true),
        (
            StoredConditionTerm::int32_equal(
                OldMachineTerm::Cast {
                    spelling: MachineCastSpelling::Generic,
                    value: Box::new(v.clone()),
                    from: M::UInt8,
                    to: M::Int8,
                },
                constant(-56),
            ),
            true,
        ),
    ]);
    assert_eq!(
        unsigned.decide_stored(&StoredConditionTerm::int32_equal(v.clone(), constant(200))),
        Some(true)
    );
    // Without the operand's range, the cast says nothing about it.
    let unbounded = graph(&[(
        StoredConditionTerm::int32_equal(
            OldMachineTerm::Cast {
                spelling: MachineCastSpelling::Generic,
                value: Box::new(v.clone()),
                from: M::UInt8,
                to: M::Int8,
            },
            constant(-56),
        ),
        true,
    )]);
    assert_eq!(
        unbounded.decide_stored(&StoredConditionTerm::int32_equal(v.clone(), constant(200))),
        None
    );
}

/// An unsigned difference `a - b` with `b <= a` does not wrap, so it is at
/// most `a`, and below `a` when `b` is positive: the bound a non-empty
/// suffix `p + (n - k)` of `n` elements checks.
#[test]
fn an_unsigned_difference_that_cannot_wrap_is_at_most_its_minuend() {
    use OldMachineTerm as T;
    let (a, b) = (variable(0), variable(1));
    let boxed = |term: &OldMachineTerm| Box::new(term.clone());
    let difference = T::Binary {
        format: MachineIntegerType::UInt64,
        op: MachineBinaryOp::Subtract,
        left: boxed(&a),
        right: boxed(&b),
    };
    let at_most = OldConditionTerm::Compare {
        format: MachineIntegerType::UInt64,
        relation: CompareRelation::LessEqual,
        left: boxed(&difference),
        right: boxed(&a),
    };
    let below = OldConditionTerm::Compare {
        format: MachineIntegerType::UInt64,
        relation: CompareRelation::LessThan,
        left: boxed(&difference),
        right: boxed(&a),
    };
    let ordered = graph(&[(
        OldConditionTerm::Compare {
            format: MachineIntegerType::UInt64,
            relation: CompareRelation::LessEqual,
            left: boxed(&b),
            right: boxed(&a),
        }
        .into(),
        true,
    )]);
    assert_eq!(ordered.decide(&at_most), Some(true));
    assert_eq!(ordered.decide(&below), None);
    let positive = graph(&[
        (
            OldConditionTerm::Compare {
                format: MachineIntegerType::UInt64,
                relation: CompareRelation::LessEqual,
                left: boxed(&b),
                right: boxed(&a),
            }
            .into(),
            true,
        ),
        (
            OldConditionTerm::Compare {
                format: MachineIntegerType::UInt64,
                relation: CompareRelation::LessEqual,
                left: Box::new(T::uint64_constant(1)),
                right: boxed(&b),
            }
            .into(),
            true,
        ),
    ]);
    assert_eq!(positive.decide(&below), Some(true));
    // `b` may exceed `a`, and then the difference wraps past `a`.
    assert_eq!(graph(&[]).decide(&at_most), None);
}

/// Alignment facts give an address's low bits, and they survive the
/// wrapping 64-bit sums a tagged word is built from: an 8-aligned `addr`
/// gives `(addr + 1) & 3 == 1`, a word stated equal to `addr + 1` has its
/// low bit set, `addr + 1 != other` for another aligned `other`, and the
/// address of `p` displaced by a whole number of 16-byte elements stays
/// 8-aligned while one byte off does not.
#[test]
fn low_bits_from_alignment_survive_tagged_word_arithmetic() {
    use crate::kernel::{Address, AddressOffset as O, OffsetTree};
    use OldMachineTerm as T;
    let u = T::uint64_constant;
    let boxed = |term: &OldMachineTerm| Box::new(term.clone());
    let pointer = |offset| Address::new(crate::kernel::AddressBase::ExternalArgument, offset);
    let scaled = |index, byte_width| O::scaled_int32_node(variable(index), byte_width);
    let address = |pointer: Address| {
        T::IntegerAddress(Box::new(pointer), crate::kernel::AddressObjectClass::NONE)
    };
    let and = |a: &OldMachineTerm, mask| T::Binary {
        format: MachineIntegerType::UInt64,
        op: MachineBinaryOp::BitwiseAnd,
        left: boxed(a),
        right: Box::new(u(mask)),
    };
    let add = |a: &OldMachineTerm, b: &OldMachineTerm| T::Binary {
        format: MachineIntegerType::UInt64,
        op: MachineBinaryOp::Add,
        left: boxed(a),
        right: boxed(b),
    };
    let equal = |a: &OldMachineTerm, b: &OldMachineTerm| OldConditionTerm::Compare {
        format: MachineIntegerType::Int64,
        relation: CompareRelation::Equal,
        left: boxed(a),
        right: boxed(b),
    };
    let (p, q) = (
        address(pointer(scaled(0, 4))),
        address(pointer(scaled(1, 4))),
    );
    let aligned = |a: &OldMachineTerm| (equal(&and(a, 7), &u(0)).into(), true);
    let graph = super::tests::graph(&[aligned(&p), aligned(&q)]);
    let tagged = add(&p, &u(1));
    assert_eq!(graph.decide(&equal(&and(&tagged, 3), &u(1))), Some(true));
    assert_eq!(graph.decide(&equal(&and(&tagged, 3), &u(0))), Some(false));
    assert_eq!(graph.decide(&equal(&tagged, &q)), Some(false));
    // Equal low bits do not make two addresses equal.
    assert_eq!(graph.decide(&equal(&p, &q)), None);
    // Bits above the known ones stay unknown.
    assert_eq!(graph.decide(&equal(&and(&tagged, 15), &u(1))), None);
    let word = variable(5);
    let stated = super::tests::graph(&[aligned(&p), (equal(&word, &tagged).into(), true)]);
    assert_eq!(stated.decide(&equal(&and(&word, 1), &u(1))), Some(true));
    let displaced = |offset| address(pointer(O::raw_add(scaled(0, 4), offset)));
    assert_eq!(
        graph.decide(&equal(&and(&displaced(scaled(2, 16)), 7), &u(0))),
        Some(true)
    );
    assert_eq!(
        graph.decide(&equal(&and(&displaced(O::constant(1)), 7), &u(0))),
        Some(false)
    );
    assert_eq!(
        graph.decide(&equal(&and(&displaced(scaled(2, 4)), 7), &u(0))),
        None
    );
}

/// A recorded `!((1 + l) + r overflows)` answers the same question about
/// `(1 + v) + r` for `v == l`, though `1 + l` may wrap: an overflow depends
/// only on its operands' bitvector values, so the facts are keyed modulo
/// the word size.
#[test]
fn a_no_overflow_fact_answers_its_operands_under_other_names() {
    let (l, r, v) = (variable(0), variable(1), variable(2));
    let boxed = |term: &OldMachineTerm| Box::new(term.clone());
    let one_more = |x: &OldMachineTerm| binary_node!(Int32, Add, boxed(&constant(1)), boxed(x));
    let overflows =
        |x: &OldMachineTerm| StoredConditionTerm::signed_add_overflows(one_more(x), r.clone());
    let graph = graph(&[
        (overflows(&l), false),
        (StoredConditionTerm::int32_equal(v.clone(), l.clone()), true),
    ]);
    assert_eq!(graph.decide_stored(&overflows(&v)), Some(false));
    let other = graph_of_other(&l, &r);
    assert_eq!(other.decide_stored(&overflows(&v)), None);

    fn graph_of_other(l: &OldMachineTerm, r: &OldMachineTerm) -> DifferenceGraph {
        let boxed = |term: &OldMachineTerm| Box::new(term.clone());
        // `1 + l` with `l` unrelated to `v`.
        super::tests::graph(&[(
            StoredConditionTerm::signed_add_overflows(
                binary_node!(Int32, Add, boxed(&constant(1)), boxed(l)),
                r.clone(),
            ),
            false,
        )])
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/difference_graph/tests.rs");
}

#[test]
fn direct_order_fact_survives_a_high_degree_source() {
    let n = variable(0);
    let less = |left: OldMachineTerm, right: OldMachineTerm| OldConditionTerm::Compare {
        format: MachineIntegerType::UInt64,
        relation: CompareRelation::LessThan,
        left: Box::new(left),
        right: Box::new(right),
    };
    let last = EDGE_LIMIT as u64 + 1;
    let mut graph = DifferenceGraph::new();
    for index in 1..=last {
        graph.assume_condition(&less(variable(index), n.clone()), true);
    }
    assert_eq!(graph.decide(&less(variable(last), n.clone())), Some(true));
    assert_eq!(graph.decide(&less(n, variable(last))), Some(false));
}

#[test]
fn word_equality_uses_unsigned_strict_bounds_without_losing_signed_evidence() {
    let (value, divisor) = (variable(993), variable(994));
    let strict = graph(&[(
        StoredConditionTerm::unsigned_less_than(value.clone(), divisor.clone()),
        true,
    )]);
    let non_strict = graph(&[(
        StoredConditionTerm::unsigned_less_equal(value.clone(), divisor.clone()),
        true,
    )]);
    let signed_zero = graph(&[
        (lt(&value, &divisor), true),
        (
            StoredConditionTerm::int32_equal(divisor.clone(), constant(0)),
            true,
        ),
    ]);
    let signed_negative = graph(&[
        (le(&constant(-1), &divisor), true),
        (lt(&divisor, &constant(0)), true),
    ]);
    for format in [MachineIntegerType::Int32, MachineIntegerType::UInt32] {
        for reversed in [false, true] {
            let equal_to = |other: OldMachineTerm| {
                let (left, right) = if reversed {
                    (other, divisor.clone())
                } else {
                    (divisor.clone(), other)
                };
                OldConditionTerm::Compare {
                    format,
                    relation: CompareRelation::Equal,
                    left: Box::new(left),
                    right: Box::new(right),
                }
            };
            let zero = equal_to(constant(0));
            assert_eq!(
                strict.decide(&zero),
                Some(false),
                "{format:?}, reversed={reversed}"
            );
            assert_eq!(non_strict.decide(&zero), None);
            assert_eq!(signed_zero.decide(&zero), Some(true));
            assert_eq!(signed_negative.decide(&equal_to(constant(-1))), Some(true));
        }
    }
}

#[test]
fn wide_offset_equalities_retain_the_full_index_in_both_polarities() {
    use crate::kernel::AddressOffset as O;
    let i = variable(989_980);
    for unsigned in [false, true] {
        let scaled = |value: OldMachineTerm| O::scaled_int64_node(value, 8, unsigned);
        let equal = OldConditionTerm::address_offset_equal(scaled(i.clone()), O::constant(8));
        for polarity in [false, true] {
            let facts = graph(&[(equal.clone(), polarity)]);
            assert_eq!(
                facts.decide_stored(&StoredConditionTerm::int64_equal(
                    i.clone(),
                    OldMachineTerm::uint64_constant(1)
                )),
                Some(polarity)
            );
        }
        let high = OldMachineTerm::uint64_constant((1u64 << 32) + 1);
        let facts = graph(&[(StoredConditionTerm::int64_equal(i.clone(), high), true)]);
        assert_eq!(facts.decide_stored(&equal), Some(false));
        assert_eq!(
            graph(&[(equal, true)]).decide_stored(&OldConditionTerm::address_offset_equal(
                scaled(i.clone()),
                O::constant(16)
            )),
            Some(false)
        );
    }
}

#[test]
fn excluding_one_masked_wide_table_slot_selects_the_other() {
    use crate::kernel::AddressOffset as O;
    let index = OldMachineTerm::uint64_from_32(OldMachineTerm::Binary {
        format: MachineIntegerType::UInt32,
        op: MachineBinaryOp::BitwiseAnd,
        left: Box::new(variable(989_981)),
        right: Box::new(OldMachineTerm::uint32_constant(1)),
    });
    let offset = O::scaled_int64_node(index, 8, true);
    for first in [0, 8] {
        let facts = graph(&[(
            OldConditionTerm::address_offset_equal(offset.clone(), O::constant(first)),
            false,
        )]);
        assert_eq!(
            facts.decide_stored(&OldConditionTerm::address_offset_equal(
                offset.clone(),
                O::constant(8 - first)
            )),
            Some(true)
        );
    }
}

#[test]
fn cached_context_graph_tracks_shared_order_addition() {
    use crate::kernel::machine_integer::comparison::{
        comparison_view, condition_for_operand_views,
    };
    use crate::kernel::{KernelTerm, KernelTermExport, KernelType, MachineOperandView as V};
    let _session = crate::kernel::VerificationSession::enter();
    for format in [
        MachineIntegerType::Int32,
        MachineIntegerType::UInt32,
        MachineIntegerType::Int64,
        MachineIntegerType::UInt64,
    ] {
        let ty = KernelType::Program(format.program_type());
        let a = KernelTerm::variable(ty.clone(), Variable(993221));
        let b = KernelTerm::variable(ty, Variable(993222));
        let a =
            KernelTerm::machine_binary_shared(format, MachineBinaryOp::Multiply, [a.clone(), a]);
        for relation in [
            CompareRelation::LessThan,
            CompareRelation::LessEqual,
            CompareRelation::GreaterThan,
            CompareRelation::GreaterEqual,
        ] {
            let source =
                condition_for_operand_views(format, relation, [V::Shared(&a), V::Shared(&b)]);
            let view = crate::kernel::machine_integer::comparison::comparison_field_view(
                source.producer_view(),
                true,
            )
            .unwrap();
            let native = StoredConditionTerm::machine_compare(
                format,
                relation,
                OldMachineTerm::Binary {
                    format,
                    op: MachineBinaryOp::Multiply,
                    left: Box::new(OldMachineTerm::Variable(Variable(993221))),
                    right: Box::new(OldMachineTerm::Variable(Variable(993221))),
                },
                OldMachineTerm::Variable(Variable(993222)),
            );

            for truth in [false, true] {
                let parent = ContextDifferenceGraph::default();
                assert_eq!(parent.graph(Vec::new).decide_shared_order(&view), None);
                let exports = KernelTermExport::machine_export_count();
                let mut child = parent.clone();
                child.assume(&source, truth);
                assert_eq!(
                    child.built().unwrap().decide_stored(&native),
                    Some(truth),
                    "native {format:?} {relation:?} {truth}"
                );
                assert_eq!(
                    child.built().unwrap().decide_shared_order(&view),
                    Some(truth),
                    "{format:?} {relation:?} {truth}"
                );
                assert_eq!(parent.built().unwrap().decide_shared_order(&view), None);
                assert_eq!(KernelTermExport::machine_export_count(), exports);
            }
        }
    }
}

#[test]
fn retained_equalities_exclusions_and_aliases_follow_context_updates() {
    use crate::kernel::machine_integer::comparison::condition_for_operand_views;
    use crate::kernel::{KernelTerm, KernelTermExport, KernelType, MachineOperandView as V};
    let _session = crate::kernel::VerificationSession::enter();
    for format in [
        MachineIntegerType::Int32,
        MachineIntegerType::UInt32,
        MachineIntegerType::Int64,
        MachineIntegerType::UInt64,
    ] {
        let x = KernelTerm::variable(KernelType::Program(format.program_type()), Variable(993231));
        let root =
            KernelTerm::machine_binary_shared(format, MachineBinaryOp::Multiply, [x.clone(), x]);
        let seven = if format.format().bits() == 32 {
            OldMachineTerm::constant(7)
        } else if format == MachineIntegerType::Int64 {
            OldMachineTerm::int64_constant(7)
        } else {
            OldMachineTerm::uint64_constant(7)
        };
        let query = condition_for_operand_views(
            format,
            CompareRelation::Equal,
            [V::Shared(&root), V::Old(&seven)],
        );
        for truth in [false, true] {
            let parent = ContextDifferenceGraph::default();
            assert_eq!(parent.graph(Vec::new).decide_stored(&query), None);
            let exports = KernelTermExport::machine_export_count();
            let mut child = parent.clone();
            child.assume(&query, truth);
            assert_eq!(
                child.built().unwrap().decide_stored(&query),
                Some(truth),
                "{format:?} {truth}"
            );
            assert_eq!(parent.built().unwrap().decide_stored(&query), None);
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
        let y = OldMachineTerm::Variable(Variable(993232));
        let alias = condition_for_operand_views(
            format,
            CompareRelation::Equal,
            [V::Shared(&root), V::Old(&y)],
        );
        let exports = KernelTermExport::machine_export_count();
        let mut facts = DifferenceGraph::new();
        facts.assume_stored_condition(&alias, true);
        assert_eq!(facts.decide_stored(&alias), Some(true));
        assert_eq!(facts.decide_stored(&query), None);
        facts.assume_stored_condition(
            &condition_for_operand_views(
                format,
                CompareRelation::Equal,
                [V::Old(&y), V::Old(&seven)],
            ),
            true,
        );
        assert_eq!(facts.decide_stored(&query), Some(true));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}

#[test]
fn retained_wide_residues_keep_wrapping_low_bits_and_require_sources() {
    use crate::kernel::machine_integer::comparison::condition_for_operand_views;
    use crate::kernel::{KernelTerm, KernelTermExport, KernelType, MachineOperandView as V};
    let _session = crate::kernel::VerificationSession::enter();
    for format in [MachineIntegerType::Int64, MachineIntegerType::UInt64] {
        let var =
            KernelTerm::variable(KernelType::Program(format.program_type()), Variable(993241));
        let root = KernelTerm::machine_binary_shared(
            format,
            MachineBinaryOp::Multiply,
            [var.clone(), var],
        );
        let native_literal = |value| {
            if format == MachineIntegerType::Int64 {
                OldMachineTerm::int64_constant(value as i64)
            } else {
                OldMachineTerm::uint64_constant(value)
            }
        };
        let literal = |value| {
            crate::kernel::KernelTermImport::default()
                .machine_arithmetic(format, &native_literal(value))
                .unwrap()
        };
        let masked = KernelTerm::machine_binary_shared(
            format,
            MachineBinaryOp::BitwiseAnd,
            [root.clone(), literal(7)],
        );
        let zero = native_literal(0);
        let source = condition_for_operand_views(
            format,
            CompareRelation::Equal,
            [V::Shared(&masked), V::Old(&zero)],
        );
        let plus =
            KernelTerm::machine_binary_shared(format, MachineBinaryOp::Add, [root, literal(1)]);
        let low = KernelTerm::machine_binary_shared(
            format,
            MachineBinaryOp::BitwiseAnd,
            [plus, literal(3)],
        );
        let exports = KernelTermExport::machine_export_count();
        for (value, expected) in [(1, true), (2, false)] {
            let constant = native_literal(value);
            let query = condition_for_operand_views(
                format,
                CompareRelation::Equal,
                [V::Shared(&low), V::Old(&constant)],
            );
            assert_eq!(DifferenceGraph::new().decide_stored(&query), None);
            let mut facts = DifferenceGraph::new();
            facts.assume_stored_condition(&source, true);
            assert_eq!(facts.decide_stored(&query), Some(expected), "{format:?}");
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}

mod retained_equality_scaling_tests {
    use super::*;
    include!("../../scaling_tests/kernel/difference_graph/retained_equalities.rs");
}

#[test]
fn native_equality_after_shared_admission_keeps_existing_bounds() {
    use crate::kernel::machine_integer::comparison::condition_for_operand_views;
    use crate::kernel::{KernelTerm, KernelTermExport, KernelType, MachineOperandView as V};
    let _session = crate::kernel::VerificationSession::enter();
    for format in [MachineIntegerType::Int32, MachineIntegerType::Int64] {
        let x = KernelTerm::variable(KernelType::Program(format.program_type()), Variable(993261));
        let root =
            KernelTerm::machine_binary_shared(format, MachineBinaryOp::Multiply, [x.clone(), x]);
        let five = if format.format().bits() == 32 {
            OldMachineTerm::constant(5)
        } else {
            OldMachineTerm::int64_constant(5)
        };
        let bound = condition_for_operand_views(
            format,
            CompareRelation::LessEqual,
            [V::Shared(&root), V::Old(&five)],
        );
        let native_root = OldMachineTerm::Binary {
            format,
            op: MachineBinaryOp::Multiply,
            left: Box::new(OldMachineTerm::Variable(Variable(993261))),
            right: Box::new(OldMachineTerm::Variable(Variable(993261))),
        };
        let y = variable(993262);
        let native_alias = StoredConditionTerm::machine_compare(
            format,
            CompareRelation::Equal,
            native_root,
            y.clone(),
        );
        let target =
            StoredConditionTerm::machine_compare(format, CompareRelation::LessEqual, y, five);
        let exports = KernelTermExport::machine_export_count();
        let mut facts = DifferenceGraph::new();
        facts.assume_stored_condition(&bound, true);
        assert_eq!(facts.decide_stored(&target), None);
        facts.assume_stored_condition(&native_alias, true);
        assert_eq!(facts.decide_stored(&target), Some(true), "{format:?}");
        let view = crate::kernel::machine_integer::comparison::comparison_field_view(
            bound.producer_view(),
            true,
        )
        .unwrap();
        assert_eq!(facts.decide_shared_order(&view), Some(true));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}

#[test]
fn shared_narrow_sources_widen_without_export_and_follow_context_changes() {
    use crate::kernel::machine_integer::comparison::{
        comparison_view, condition_for_operand_views,
    };
    use crate::kernel::{
        KernelTerm, KernelTermExport, KernelType, MachineOperandView as V, StoredConditionTerm,
    };
    let _session = crate::kernel::VerificationSession::enter();
    for format in [
        MachineIntegerType::Int8,
        MachineIntegerType::UInt8,
        MachineIntegerType::Int16,
        MachineIntegerType::UInt16,
    ] {
        let x = KernelTerm::variable(KernelType::Program(format.program_type()), Variable(993281));
        let root =
            KernelTerm::machine_binary_shared(format, MachineBinaryOp::Multiply, [x.clone(), x]);
        let seven = OldMachineTerm::narrow_constant(format, 7);
        let native_x = OldMachineTerm::Variable(Variable(993281));
        let native_root = OldMachineTerm::machine_binary(
            format,
            MachineBinaryOp::Multiply,
            native_x.clone(),
            native_x,
        );
        for relation in [
            CompareRelation::Equal,
            CompareRelation::LessThan,
            CompareRelation::LessEqual,
        ] {
            let query =
                condition_for_operand_views(format, relation, [V::Shared(&root), V::Old(&seven)]);
            let constructed = StoredConditionTerm::machine_compare(
                format,
                relation,
                native_root.clone(),
                seven.clone(),
            );
            let native_query = StoredConditionTerm::from_native_input(OldConditionTerm::Compare {
                format,
                relation,
                left: Box::new(native_root.clone()),
                right: Box::new(seven.clone()),
            });
            for truth in [false, true] {
                let parent = ContextDifferenceGraph::default();
                let decide = |g: &DifferenceGraph| {
                    g.decide_stored(&query).or_else(|| {
                        g.decide_shared_order(
                            &crate::kernel::machine_integer::comparison::comparison_field_view(
                                query.producer_view(),
                                true,
                            )
                            .unwrap(),
                        )
                    })
                };
                assert_eq!(decide(parent.graph(Vec::new)), None);
                let exports = KernelTermExport::machine_export_count();
                let mut child = parent.clone();
                child.assume(&query, truth);
                assert_eq!(
                    decide(child.built().unwrap()),
                    Some(truth),
                    "{format:?} {relation:?} {truth}"
                );
                assert_eq!(KernelTermExport::machine_export_count(), exports);
                assert_eq!(
                    child.built().unwrap().decide_stored(&native_query),
                    Some(truth),
                    "shared source, native query: {format:?} {relation:?} {truth}"
                );
                assert_eq!(
                    child.built().unwrap().decide_stored(&constructed),
                    Some(truth)
                );
                assert_eq!(decide(&graph(&[(constructed.clone(), truth)])), Some(truth));
                let native_graph = graph(&[(native_query.clone(), truth)]);
                assert_eq!(native_graph.decide_stored(&native_query), Some(truth));
                assert_eq!(
                    decide(&native_graph),
                    Some(truth),
                    "native source, shared query: {format:?} {relation:?} {truth}"
                );
                assert_eq!(decide(parent.built().unwrap()), None);
                assert_eq!(KernelTermExport::machine_export_count(), exports);
            }
        }
        let word =
            KernelTerm::variable(KernelType::Program(format.program_type()), Variable(993282));
        let ones = OldMachineTerm::narrow_constant(format, u128::MAX);
        let zero = OldMachineTerm::narrow_constant(format, 0);
        let equality = condition_for_operand_views(
            format,
            CompareRelation::Equal,
            [V::Shared(&word), V::Old(&ones)],
        );
        let negative = condition_for_operand_views(
            format,
            CompareRelation::LessThan,
            [V::Shared(&word), V::Old(&zero)],
        );
        let exports = KernelTermExport::machine_export_count();
        let facts = graph(&[(equality, true)]);
        assert_eq!(
            facts.decide_stored(&negative),
            Some(matches!(
                format,
                MachineIntegerType::Int8 | MachineIntegerType::Int16
            ))
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}

/// `(a - a % k) <= u` follows from `a <= u` for a nonzero `k`, through
/// nested roundings, and not for a divisor that may be zero.
#[test]
fn a_rounded_down_value_stays_below_the_bound_of_its_dividend() {
    use OldMachineTerm as T;
    let round = |value: T, divisor: T| T::Binary {
        format: MachineIntegerType::UInt64,
        op: MachineBinaryOp::Subtract,
        left: Box::new(value.clone()),
        right: Box::new(T::Binary {
            format: MachineIntegerType::UInt64,
            op: MachineBinaryOp::Remainder,
            left: Box::new(value),
            right: Box::new(divisor),
        }),
    };
    let at_most = |left: &T, right: &T| OldConditionTerm::Compare {
        format: MachineIntegerType::UInt64,
        relation: CompareRelation::LessEqual,
        left: Box::new(left.clone()),
        right: Box::new(right.clone()),
    };
    let length = variable(10);
    let divisor = variable(11);
    let positive = (at_most(&T::uint64_constant(1), &divisor).into(), true);
    let nested = round(
        round(length.clone(), divisor.clone()),
        T::uint64_constant(4),
    );
    assert_eq!(
        graph(std::slice::from_ref(&positive)).decide(&at_most(&nested, &length)),
        Some(true)
    );
    assert_eq!(graph(&[]).decide(&at_most(&nested, &length)), None);
    let native = at_most(&nested, &length);
    let stored = StoredConditionTerm::machine_compare(
        MachineIntegerType::UInt64,
        CompareRelation::LessEqual,
        nested,
        length.clone(),
    );
    assert!(stored.root().unwrap().cached_condition_output().is_none());
    let context = PureFactContext::new().assume_condition_field(positive.0.clone(), true);
    assert_eq!(
        context.decide_boolean_operand(stored.producer_view()),
        Some(true)
    );
    let unbounded = PureFactContext::new();
    assert_eq!(
        unbounded.decide_boolean_operand(stored.producer_view()),
        unbounded.decide(&native)
    );
    // Each further rounding follows its dividend's chain once.
    let mut value = length.clone();
    for _ in 0..6 {
        value = round(value, divisor.clone());
        assert_eq!(
            graph(std::slice::from_ref(&positive)).decide(&at_most(&value, &length)),
            Some(true)
        );
        assert_eq!(graph(&[]).decide(&at_most(&value, &length)), None);
    }
}

#[test]
fn offset_sources_retain_shared_indices_and_full_width() {
    use crate::kernel::{KernelTermExport, SharedMachineIntegerTerm as S};
    let _session = crate::kernel::VerificationSession::enter();
    let x = plus(&variable(1017131), 2);
    let y = plus(&variable(1017132), 2);
    for wide in [false, true] {
        let offset = |term| {
            if wide {
                AddressOffset::int64_scaled(
                    S::index(
                        MachineIntegerType::Int64,
                        OldMachineTerm::int64_from_32(term),
                    ),
                    4,
                    false,
                )
            } else {
                AddressOffset::int32_scaled(S::index(MachineIntegerType::Int32, term), 4)
            }
        };
        let a = offset(x.clone());
        let b = offset(y.clone());
        let exports = KernelTermExport::machine_export_count();
        let equality =
            offset_equality(OldConditionTerm::address_offset_equal(a.clone(), b).old_form())
                .expect("same stride");
        let view = crate::kernel::machine_integer::comparison::structural_boolean_comparison_view(
            equality.producer_view(),
        )
        .unwrap();
        assert_eq!(
            view.format,
            if wide {
                MachineIntegerType::Int64
            } else {
                MachineIntegerType::Int32
            }
        );
        assert!(
            OldConditionTerm::address_offset_equal(a, AddressOffset::constant(3))
                .try_old_form()
                .and_then(offset_equality)
                .is_none()
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}

#[test]
fn nested_rounding_bounds_do_not_imply_a_strict_bound() {
    let _session = crate::kernel::VerificationSession::enter();
    let length = variable(1018401);
    let round = |value: OldMachineTerm| {
        OldMachineTerm::uint64_subtract(
            value.clone(),
            OldMachineTerm::uint64_remainder(value, OldMachineTerm::uint64_constant(4)),
        )
    };
    let nested = round(round(length.clone()));
    let facts = graph(&[(
        StoredConditionTerm::uint64_equal(length.clone(), OldMachineTerm::uint64_constant(8)),
        true,
    )]);
    // Both roundings of eight by four are eight, not strictly below eight.
    assert_ne!(
        facts.decide_stored(&StoredConditionTerm::uint64_less_than(
            nested.clone(),
            length.clone()
        )),
        Some(true)
    );
    let root = crate::kernel::KernelTermImport::default()
        .machine_arithmetic(MachineIntegerType::UInt64, &nested)
        .unwrap();
    let shared = crate::kernel::machine_integer::comparison::condition_for_operand_views(
        MachineIntegerType::UInt64,
        CompareRelation::LessThan,
        [
            crate::kernel::MachineOperandView::Shared(&root),
            crate::kernel::MachineOperandView::Old(&length),
        ],
    );
    assert_ne!(facts.decide_stored(&shared), Some(true));
}

#[test]
fn shared_nested_rounding_preserves_unsigned_bounds() {
    use crate::kernel::{KernelTermExport, KernelTermImport, MachineOperandView as V};
    let _session = crate::kernel::VerificationSession::enter();
    let length = variable(1018402);
    let divisor = variable(1018403);
    let round = |value: OldMachineTerm, divisor: OldMachineTerm| {
        OldMachineTerm::uint64_subtract(
            value.clone(),
            OldMachineTerm::uint64_remainder(value, divisor),
        )
    };
    let nested = round(
        round(length.clone(), OldMachineTerm::uint64_constant(4)),
        divisor.clone(),
    );
    let positive = graph(&[(
        StoredConditionTerm::uint64_less_than(OldMachineTerm::uint64_constant(0), divisor.clone()),
        true,
    )]);
    let native = StoredConditionTerm::uint64_less_equal(nested.clone(), length.clone());
    assert_eq!(positive.decide_stored(&native), Some(true));
    let root = KernelTermImport::default()
        .machine_arithmetic(MachineIntegerType::UInt64, &nested)
        .unwrap();
    let shared = crate::kernel::machine_integer::comparison::condition_for_operand_views(
        MachineIntegerType::UInt64,
        CompareRelation::LessEqual,
        [V::Shared(&root), V::Old(&length)],
    );
    let exports = KernelTermExport::machine_export_count();
    assert_eq!(positive.decide_stored(&shared), Some(true));
    assert_eq!(graph(&[]).decide_stored(&shared), None);
    let zero = graph(&[(
        StoredConditionTerm::uint64_equal(divisor, OldMachineTerm::uint64_constant(0)),
        true,
    )]);
    assert_ne!(zero.decide_stored(&shared), Some(true));
    assert_eq!(KernelTermExport::machine_export_count(), exports);
}
