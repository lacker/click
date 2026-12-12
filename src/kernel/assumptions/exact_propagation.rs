//! Incremental unit propagation over exact proposition syntax.
//!
//! Admission compiles only its own Boolean clause. Each occurrence is watched
//! under the exact fact that falsifies it. A truth is processed once, and each
//! watcher is consumed once per persistent lineage, even if its clause has
//! already fired. Thus maintenance is amortized over admitted syntax and
//! produced facts; queries never traverse clauses or dependency buckets.

use super::{Proposition, PureFactContext};
use crate::kernel::SharedIntegerTerm;
use crate::kernel::proof::PersistentSequence;
use crate::persistent::{PersistentMap, PersistentSet};
use std::cell::Cell;
use std::sync::Arc;

#[derive(Clone, Copy, Eq, PartialEq)]
enum GuardedReadSelection {
    Eager,
    Select,
    Skipped,
}

thread_local! {
    static GUARDED_READ_SELECTION: Cell<GuardedReadSelection> =
        const { Cell::new(GuardedReadSelection::Eager) };
}

struct GuardedReadSelectionScope;

impl Drop for GuardedReadSelectionScope {
    fn drop(&mut self) {
        GUARDED_READ_SELECTION.set(GuardedReadSelection::Eager);
    }
}

/// Check a local proposition proof with guarded reads available for selection.
/// The caller can check the original proof with ordinary propagation if the
/// selection missed. The child proof never modifies its parent fact store.
pub(crate) fn with_guarded_read_selection<T>(check: impl FnOnce() -> T) -> (T, bool) {
    if GUARDED_READ_SELECTION.get() != GuardedReadSelection::Eager {
        return (check(), false);
    }
    GUARDED_READ_SELECTION.set(GuardedReadSelection::Select);
    let _scope = GuardedReadSelectionScope;
    let result = check();
    (
        result,
        GUARDED_READ_SELECTION.get() == GuardedReadSelection::Skipped,
    )
}

#[derive(Clone, Default)]
struct Consequences(PersistentSequence<Arc<Proposition>>);
impl std::fmt::Debug for Consequences {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_tuple("Consequences").field(&self.0.len()).finish()
    }
}

#[derive(Debug, Default)]
pub(in crate::kernel) struct Index {
    known: PersistentSet<Literal>,
    consequences: Consequences,
    watches: PersistentMap<Literal, PersistentSet<u64>>,
    guarded_read_watches: PersistentMap<Literal, PersistentSet<u64>>,
    defer_guarded_reads: bool,
    clauses: PersistentMap<u64, PersistentSet<Literal>>,
    next_clause: u64,
    pending: imbl::Vector<Arc<Proposition>>,
    draining: bool,
}

// A context fork shares the outstanding work too. A clone is independently
// drainable even when an admission helper forks in the middle of propagation;
// the parent's local drain guard must not escape into that child.
impl Clone for Index {
    fn clone(&self) -> Self {
        Self {
            known: self.known.clone(),
            consequences: self.consequences.clone(),
            watches: self.watches.clone(),
            guarded_read_watches: self.guarded_read_watches.clone(),
            defer_guarded_reads: self.defer_guarded_reads,
            clauses: self.clauses.clone(),
            next_clause: self.next_clause,
            pending: self.pending.clone(),
            draining: false,
        }
    }
}

/// A watched identity retains the source literal beside its root-based key.
/// Only keys normalize exact native observations; emitted consequences keep
/// their original spelling and derivation.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
enum LiteralKey {
    Comparison(super::observation_comparisons::Key, bool),
    IntegerComparison {
        ordered: bool,
        operands: [SharedIntegerTerm; 2],
        positive: bool,
    },
    Exact(Proposition),
}

#[derive(Clone, Debug)]
struct Literal {
    proposition: Proposition,
    identity: LiteralKey,
}
impl Literal {
    fn key(&self) -> &LiteralKey {
        &self.identity
    }
}
impl PartialEq for Literal {
    fn eq(&self, other: &Self) -> bool {
        self.key() == other.key()
    }
}
impl Eq for Literal {}
impl PartialOrd for Literal {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for Literal {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.key().cmp(other.key())
    }
}

// Exact observations may include a value-preserving machine conversion.
// Read only these cached root relations (at most three conversions), retaining
// shared operands. This does not simplify arithmetic or consult facts.
fn observation_reading(operands: [SharedIntegerTerm; 2]) -> [SharedIntegerTerm; 2] {
    let reading = |side: &SharedIntegerTerm| match side.node() {
        crate::kernel::IntegerNode::Machine(machine) => machine
            .value_reading()
            .map(|reading| SharedIntegerTerm::from(reading.clone())),
        _ => None,
    };
    let [left, right] = &operands;
    match (reading(left), reading(right)) {
        (None, None) => operands,
        (a, b) => [
            a.unwrap_or_else(|| left.clone()),
            b.unwrap_or_else(|| right.clone()),
        ],
    }
}

fn comparison_key(stored: &crate::kernel::StoredConditionTerm, truth: bool) -> Option<LiteralKey> {
    use crate::kernel::machine_integer::{Relation, comparison};
    let condition = stored.producer_view();
    let mut view =
        if let Some((operator, written)) = comparison::written_integer_comparison(condition) {
            let operands = observation_reading(written);
            if let Some(view) = comparison::structural_comparison_from_integer_operands(
                operator,
                operands.each_ref(),
                true,
            ) {
                view
            } else {
                let (relation, left, right) =
                    comparison::order_integer_operands(operator, operands, truth);
                let (ordered, mut operands, positive) = match relation {
                    Relation::Equal => (false, [left, right], true),
                    Relation::NotEqual => (false, [left, right], false),
                    Relation::Less => (true, [left, right], true),
                    Relation::LessEqual => (true, [right, left], false),
                };
                if !ordered && operands[1] < operands[0] {
                    operands.swap(0, 1);
                }
                return Some(LiteralKey::IntegerComparison {
                    ordered,
                    operands,
                    positive,
                });
            }
        } else {
            let view = comparison::structural_boolean_comparison_view(condition)?;
            comparison::machine_comparison_view(view.format, view.relation, view.operands, true)
        };
    let positive = match view.relation {
        Relation::NotEqual => {
            view.relation = Relation::Equal;
            !truth
        }
        Relation::LessEqual => {
            // a <= b is the negative polarity of b < a.
            view.relation = Relation::Less;
            view.operands.swap(0, 1);
            !truth
        }
        Relation::Equal | Relation::Less => truth,
    };
    Some(LiteralKey::Comparison(
        super::observation_comparisons::key(&view),
        positive,
    ))
}

fn literal(proposition: &Proposition, mut positive: bool) -> Literal {
    let mut body = proposition;
    while let Proposition::Not(inner) = body {
        positive = !positive;
        body = inner;
    }
    let proposition = match body {
        Proposition::ConditionIs(condition, truth) => {
            Proposition::condition_is(condition.clone(), *truth == positive)
        }
        _ if positive => body.clone(),
        _ => Proposition::Not(Box::new(body.clone())),
    };
    let identity = match &proposition {
        Proposition::ConditionIs(stored, truth) => comparison_key(stored, *truth),
        _ => None,
    }
    .unwrap_or_else(|| LiteralKey::Exact(proposition.clone()));
    Literal {
        proposition,
        identity,
    }
}

/// Whether `proposition` is, under negations, an algebraic equality
/// condition record, whose literal states it as `Equal`.
fn is_algebraic_condition_source(mut proposition: &Proposition) -> bool {
    while let Proposition::Not(inner) = proposition {
        proposition = inner;
    }
    matches!(
        proposition,
        Proposition::ConditionIs(condition, _)
            if condition.operand_view().algebraic_equality().is_some()
    )
}

fn constant(proposition: &Proposition) -> Option<bool> {
    match proposition {
        Proposition::ConditionIs(condition, truth) => {
            let literal = condition.operand_view().constant().or_else(|| {
                crate::kernel::proof::fact_reasoning::trivial_condition_value(condition)
            })?;
            Some(literal == *truth)
        }
        _ => None,
    }
}

fn falsehood() -> Proposition {
    Proposition::condition_is(crate::kernel::StoredConditionTerm::constant(false), true)
}

/// An equality of two observations of one written cell. Its exact endpoints
/// can select its guarded source in a proposition proof.
pub(in crate::kernel) fn is_read_version_equality(proposition: &Proposition) -> bool {
    let Proposition::ConditionIs(condition, true) = proposition else {
        return false;
    };
    let Some((_, crate::kernel::CompareRelation::Equal, operands)) = condition
        .producer_view()
        .comparison()
        .or_else(|| condition.operand_view().comparison())
    else {
        return false;
    };
    let [
        Some((left_point, left, left_kind)),
        Some((right_point, right, right_kind)),
    ] = operands.map(crate::kernel::MachineOperandView::written_read_point)
    else {
        return false;
    };
    left_point != right_point && left == right && left_kind == right_kind
}

impl Index {
    fn admit(&mut self, proposition: &Proposition) -> Vec<Proposition> {
        let fact = literal(proposition, true);
        if self.known.contains(&fact) {
            return Vec::new();
        }
        self.known = self.known.with_value(fact.clone());
        let mut derived = Vec::new();
        if self.known.contains(&literal(&fact.proposition, false)) {
            derived.push(falsehood());
        }
        // A raw algebraic equality condition's literal is its `Equal` form:
        // the same fact, already filed as that condition, not a consequence.
        if fact.proposition != *proposition && !is_algebraic_condition_source(proposition) {
            derived.push(fact.proposition.clone());
        }
        // This bucket is consumed, not rescanned on subsequent admissions.
        let watches = self.watches.get(&fact).cloned();
        if watches.is_some() {
            self.watches.remove(&fact);
        }
        let read_watches = if self.defer_guarded_reads {
            if self.guarded_read_watches.contains_key(&fact) {
                GUARDED_READ_SELECTION.set(GuardedReadSelection::Skipped);
            }
            None
        } else {
            let watches = self.guarded_read_watches.get(&fact).cloned();
            if watches.is_some() {
                self.guarded_read_watches.remove(&fact);
            }
            watches
        };
        for watches in watches.into_iter().chain(read_watches) {
            let excluded = literal(&fact.proposition, false);
            for id in watches.iter() {
                crate::instrumentation::record_deterministic_work(1);
                let Some(remaining) = self.clauses.get(id) else {
                    continue;
                };
                let remaining = remaining.without_value(&excluded);
                self.finish_clause(*id, remaining, &mut derived);
            }
        }
        // Negated disjunctions and implications have conjunctive consequences.
        // Do not descend through quantifiers or opaque atoms.
        match &fact.proposition {
            Proposition::And(left, right) => {
                derived.extend([left.as_ref().clone(), right.as_ref().clone()]);
            }
            Proposition::Not(body) => match body.as_ref() {
                Proposition::Or(left, right) => {
                    derived.extend([
                        literal(left, false).proposition,
                        literal(right, false).proposition,
                    ]);
                }
                Proposition::Implies(left, right) => {
                    derived.extend([left.as_ref().clone(), literal(right, false).proposition]);
                }
                Proposition::And(_, _) => self.register_clause(&fact.proposition, &mut derived),
                body => {
                    if let Some(components) =
                        crate::kernel::spec::sequence_nonmembership_components(body)
                    {
                        derived.extend(components);
                    } else if let Some(view) =
                        crate::kernel::spec::retained_sequence_equality_view(body)
                    {
                        derived.push(literal(&view, false).proposition);
                    }
                }
            },
            Proposition::Or(_, _) | Proposition::Implies(_, _) => {
                self.register_clause(&fact.proposition, &mut derived);
            }
            proposition => {
                if let Some(view) = crate::kernel::spec::sequence_membership_view(proposition) {
                    derived.push(view);
                } else if let Some(equalities) =
                    crate::kernel::spec::retained_sequence_equalities(proposition)
                {
                    derived.extend(equalities);
                }
            }
        }
        derived
    }

    fn register_clause(&mut self, source: &Proposition, derived: &mut Vec<Proposition>) {
        // Keep the exact children as well as the flat clause. For example,
        // A => (B => C) with A must publish the whole B => C, not merely
        // remember a clause that waits for B. Flattening additionally handles
        // conjunction guards and longer disjunctions in linear input work.
        let raw = match source {
            Proposition::Or(a, b) => vec![(a.as_ref(), true), (b.as_ref(), true)],
            Proposition::Implies(a, b) => vec![(a.as_ref(), false), (b.as_ref(), true)],
            Proposition::Not(body) => match body.as_ref() {
                Proposition::And(a, b) => vec![(a.as_ref(), false), (b.as_ref(), false)],
                _ => unreachable!("only a negated conjunction is a clause"),
            },
            _ => unreachable!("only Boolean clauses are registered"),
        };
        let guarded_read = match source {
            Proposition::Implies(_, consequent) if is_read_version_equality(consequent) => {
                Some(literal(consequent, true))
            }
            _ => None,
        };
        let raw = self.remaining_literals(raw, false);
        let flat = self.remaining_literals(vec![(source, true)], true);
        if let Some(remaining) = &raw {
            self.watch_clause(remaining.clone(), guarded_read.as_ref(), derived);
        }
        if flat != raw
            && let Some(remaining) = flat
        {
            self.watch_clause(remaining, guarded_read.as_ref(), derived);
        }
    }

    fn remaining_literals(
        &self,
        mut pending: Vec<(&Proposition, bool)>,
        flatten: bool,
    ) -> Option<PersistentSet<Literal>> {
        let mut remaining = PersistentSet::default();
        while let Some((proposition, positive)) = pending.pop() {
            crate::instrumentation::record_deterministic_work(1);
            match (proposition, positive) {
                (Proposition::Not(body), positive) if flatten => pending.push((body, !positive)),
                (Proposition::Or(left, right), true) if flatten => {
                    pending.extend([(left.as_ref(), true), (right.as_ref(), true)]);
                }
                (Proposition::And(left, right), false) if flatten => {
                    pending.extend([(left.as_ref(), false), (right.as_ref(), false)]);
                }
                (Proposition::Implies(left, right), true) if flatten => {
                    pending.extend([(left.as_ref(), false), (right.as_ref(), true)]);
                }
                _ => {
                    let entry = literal(proposition, positive);
                    if constant(&entry.proposition) == Some(true) || self.known.contains(&entry) {
                        return None;
                    }
                    if constant(&entry.proposition) != Some(false)
                        && !self.known.contains(&literal(&entry.proposition, false))
                    {
                        remaining = remaining.with_value(entry);
                    }
                }
            }
        }
        Some(remaining)
    }

    fn watch_clause(
        &mut self,
        remaining: PersistentSet<Literal>,
        guarded_read: Option<&Literal>,
        derived: &mut Vec<Proposition>,
    ) {
        let id = self.next_clause;
        self.next_clause += 1;
        if remaining.len() > 1 {
            let guarded_read = guarded_read.filter(|read| remaining.contains(read));
            for entry in remaining.iter() {
                let trigger = literal(&entry.proposition, false);
                let index = if guarded_read.is_some_and(|read| read != entry) {
                    &mut self.guarded_read_watches
                } else {
                    &mut self.watches
                };
                let watches = index.get(&trigger).cloned().unwrap_or_default();
                index.insert(trigger, watches.with_value(id));
            }
        }
        self.finish_clause(id, remaining, derived);
    }

    fn finish_clause(
        &mut self,
        id: u64,
        remaining: PersistentSet<Literal>,
        derived: &mut Vec<Proposition>,
    ) {
        match remaining.len() {
            0 => {
                self.clauses.remove(&id);
                derived.push(falsehood());
            }
            1 => {
                self.clauses.remove(&id);
                derived.push(
                    remaining
                        .last()
                        .expect("one remaining literal")
                        .proposition
                        .clone(),
                );
            }
            _ => self.clauses.insert(id, remaining),
        }
    }
}

impl PureFactContext {
    pub(in crate::kernel) fn deferring_guarded_read_equalities(mut self) -> Self {
        self.exact_propagation.defer_guarded_reads =
            GUARDED_READ_SELECTION.get() != GuardedReadSelection::Eager;
        self
    }

    pub(crate) fn has_guarded_read_watches(&self) -> bool {
        !self.exact_propagation.guarded_read_watches.is_empty()
    }

    /// The already constructed Boolean output since an ancestor checkpoint.
    /// Traverses only the appended suffix, never the older fact context.
    pub(crate) fn propagation_consequences_since(&self, ancestor: &Self) -> Vec<Arc<Proposition>> {
        self.exact_propagation
            .consequences
            .0
            .suffix_since(&ancestor.exact_propagation.consequences.0)
            .expect("fact admission extends its propagation lineage")
    }

    /// Construct consequences from the newly admitted fact and previously
    /// admitted clauses. Re-entering normal admission maintains all existing
    /// fact/equality/consulted-premise projections, without rechecking the inference.
    pub(super) fn admit_exact_propagation(&mut self, proposition: Proposition) {
        self.admit_shared_exact_propagation(Arc::new(proposition));
    }

    pub(super) fn admit_shared_exact_propagation(&mut self, proposition: Arc<Proposition>) {
        self.exact_propagation.pending.push_back(proposition);
        if self.exact_propagation.draining {
            return;
        }
        self.exact_propagation.draining = true;
        while let Some(fact) = self.exact_propagation.pending.pop_front() {
            for consequence in self.exact_propagation.admit(&fact) {
                let consequence = Arc::new(consequence);
                if !self.contains_assumed_exact(&consequence) {
                    self.exact_propagation
                        .consequences
                        .0
                        .push(consequence.clone());
                }
                let context = std::mem::take(self);
                *self = context.assume_shared_proposition(consequence);
            }
        }
        self.exact_propagation.draining = false;
    }
}

#[cfg(test)]
mod tests;
