//! Difference logic over the path's integer facts: a persistent graph of
//! constraints `x - y <= c` with a constant interval on every node, extended
//! fact by fact and queried by reading bounds and edges.
//!
//! Nodes are `(domain, term)` pairs whose values are mathematical integers,
//! so values of different widths can be related. A constant is never a node:
//! a bound `x <= 4` narrows `x`'s interval instead of joining `x` to a node
//! `4`, so facts about unrelated values never meet at a shared constant. A
//! term `x + k` is linked to `x` only once `x`'s interval shows the sum
//! cannot wrap in its domain.
//!
//! Insertion checks the new edge for a negative cycle among the nodes it
//! reaches, then propagates intervals from the edge's endpoints. Its work
//! is the component the edge joins, not the graph. A query compares stored
//! intervals and, between two nodes, reads the shortest path inside the
//! source's component. Every answer follows from the inserted facts by
//! difference logic; a contradictory graph answers only that an overflow is
//! absent, which holds vacuously on a dead path.
//!
//! See "Condition decisions in simple checking" in
//! `docs/internals/verification-efficiency.md`.

use crate::kernel::MachineIntegerType;
use crate::kernel::binary_term;
use crate::kernel::integer_exclusions::ExcludedIntegers;
use crate::kernel::{Address, AddressOffset, OldConditionTerm, OldMachineTerm};
use crate::kernel::{CompareRelation, OverflowOperation};
use crate::kernel::{MachineBinaryOp, MachineUnaryOp};
use crate::kernel::{MachineCastSpelling, cast_term};
use crate::kernel::{OffsetTree, OffsetView};
use crate::kernel::{
    bits32_constant, constant_i64, constant_u32, constant_u64, int32_constant, int64_constant,
    native_constant, uint64_constant,
};
use crate::persistent::PersistentMap;

mod operand_views;
use crate::kernel::MachineOperandView as V;
use crate::kernel::assumptions::checked_scalar_facts::ScalarOperandKey as OperandKey;
use operand_views::{
    constant_view, link_parts_view, narrow_cast_view, sign_flip_view, word_mask_view,
};

/// Read an Integer observation or a stored narrow machine predicate before
/// widening its operands for the graph. Native predicates keep their existing
/// admission rules.
fn stored_graph_comparison(
    field: &crate::kernel::StoredConditionTerm,
    value: bool,
) -> Option<crate::kernel::machine_integer::comparison::NativeComparisonView<'_>> {
    use crate::kernel::machine_integer::comparison::{
        comparison_field_view, native_comparison_view,
    };
    let producer = field.producer_view();
    if let crate::kernel::BooleanOperandView::Shared(_) = producer
        && producer.comparison().is_some_and(|(format, relation, _)| {
            format.format().bits() < 32
                || format == MachineIntegerType::Int32
                || (format == MachineIntegerType::UInt32
                    && relation != crate::kernel::CompareRelation::Equal)
        })
    {
        return comparison_field_view(producer, value);
    }
    native_comparison_view(producer, value)
}

fn order_domain(format: MachineIntegerType) -> Option<Domain> {
    Some(match format {
        MachineIntegerType::Int32 => Domain::Int32,
        MachineIntegerType::UInt32 => Domain::UInt32,
        MachineIntegerType::Int64 => Domain::Int64,
        MachineIntegerType::UInt64 => Domain::UInt64,
        _ => return None,
    })
}

/// The integer domain a node's value ranges over.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum Domain {
    Int32,
    Int64,
    UInt64,
    /// A 32-bit word read as unsigned. Its node is paired with the word's
    /// `Int32` node (`readings`).
    UInt32,
    /// An 8- or 16-bit value of its own format, whose range is the
    /// format's. A narrow value is ordered through its 32-bit widening,
    /// which links to it here ([`link_parts`]).
    Narrow(MachineIntegerType),
}

impl Domain {
    fn range(self) -> (i128, i128) {
        match self {
            Domain::Int32 => (i128::from(i32::MIN), i128::from(i32::MAX)),
            Domain::Int64 => (i128::from(i64::MIN), i128::from(i64::MAX)),
            Domain::UInt64 => (0, i128::from(u64::MAX)),
            Domain::UInt32 => (0, i128::from(u32::MAX)),
            Domain::Narrow(format) => {
                let bits = format.format().bits();
                if format.format().is_signed() {
                    (-(1 << (bits - 1)), (1 << (bits - 1)) - 1)
                } else {
                    (0, (1 << bits) - 1)
                }
            }
        }
    }
}

type NodeId = u32;

/// `2^32`, the distance between a negative 32-bit word's signed and
/// unsigned readings.
const UNSIGNED32_MODULUS: i128 = 1 << 32;

/// A value as `node + offset`, or the constant `offset` when `node` is
/// `None`.
type Affine = (Option<NodeId>, i128);

/// A link a node waits for: `node = base + offset` once `base`'s interval
/// shows the value stays in `domain` (and is non-negative, for a conversion
/// that keeps only non-negative values).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct PendingLink {
    offset: i128,
    domain: Domain,
    nonnegative: bool,
}

#[derive(Clone, Default)]
pub(crate) struct DifferenceGraph {
    shared_queries: operand_views::cache::SharedQueryCache,
    nodes: PersistentMap<(Domain, OldMachineTerm), NodeId>,
    /// Stable node/offset names justified when each shared operand is admitted.
    operand_affines: PersistentMap<(Domain, OperandKey), Affine>,
    /// Native-only contexts need no syntax bridge on a native query miss.
    has_shared_admissions: bool,
    domains: PersistentMap<NodeId, Domain>,
    /// Tightened intervals; a node absent here ranges over its domain.
    bounds: PersistentMap<NodeId, (i128, i128)>,
    /// `from -> to -> w`: `to - from <= w`, the least `w` inserted.
    out_edges: PersistentMap<NodeId, PersistentMap<NodeId, i128>>,
    in_edges: PersistentMap<NodeId, PersistentMap<NodeId, i128>>,
    /// `base -> node -> link`: links waiting on `base`'s interval.
    pending: PersistentMap<NodeId, PersistentMap<NodeId, PendingLink>>,
    /// Excluded values by node. Tightening an interval jumps past a run
    /// touching an endpoint.
    excluded: PersistentMap<NodeId, ExcludedIntegers>,
    /// `node -> (x, t)` for each `t = x ^ MIN` whose sign case is still
    /// open, under both `x` and `t`: `t` is `x + MIN` when `x >= 0` and
    /// `x - MIN` when `x < 0`, so the sign of either decides the link.
    flips: PersistentMap<NodeId, (NodeId, NodeId)>,
    /// `node -> (s, u)` for each 32-bit word with an `Int32` node `s` and a
    /// `UInt32` node `u` whose sign case is still open, under both: `u` is
    /// `s` when `s >= 0` and `s + 2^32` when `s < 0`, so the sign of `s`, or
    /// which half of the unsigned range `u` lies in, decides the link.
    readings: PersistentMap<NodeId, (NodeId, NodeId)>,
    /// Nodes whose bound was not pushed along all their edges
    /// (`EDGE_LIMIT`): a neighbour's stored interval may miss it, so reads
    /// pull from these nodes.
    truncated: crate::persistent::PersistentSet<NodeId>,
    /// Each narrow integer cast's node and its operand's: `t ≡ v (mod m)`
    /// with `v` in the source type's range, linked as `t = v - k·m` once the
    /// two intervals leave one `k` (`resolve_casts`).
    cast_links: PersistentMap<NodeId, CastLink>,
    /// The casts waiting on each operand node.
    casts_of: PersistentMap<NodeId, crate::persistent::PersistentSet<NodeId>>,
    /// Known low bits of 64-bit values (`Residues`): alignment and tag
    /// facts such as `addr & 7 == 0`.
    residues: Residues,
    /// Pointer equality facts: a union-find over the pointer terms they
    /// name (`pointer_ids`, `pointer_parent`, `pointer_size`), with each
    /// class root's known-unequal pointers, so `p == null` and `q != null`
    /// give `p != q`.
    pointers: PointerClasses,
    /// Overflow conditions recorded false (`OverflowKey`).
    no_overflow: crate::persistent::PersistentSet<OverflowKey>,
    contradictory: bool,
    next: NodeId,
}

/// How many edges one bound's propagation, one cycle check, one path query
/// or one interval read follows, and how many waiting links one bound
/// examines. Past it the graph stays sound and answers less: a stored bound
/// is still true, only looser, and an unseen cycle leaves a dead path
/// undetected. A value many others are bounded by (an array length) then
/// costs the same however many there are.
pub(crate) const EDGE_LIMIT: usize = 32;

/// Charges and, in test builds, counts one unit of graph work.
fn charge() {
    crate::instrumentation::record_deterministic_work(1);
    #[cfg(test)]
    tests::GRAPH_WORK.with(|work| work.set(work.get() + 1));
}

impl DifferenceGraph {
    pub(crate) fn new() -> Self {
        Self::default()
    }

    /// Whether the inserted facts contradict each other.
    #[cfg(test)]
    pub(crate) fn is_contradictory(&self) -> bool {
        self.contradictory
    }

    fn domain(&self, node: NodeId) -> Domain {
        *self.domains.get(&node).expect("a node has a domain")
    }

    fn interval(&self, node: NodeId) -> (i128, i128) {
        self.bounds
            .get(&node)
            .copied()
            .unwrap_or_else(|| self.domain(node).range())
    }

    /// `node`'s stored interval narrowed by one hop from neighbours whose
    /// bound the bounded propagation did not push to it (`truncated`):
    /// `node - p <= w` bounds `node <= hi(p) + w`, and `s - node <= w`
    /// bounds `node >= lo(s) - w`. With no truncated push it is the stored
    /// interval.
    fn read_interval(&self, node: NodeId) -> (i128, i128) {
        self.read_interval_observed(node, |_| {})
    }

    fn read_interval_observed(
        &self,
        node: NodeId,
        mut observe: impl FnMut(NodeId),
    ) -> (i128, i128) {
        observe(node);
        let (mut low, mut high) = self.interval(node);
        if self.truncated.is_empty() {
            return (low, high);
        }
        if let Some(edges) = self.in_edges.get(&node) {
            for (previous, weight) in edges.iter().take(EDGE_LIMIT) {
                charge();
                observe(*previous);
                if self.truncated.contains(previous) {
                    high = high.min(self.interval(*previous).1.saturating_add(*weight));
                }
            }
        }
        if let Some(edges) = self.out_edges.get(&node) {
            for (next, weight) in edges.iter().take(EDGE_LIMIT) {
                charge();
                observe(*next);
                if self.truncated.contains(next) {
                    low = low.max(self.interval(*next).0.saturating_sub(*weight));
                }
            }
        }
        (low, high)
    }

    fn affine_interval(&self, (node, offset): Affine) -> (i128, i128) {
        match node {
            None => (offset, offset),
            Some(node) => {
                let (low, high) = self.read_interval(node);
                (low + offset, high + offset)
            }
        }
    }

    /// Records a true or false condition fact. A fact difference logic does
    /// not express is ignored.
    pub(in crate::kernel) fn assume_stored_condition(
        &mut self,
        field: &crate::kernel::StoredConditionTerm,
        value: bool,
    ) {
        if let Some((format, operation, operands)) = field.producer_view().overflow() {
            self.assume_overflow_operands(format, operation, operands, value);
            return;
        }
        if let Some(view) = stored_graph_comparison(field, value) {
            if view.format.format().bits() < 32 {
                if view.relation == crate::kernel::machine_integer::Relation::Equal
                    && self.alias_equality_views(
                        view.format,
                        view.operands[0].operand_view(),
                        view.operands[1].operand_view(),
                    )
                {
                    return;
                }
                self.assume_comparison_view(&view.widened().expect("narrow comparison"));
            } else {
                self.assume_comparison_view(&view);
            }
        } else if let Some(written) = field.try_old_form() {
            self.assume_condition(written, value);
        }
    }

    pub(in crate::kernel) fn assume_overflow_operands(
        &mut self,
        format: MachineIntegerType,
        operation: OverflowOperation,
        operands: [V<'_>; 2],
        value: bool,
    ) {
        if let Some(overflow) = GraphOverflow::new(format, operation, operands) {
            self.assume_overflow(overflow, value);
        }
    }

    pub(crate) fn assume_condition(&mut self, condition: &OldConditionTerm, value: bool) {
        if let Some(widened) =
            crate::kernel::machine_integer::comparison::narrow_comparison_as_int32(condition.into())
        {
            self.assume_stored_condition(&widened, value);
            return;
        }
        if let OldConditionTerm::PointerEqual(a, b) = condition {
            if value {
                self.assume_stored_condition(
                    &OldConditionTerm::address_equal(a.address().clone(), b.address().clone()),
                    true,
                );
            }
            return;
        }
        if let OldConditionTerm::AddressEqual(a, b) = condition {
            if !self.pointers.assume(a, b, value) {
                self.contradictory = true;
            }
            return;
        }
        if let Some(equality) = offset_equality(condition) {
            self.assume_stored_condition(&equality, value);
            return;
        }
        if let Some(view) =
            crate::kernel::machine_integer::comparison::comparison_view(condition, value)
            && self.assume_comparison_view(&view)
        {
            return;
        }
        for (domain, lower, upper, strict) in condition_orders(condition, value) {
            if self.contradictory {
                return;
            }
            let lower = self.affine(domain, lower);
            let upper = self.affine(domain, upper);
            // lower - upper <= -strict
            self.constrain(upper, lower, -i128::from(strict));
        }
    }

    fn assume_comparison_view(
        &mut self,
        view: &crate::kernel::machine_integer::comparison::NativeComparisonView<'_>,
    ) -> bool {
        if matches!(
            view.format,
            MachineIntegerType::Int32
                | MachineIntegerType::UInt32
                | MachineIntegerType::Int64
                | MachineIntegerType::UInt64
        ) && matches!(
            view.relation,
            crate::kernel::machine_integer::Relation::Equal
                | crate::kernel::machine_integer::Relation::NotEqual
        ) {
            let [a, b] = view
                .operands
                .each_ref()
                .map(|operand| operand.operand_view());
            if view.relation == crate::kernel::machine_integer::Relation::NotEqual {
                self.exclude_views(view.format, a, b);
                return true;
            }
            if view.format.format().bits() == 64 {
                self.residues.assume_equal_views(a, b);
            }
            if self.alias_equality_views(view.format, a, b) {
                return true;
            }
            for &domain in equality_domains(view.format) {
                if self.contradictory {
                    return true;
                }
                let a = self.affine_view(domain, a);
                let b = self.affine_view(domain, b);
                self.constrain(a, b, 0);
                self.constrain(b, a, 0);
            }
            return true;
        }
        if matches!(
            view.relation,
            crate::kernel::machine_integer::Relation::Less
                | crate::kernel::machine_integer::Relation::LessEqual
        ) && let Some(domain) = order_domain(view.format)
        {
            if self.contradictory {
                return true;
            }
            let lower = self.affine_view(domain, view.operands[0].operand_view());
            let upper = self.affine_view(domain, view.operands[1].operand_view());
            self.constrain(
                upper,
                lower,
                -i128::from(view.relation == crate::kernel::machine_integer::Relation::Less),
            );
            return true;
        }
        false
    }

    fn exclude_views(&mut self, format: MachineIntegerType, a: V<'_>, b: V<'_>) {
        if let (V::Old(a), V::Old(b)) = (a, b) {
            return self.exclude(format, a, b);
        }
        for &domain in equality_domains(format) {
            let (term, value) = match (constant_view(domain, a), constant_view(domain, b)) {
                (None, Some(value)) => (a, value),
                (Some(value), None) => (b, value),
                _ => continue,
            };
            let (Some(node), offset) = self.affine_view(domain, term) else {
                continue;
            };
            self.exclude_value(node, value - offset);
        }
    }

    fn alias_equality_views(&mut self, format: MachineIntegerType, a: V<'_>, b: V<'_>) -> bool {
        if let (V::Old(a), V::Old(b)) = (a, b) {
            return self.alias_equality(format, a, b);
        }
        let domains = equality_domains(format);
        let fresh = |graph: &Self, term| {
            domains.iter().all(|&domain| {
                constant_view(domain, term).is_none()
                    && link_parts_view(domain, term).is_none()
                    && graph.lookup_operand(domain, term).is_none()
                    && !graph.operand_affines.contains_key(&(
                        domain,
                        OperandKey::for_format(operand_views::format(domain), term),
                    ))
            })
        };
        let (new, existing) = if fresh(self, a) {
            (a, b)
        } else if fresh(self, b) {
            (b, a)
        } else {
            return false;
        };
        let targets = domains
            .iter()
            .map(|&domain| (domain, self.affine_view(domain, existing)))
            .collect::<Vec<_>>();
        if targets
            .iter()
            .any(|(_, (node, offset))| node.is_none() || *offset != 0)
        {
            return false;
        }
        for (domain, (node, _)) in targets {
            charge();
            let node = node.expect("checked above");
            if let Some(atom) = new.variable().copied().map(OldMachineTerm::Variable) {
                self.nodes.insert((domain, atom.clone()), node);
                self.index_operand_node(domain, &atom, node);
            } else if let V::Old(term) = new {
                self.nodes.insert((domain, term.clone()), node);
                self.index_operand_node(domain, term, node);
            } else {
                self.has_shared_admissions = true;
                self.invalidate_operand(domain, new);
                self.operand_affines.insert(
                    (
                        domain,
                        OperandKey::for_format(operand_views::format(domain), new),
                    ),
                    (Some(node), 0),
                );
            }
        }
        true
    }

    /// Records `a != b` when one side is a constant and the other a node
    /// plus an offset: the node excludes one value, and its interval steps
    /// off that value if it is an end.
    fn exclude(&mut self, format: MachineIntegerType, a: &OldMachineTerm, b: &OldMachineTerm) {
        let domains = equality_domains(format);
        for domain in domains {
            let (term, value) = match (constant(*domain, a), constant(*domain, b)) {
                (None, Some(value)) => (a, value),
                (Some(value), None) => (b, value),
                _ => continue,
            };
            let (Some(node), offset) = self.affine(*domain, term) else {
                continue;
            };
            self.exclude_value(node, value - offset);
        }
    }

    fn exclude_value(&mut self, node: NodeId, value: i128) {
        charge();
        let mut excluded = self.excluded.get(&node).cloned().unwrap_or_default();
        excluded.insert(value);
        self.excluded.insert(node, excluded);
        self.tighten(node, None, None);
    }

    /// Whether the facts exclude a zero `divisor`: its interval lies above
    /// zero, or `divisor != 0` was recorded. A remainder or quotient by a
    /// divisor that may be zero is an opaque value and bounds nothing.
    fn nonzero_divisor(&self, domain: Domain, divisor: &OldMachineTerm) -> bool {
        self.term_interval(domain, divisor).0 >= 1
            || matches!(
                self.resolve(domain, divisor),
                Some((Some(node), offset)) if self.excludes(node, -offset)
            )
    }

    /// Whether `node != value` was recorded.
    fn excludes(&self, node: NodeId, value: i128) -> bool {
        self.excluded
            .get(&node)
            .is_some_and(|excluded| excluded.containing(value).is_some())
    }

    /// Records a true equality between a term the graph has no node for and
    /// another value by naming that value's node for the new term, instead
    /// of joining two nodes by a pair of edges. Every term equated to one
    /// value is then that value's node, so a value with many names stays one
    /// node and its component does not grow with them. Declines (returns
    /// `false`) when neither side is such a term, or when the new term is a
    /// sum or conversion whose own link it would lose.
    fn alias_equality(
        &mut self,
        format: MachineIntegerType,
        a: &OldMachineTerm,
        b: &OldMachineTerm,
    ) -> bool {
        let domains = equality_domains(format);
        let fresh = |graph: &Self, term: &OldMachineTerm| {
            domains.iter().all(|domain| {
                constant(*domain, term).is_none()
                    && link_parts(*domain, term).is_none()
                    && !graph.nodes.contains_key(&(*domain, term.clone()))
                    && graph.shared_coordinate_for_native(*domain, term).is_none()
            })
        };
        let (new, existing) = if fresh(self, a) {
            (a, b)
        } else if fresh(self, b) {
            (b, a)
        } else {
            return false;
        };
        let targets = domains
            .iter()
            .map(|domain| (*domain, self.affine(*domain, existing)))
            .collect::<Vec<_>>();
        if targets
            .iter()
            .any(|(_, (node, offset))| node.is_none() || *offset != 0)
        {
            // A constant, or an offset from a node: the ordinary edges say it.
            return false;
        }
        for (domain, (node, _)) in targets {
            charge();
            self.nodes
                .insert((domain, new.clone()), node.expect("checked above"));
            self.index_operand_node(domain, new, node.expect("checked above"));
        }
        true
    }

    /// `to - from <= weight`.
    fn constrain(&mut self, from: Affine, to: Affine, weight: i128) {
        // (to.node + to.offset) - (from.node + from.offset) <= weight
        let weight = weight - to.1 + from.1;
        match (from.0, to.0) {
            (None, None) => {
                if 0 > weight {
                    self.contradictory = true;
                }
            }
            (None, Some(to)) => self.tighten(to, None, Some(weight)),
            (Some(from), None) => self.tighten(from, Some(-weight), None),
            (Some(from), Some(to)) if from == to => {
                if weight < 0 {
                    self.contradictory = true;
                }
            }
            (Some(from), Some(to)) => self.add_edge(from, to, weight),
        }
    }

    fn add_edge(&mut self, from: NodeId, to: NodeId, weight: i128) {
        if self
            .out_edges
            .get(&from)
            .and_then(|edges| edges.get(&to))
            .is_some_and(|existing| *existing <= weight)
        {
            return;
        }
        // A path `to -> from` shorter than `-weight` closes a negative cycle.
        if self
            .shortest_from(to)
            .get(&from)
            .is_some_and(|distance| distance + weight < 0)
        {
            self.contradictory = true;
            return;
        }
        self.shared_queries
            .invalidate(operand_views::cache::Read::Node(from));
        self.shared_queries
            .invalidate(operand_views::cache::Read::Node(to));
        let out = self.out_edges.get(&from).cloned().unwrap_or_default();
        self.out_edges.insert(from, out.with_inserted(to, weight));
        let incoming = self.in_edges.get(&to).cloned().unwrap_or_default();
        self.in_edges
            .insert(to, incoming.with_inserted(from, weight));
        let (_, from_high) = self.interval(from);
        let (to_low, _) = self.interval(to);
        self.tighten(to, None, Some(from_high.saturating_add(weight)));
        self.tighten(from, Some(to_low.saturating_sub(weight)), None);
    }

    /// Narrows `node`'s interval and propagates along its edges: a lower
    /// upper bound flows forward (`m - n <= w` bounds `m <= hi(n) + w`), a
    /// higher lower bound backward (`n - p <= w` bounds `p >= lo(n) - w`).
    fn tighten(&mut self, node: NodeId, low: Option<i128>, high: Option<i128>) {
        let mut work = vec![(node, low, high)];
        // Edges this propagation may still follow (`EDGE_LIMIT`).
        let mut budget = EDGE_LIMIT;
        while let Some((node, low, high)) = work.pop() {
            if self.contradictory {
                return;
            }
            charge();
            let (old_low, old_high) = self.interval(node);
            let mut new_low = low.map_or(old_low, |low| low.max(old_low));
            let mut new_high = high.map_or(old_high, |high| high.min(old_high));
            if new_low <= new_high
                && let Some(excluded) = self.excluded.get(&node)
            {
                if let Some((_, end)) = excluded.containing(new_low) {
                    charge();
                    if end >= new_high {
                        self.contradictory = true;
                        return;
                    }
                    new_low = end + 1;
                }
                if let Some((start, _)) = excluded.containing(new_high) {
                    charge();
                    // The new lower bound is allowed, so this run starts
                    // strictly above it.
                    new_high = start - 1;
                }
            }
            if (new_low, new_high) == (old_low, old_high) {
                continue;
            }
            if new_low > new_high {
                self.contradictory = true;
                return;
            }
            self.bounds.insert(node, (new_low, new_high));
            self.shared_queries
                .invalidate(operand_views::cache::Read::Node(node));
            if new_high < old_high
                && let Some(edges) = self.out_edges.get(&node)
            {
                if edges.len() > budget {
                    if self.truncated.is_empty() {
                        self.shared_queries
                            .invalidate(operand_views::cache::Read::Truncation);
                    }
                    self.truncated = self.truncated.with_value(node);
                }
                for (next, weight) in edges.iter().take(budget) {
                    budget -= 1;
                    work.push((*next, None, Some(new_high.saturating_add(*weight))));
                }
            }
            if new_low > old_low
                && let Some(edges) = self.in_edges.get(&node)
            {
                if edges.len() > budget {
                    if self.truncated.is_empty() {
                        self.shared_queries
                            .invalidate(operand_views::cache::Read::Truncation);
                    }
                    self.truncated = self.truncated.with_value(node);
                }
                for (previous, weight) in edges.iter().take(budget) {
                    budget -= 1;
                    work.push((*previous, Some(new_low.saturating_sub(*weight)), None));
                }
            }
            self.resolve_pending(node);
            self.resolve_flip(node);
            self.resolve_reading(node);
            self.resolve_casts(node);
        }
    }

    /// Settles the sign case of the word `node` reads, as `Int32` and as
    /// `UInt32`, if either interval now decides it: a known sign of the
    /// signed reading links the two, and an unsigned reading below or above
    /// `2^31` bounds the signed one, whose tightening links them in turn.
    fn resolve_reading(&mut self, node: NodeId) {
        let Some((signed, unsigned)) = self.readings.get(&node).copied() else {
            return;
        };
        charge();
        let (signed_low, signed_high) = self.interval(signed);
        let offset = if signed_low >= 0 {
            Some(0)
        } else if signed_high < 0 {
            Some(UNSIGNED32_MODULUS)
        } else {
            None
        };
        if let Some(offset) = offset {
            self.readings.remove(&signed);
            self.readings.remove(&unsigned);
            // unsigned = signed + offset
            self.constrain((Some(signed), 0), (Some(unsigned), 0), offset);
            self.constrain((Some(unsigned), 0), (Some(signed), 0), -offset);
            return;
        }
        let (low, high) = self.interval(unsigned);
        if high <= i128::from(i32::MAX) {
            self.tighten(signed, Some(0), None);
        } else if low > i128::from(i32::MAX) {
            self.tighten(signed, None, Some(-1));
        }
    }

    /// Settles the sign case of the `x ^ MIN` pair `node` belongs to, if
    /// either side's interval now decides it: a known sign of `x` links `t`
    /// to `x`, and a known sign of `t` bounds `x`, whose tightening links
    /// them in turn.
    fn resolve_flip(&mut self, node: NodeId) {
        let Some((base, flipped)) = self.flips.get(&node).copied() else {
            return;
        };
        charge();
        let min = self.domain(flipped).range().0;
        let (base_low, base_high) = self.interval(base);
        let offset = if base_low >= 0 {
            Some(min)
        } else if base_high < 0 {
            Some(-min)
        } else {
            None
        };
        if let Some(offset) = offset {
            self.flips.remove(&base);
            self.flips.remove(&flipped);
            // flipped = base + offset
            self.constrain((Some(base), 0), (Some(flipped), 0), offset);
            self.constrain((Some(flipped), 0), (Some(base), 0), -offset);
            return;
        }
        let (low, high) = self.interval(flipped);
        if high < 0 {
            self.tighten(base, Some(0), None);
        } else if low >= 0 {
            self.tighten(base, None, Some(-1));
        }
    }

    /// Links each cast `node` belongs to, as operand or as cast, whose two
    /// intervals now leave a single multiple of the modulus between them.
    fn resolve_casts(&mut self, node: NodeId) {
        let mut casts: Vec<NodeId> = self
            .casts_of
            .get(&node)
            .map(|casts| casts.iter().copied().take(EDGE_LIMIT).collect())
            .unwrap_or_default();
        if self.cast_links.contains_key(&node) {
            casts.push(node);
        }
        for cast in casts {
            charge();
            let Some(link) = self.cast_links.get(&cast).copied() else {
                continue;
            };
            let (v_low, v_high) = self.interval(link.base);
            if v_low < link.source.0 || v_high > link.source.1 {
                continue;
            }
            let (t_low, t_high) = self.interval(cast);
            // v - t = k·m with both in their intervals.
            let k_low = -((t_high - v_low).div_euclid(link.modulus));
            let k_high = (v_high - t_low).div_euclid(link.modulus);
            if k_low != k_high {
                continue;
            }
            self.cast_links.remove(&cast);
            if let Some(waiting) = self.casts_of.get(&link.base).cloned() {
                let waiting = waiting.without_value(&cast);
                if waiting.is_empty() {
                    self.casts_of.remove(&link.base);
                } else {
                    self.casts_of.insert(link.base, waiting);
                }
            }
            // cast = base - k·m
            let offset = -k_low * link.modulus;
            self.constrain((Some(link.base), 0), (Some(cast), 0), offset);
            self.constrain((Some(cast), 0), (Some(link.base), 0), -offset);
        }
    }

    /// Adds every link waiting on `base` whose value now provably stays in
    /// its domain.
    fn resolve_pending(&mut self, base: NodeId) {
        let Some(waiting) = self.pending.get(&base).cloned() else {
            return;
        };
        let (low, high) = self.interval(base);
        let mut remaining = waiting.clone();
        let mut linked = Vec::new();
        for (node, link) in waiting.iter().take(EDGE_LIMIT) {
            charge();
            if link_fits((low, high), link.offset, link.domain, link.nonnegative) {
                remaining = remaining.without_key(node);
                linked.push((*node, link.offset));
            }
        }
        if remaining.is_empty() {
            self.pending.remove(&base);
        } else {
            self.pending.insert(base, remaining);
        }
        for (node, offset) in linked {
            // node = base + offset
            self.constrain((Some(base), 0), (Some(node), 0), offset);
            self.constrain((Some(node), 0), (Some(base), 0), -offset);
        }
    }

    /// Shortest distances from `source` over at most `EDGE_LIMIT` edges it
    /// reaches (`distance[v]` bounds `v - source`). The caller has excluded
    /// negative cycles it could see, and the limit ends the relaxation in
    /// any case.
    fn shortest_from(&self, source: NodeId) -> std::collections::BTreeMap<NodeId, i128> {
        self.shortest_from_observed(source, |_| {})
    }

    fn shortest_from_observed(
        &self,
        source: NodeId,
        mut observe: impl FnMut(NodeId),
    ) -> std::collections::BTreeMap<NodeId, i128> {
        let mut distance = std::collections::BTreeMap::from([(source, 0i128)]);
        // First in, first out: with negative weights a stack can revisit a
        // node exponentially often; a queue relaxes in rounds.
        let mut work = std::collections::VecDeque::from([source]);
        let mut budget = EDGE_LIMIT;
        while let Some(node) = work.pop_front() {
            observe(node);
            let Some(edges) = self.out_edges.get(&node) else {
                continue;
            };
            let base = distance[&node];
            for (next, weight) in edges.iter() {
                if budget == 0 {
                    // Each distance found is a real path's length, so a
                    // partial walk still bounds every node it reached.
                    return distance;
                }
                budget -= 1;
                charge();
                let candidate = base + weight;
                if distance.get(next).is_none_or(|known| candidate < *known) {
                    distance.insert(*next, candidate);
                    work.push_back(*next);
                }
            }
        }
        distance
    }

    fn affine(&mut self, domain: Domain, term: &OldMachineTerm) -> Affine {
        self.affine_view(domain, V::Old(term))
    }

    fn lookup_operand(&self, domain: Domain, term: V<'_>) -> Option<NodeId> {
        match term {
            V::Old(written) => self.nodes.get(&(domain, written.clone())).copied(),
            V::Shared(_) => self
                .operand_affines
                .get(&(
                    domain,
                    OperandKey::for_format(operand_views::format(domain), term),
                ))
                .and_then(|(node, offset)| (*offset == 0).then_some(*node).flatten()),
        }
    }

    /// The node for `term`, created with its pending links when new.
    fn node_view(&mut self, domain: Domain, term: V<'_>) -> NodeId {
        if let Some(node) = self.lookup_operand(domain, term) {
            return node;
        }
        let node = self.next;
        self.next += 1;
        match term {
            V::Old(written) => {
                self.nodes.insert((domain, written.clone()), node);
                self.index_operand_node(domain, written, node);
            }
            V::Shared(_) => {
                let key = OperandKey::for_format(operand_views::format(domain), term);
                self.invalidate_operand(domain, term);
                self.operand_affines.insert((domain, key), (Some(node), 0));
            }
        }
        self.domains.insert(node, domain);
        // Intrinsic mask bounds belong to the node when it is introduced,
        // so excluding one endpoint can tighten the maintained interval.
        // Inspect only the selected term and its literal mask.
        if matches!(domain, Domain::Int32 | Domain::UInt32)
            && let Some((mask, _)) = word_mask_view(term)
            && (domain == Domain::UInt32 || mask <= i128::from(i32::MAX))
        {
            self.tighten(node, Some(0), Some(mask));
        }
        if let Some((value, source, destination, modulus)) = narrow_cast_view(domain, term) {
            // A cast's value is always in its destination's range.
            self.tighten(node, Some(destination.0), Some(destination.1));
            if let (Some(base), 0) = self.affine_view(Domain::Int32, value) {
                self.cast_links.insert(
                    node,
                    CastLink {
                        base,
                        source,
                        modulus,
                    },
                );
                let waiting = self.casts_of.get(&base).cloned().unwrap_or_default();
                self.casts_of.insert(base, waiting.with_value(node));
                self.resolve_casts(node);
            }
        }
        if let Some(base) = sign_flip_view(domain, term) {
            match self.affine_view(domain, base) {
                (None, value) => {
                    let value = flip_sign(domain, value);
                    self.tighten(node, Some(value), Some(value));
                }
                (Some(base), 0) => {
                    self.flips.insert(base, (base, node));
                    self.flips.insert(node, (base, node));
                    self.resolve_flip(node);
                }
                // An offset base keeps the term opaque.
                (Some(_), _) => {}
            }
        }
        if domain == Domain::UInt32 {
            match self.affine_view(Domain::Int32, term) {
                (None, value) => {
                    let value = value.rem_euclid(UNSIGNED32_MODULUS);
                    self.tighten(node, Some(value), Some(value));
                }
                (Some(signed), 0) => {
                    self.readings.insert(signed, (signed, node));
                    self.readings.insert(node, (signed, node));
                    self.resolve_reading(node);
                }
                // An offset signed reading keeps the word opaque.
                (Some(_), _) => {}
            }
        }
        if let Some((base_domain, base, offset, nonnegative)) = link_parts_view(domain, term) {
            let base = self.affine_view(base_domain, base);
            match base {
                (None, constant) => {
                    // A constant base: the value is known when it fits.
                    let (min, max) = domain.range();
                    let value = constant + offset;
                    if value >= min && value <= max && (!nonnegative || constant >= 0) {
                        self.tighten(node, Some(value), Some(value));
                    }
                }
                (Some(base_node), base_offset) => {
                    let waiting = self.pending.get(&base_node).cloned().unwrap_or_default();
                    self.pending.insert(
                        base_node,
                        waiting.with_inserted(
                            node,
                            PendingLink {
                                offset: offset + base_offset,
                                domain,
                                nonnegative,
                            },
                        ),
                    );
                    self.resolve_pending(base_node);
                }
            }
        }
        node
    }

    /// `term` as a node and offset. A link its base's interval already
    /// justifies names the base directly rather than a new node, so the
    /// values `x + 1`, `x + 2`, ... share `x`'s node instead of each
    /// hanging an edge pair off it that every bound on `x` must walk.
    fn affine_view(&mut self, domain: Domain, term: V<'_>) -> Affine {
        if let V::Old(written) = term
            && !self.nodes.contains_key(&(domain, written.clone()))
            && let Some(affine) = self.shared_coordinate_for_native(domain, written)
        {
            return affine;
        }
        if matches!(term, V::Shared(_))
            && let Some(atom) = term
                .literal()
                .or_else(|| term.variable().copied().map(OldMachineTerm::Variable))
        {
            return self.affine(domain, &atom);
        }
        if matches!(term, V::Shared(_)) {
            self.has_shared_admissions = true;
            let key = OperandKey::for_format(operand_views::format(domain), term);
            if let Some(known) = self.operand_affines.get(&(domain, key.clone())) {
                return *known;
            }
            let affine = self.affine_view_uncached(domain, term);
            // Once a link is justified, later graph additions only tighten
            // its domain. Retain its coordinate, not the bounds used to find
            // it, so every growing prefix is admitted once per branch.
            self.invalidate_operand(domain, term);
            self.operand_affines.insert((domain, key), affine);
            return affine;
        }
        self.affine_view_uncached(domain, term)
    }

    fn affine_view_uncached(&mut self, domain: Domain, term: V<'_>) -> Affine {
        if let Some(value) = constant_view(domain, term) {
            return (None, value);
        }
        if let Some(node) = self.lookup_operand(domain, term) {
            return (Some(node), 0);
        }
        if let Some((base_domain, base, offset, nonnegative)) = link_parts_view(domain, term) {
            let base = self.affine_view(base_domain, base);
            if base.0.is_some()
                && link_fits(self.affine_interval(base), offset, domain, nonnegative)
            {
                return (base.0, base.1 + offset);
            }
        }
        if let Some(base) = sign_flip_view(domain, term) {
            let base = self.affine_view(domain, base);
            if let Some(flipped) = self.known_flip(domain, base) {
                return flipped;
            }
        }
        if domain == Domain::UInt32 {
            let signed = self.affine_view(Domain::Int32, term);
            if let Some(unsigned) = self.known_reading(signed) {
                return unsigned;
            }
        }
        (Some(self.node_view(domain, term)), 0)
    }

    fn assume_overflow(&mut self, overflow: GraphOverflow<'_>, value: bool) {
        if !value {
            let operands = overflow
                .operands
                .map(|term| self.modular_affine(overflow.domain, term));
            charge();
            self.no_overflow = self.no_overflow.with_value(overflow.key(operands));
        }
    }

    /// `term`'s bitvector value as a node plus a constant modulo the
    /// domain's width: `1 + l` and `1 + v` share a key when `l` and `v`
    /// share a node, whether or not the sum wraps. Only the absence of
    /// overflow is keyed this way, which depends on the operands' bitvector
    /// values alone.
    fn modular_affine(&mut self, domain: Domain, mut term: V<'_>) -> Affine {
        let mut offset = 0;
        while let Some((base, part)) = operand_views::modular_parts_view(domain, term) {
            offset = wrap(domain, offset + part);
            term = base;
        }
        let (node, base_offset) = self.affine_view(domain, term);
        (node, wrap(domain, base_offset + offset))
    }

    /// `modular_affine` without adding to the graph.
    fn modular_resolve(&self, domain: Domain, term: &OldMachineTerm) -> Option<Affine> {
        match modular_parts(domain, term) {
            Some((base, k)) => {
                let (node, offset) = self.modular_resolve(domain, base)?;
                Some((node, wrap(domain, offset + k)))
            }
            None => {
                let (node, offset) = self.resolve(domain, term)?;
                Some((node, wrap(domain, offset)))
            }
        }
    }

    /// Both admission and lookup must reuse an existing shared coordinate.
    /// Native-only graphs avoid importing a missing native query; mixed
    /// graphs memoize the explicitly supplied arithmetic syntax once.
    fn shared_coordinate_for_native(
        &self,
        domain: Domain,
        term: &OldMachineTerm,
    ) -> Option<Affine> {
        if !self.has_shared_admissions {
            return None;
        }
        let shared = crate::kernel::SharedMachineIntegerTerm::import_arithmetic(
            operand_views::format(domain),
            term,
        )?;
        self.operand_affines
            .get(&(
                domain,
                OperandKey::for_format(operand_views::format(domain), shared.operand_view()),
            ))
            .copied()
    }

    /// `term` as known nodes and constants, without adding to the graph.
    /// A term not in the graph resolves through a link its base's interval
    /// already justifies; otherwise `None`.
    fn resolve(&self, domain: Domain, term: &OldMachineTerm) -> Option<Affine> {
        if let Some(value) = constant(domain, term) {
            return Some((None, value));
        }
        if let Some(node) = self.nodes.get(&(domain, term.clone())) {
            return Some((Some(*node), 0));
        }
        if let Some(affine) = self.shared_coordinate_for_native(domain, term) {
            return Some(affine);
        }
        if let Some(base) = sign_flip_base(domain, term) {
            return self.known_flip(domain, self.resolve(domain, base)?);
        }
        if domain == Domain::UInt32 {
            return self.known_reading(self.resolve(Domain::Int32, term)?);
        }
        let (base_domain, base, offset, nonnegative) = link_parts(domain, term)?;
        let base = self.resolve(base_domain, base)?;
        link_fits(self.affine_interval(base), offset, domain, nonnegative)
            .then_some((base.0, base.1 + offset))
    }

    /// `x ^ MIN` for `x` at `base`, when `x`'s sign is known.
    fn known_flip(&self, domain: Domain, base: Affine) -> Option<Affine> {
        Self::flip_reading(domain, base, |base| self.affine_interval(base))
    }

    fn flip_reading(
        domain: Domain,
        base: Affine,
        interval: impl FnOnce(Affine) -> (i128, i128),
    ) -> Option<Affine> {
        let min = domain.range().0;
        match base {
            (None, value) => Some((None, flip_sign(domain, value))),
            (Some(_), _) => {
                let (low, high) = interval(base);
                if low >= 0 {
                    Some((base.0, base.1 + min))
                } else if high < 0 {
                    Some((base.0, base.1 - min))
                } else {
                    None
                }
            }
        }
    }

    /// The `UInt32` reading of a 32-bit word whose `Int32` reading is
    /// `signed`, when its sign is known: the same value when it is
    /// non-negative, `2^32` more when it is negative.
    fn known_reading(&self, signed: Affine) -> Option<Affine> {
        Self::unsigned_reading(signed, |signed| self.affine_interval(signed))
    }

    fn unsigned_reading(
        signed: Affine,
        interval: impl FnOnce(Affine) -> (i128, i128),
    ) -> Option<Affine> {
        match signed {
            (None, value) => Some((None, value.rem_euclid(UNSIGNED32_MODULUS))),
            (Some(_), _) => {
                let (low, high) = interval(signed);
                if low >= 0 {
                    Some(signed)
                } else if high < 0 {
                    Some((signed.0, signed.1 + UNSIGNED32_MODULUS))
                } else {
                    None
                }
            }
        }
    }

    /// A stated edge is a keyed lookup even when its source has more
    /// neighbours than the bounded path search may visit.
    fn direct_difference_bound(&self, from: Affine, to: Affine) -> Option<i128> {
        charge();
        let (Some(from_node), Some(to_node)) = (from.0, to.0) else {
            return None;
        };
        let weight = if from_node == to_node {
            0
        } else {
            *self.out_edges.get(&from_node)?.get(&to_node)?
        };
        Some(weight + to.1 - from.1)
    }

    /// The least known upper bound on `to - from`, from intervals and from
    /// the shortest path inside `from`'s component.
    fn difference_bound(&self, from: Affine, to: Affine) -> i128 {
        let (_, to_high) = self.affine_interval(to);
        let (from_low, _) = self.affine_interval(from);
        let by_intervals = to_high - from_low;
        let by_path = match (from.0, to.0) {
            (Some(from_node), Some(to_node)) => self
                .shortest_from(from_node)
                .get(&to_node)
                .map(|distance| distance + to.1 - from.1),
            _ => None,
        };
        by_path.map_or(by_intervals, |path| path.min(by_intervals))
    }

    fn decide_native_wide_equality(&self, a: &OldMachineTerm, b: &OldMachineTerm) -> Option<bool> {
        let domains = &[Domain::Int64, Domain::UInt64];
        for domain in domains {
            if let (Some(a), Some(b)) = (self.resolve(*domain, a), self.resolve(*domain, b)) {
                match (a, b) {
                    ((Some(node), offset), (None, value))
                    | ((None, value), (Some(node), offset))
                        if self.excludes(node, value - offset) =>
                    {
                        return Some(false);
                    }
                    _ => {}
                }
                let ab = self.difference_bound(a, b);
                let ba = self.difference_bound(b, a);
                if ab <= 0 && ba <= 0 {
                    return Some(true);
                }
                if ab < 0 || ba < 0 {
                    return Some(false);
                }
            }
            // A side the graph has no node for is compared by interval.
            let (a_low, a_high) = self.term_interval(*domain, a);
            let (b_low, b_high) = self.term_interval(*domain, b);
            if a_low == a_high && (a_low, a_high) == (b_low, b_high) {
                return Some(true);
            }
            if a_high < b_low || b_high < a_low {
                return Some(false);
            }
        }
        self.residues.decide_equal_views(V::Old(a), V::Old(b))
    }

    pub(in crate::kernel) fn decide_stored(
        &self,
        field: &crate::kernel::StoredConditionTerm,
    ) -> Option<bool> {
        if let Some((format, operation, operands)) = field.producer_view().overflow() {
            return self.decide_overflow_operands(format, operation, operands);
        }
        if let Some(view) = stored_graph_comparison(field, true) {
            use crate::kernel::machine_integer::Relation;
            let view = view.widened().unwrap_or(view);
            if !matches!(
                view.format,
                MachineIntegerType::Int32
                    | MachineIntegerType::UInt32
                    | MachineIntegerType::Int64
                    | MachineIntegerType::UInt64
            ) {
                return None;
            }
            return match view.relation {
                Relation::Equal | Relation::NotEqual => self
                    .decide_equality_views(
                        view.format,
                        view.operands[0].operand_view(),
                        view.operands[1].operand_view(),
                    )
                    .map(|equal| equal == (view.relation == Relation::Equal)),
                _ => self.decide_shared_order(&view),
            };
        }
        field
            .producer_view()
            .constant()
            .or_else(|| self.decide(field.try_old_form()?))
    }

    pub(in crate::kernel) fn decide_overflow_operands(
        &self,
        format: MachineIntegerType,
        operation: OverflowOperation,
        operands: [V<'_>; 2],
    ) -> Option<bool> {
        self.decide_graph_overflow(GraphOverflow::new(format, operation, operands)?)
    }

    /// What the inserted facts decide about a written condition.
    pub(crate) fn decide(&self, condition: &OldConditionTerm) -> Option<bool> {
        use OldConditionTerm as C;
        if let Some((format, relation, operands)) = condition.written_comparison_operands() {
            return self.decide_written_comparison(format, relation, operands);
        }
        if let C::AddressOffsetEqual(a, b) = condition
            && let Some(answer) = offset_mismatch(a, b)
        {
            return Some(answer);
        }
        if let C::AddressEqual(a, b) = condition {
            return self.pointers.decide(a, b);
        }
        if let C::AddressOffsetEqual(a, b) = condition
            && let Some(answer) = self.pointers.decide_offsets(a, b)
        {
            return Some(answer);
        }
        if let Some(view) =
            crate::kernel::machine_integer::comparison::comparison_view(condition, true)
            && matches!(
                view.format,
                MachineIntegerType::Int32
                    | MachineIntegerType::UInt32
                    | MachineIntegerType::Int64
                    | MachineIntegerType::UInt64
            )
            && matches!(
                view.relation,
                crate::kernel::machine_integer::Relation::Equal
                    | crate::kernel::machine_integer::Relation::NotEqual
            )
        {
            let value = self.decide_equality_views(
                view.format,
                view.operands[0].operand_view(),
                view.operands[1].operand_view(),
            )?;
            return Some(
                value == (view.relation == crate::kernel::machine_integer::Relation::Equal),
            );
        }
        // The same field of two bases is one cell exactly when the bases
        // are, which a pointer equality (`this == &other`) may say rather
        // than an integer one: the bases' own offset question is asked.
        if let C::AddressOffsetEqual(a, b) = condition
            && let Some((a, b)) = same_field_bases(a, b)
        {
            return self.decide(&C::AddressOffsetEqual(
                Box::new(a.clone()),
                Box::new(b.clone()),
            ));
        }
        if let Some(equality) = offset_equality(condition) {
            return self.decide_stored(&equality);
        }
        if self.contradictory {
            return None;
        }
        // Retained machine observations use Integer comparison syntax, but
        // have the same maintained order graph as native machine conditions.
        if matches!(
            crate::kernel::BooleanOperandView::Native(condition).integer_comparison_operator(),
            Some(
                crate::kernel::IntegerComparisonOperator::LessThan
                    | crate::kernel::IntegerComparisonOperator::LessEqual
            )
        ) && let Some(view) =
            crate::kernel::machine_integer::comparison::comparison_view(condition, true)
        {
            return self.decide_shared_order(&view);
        }
        None
    }

    pub(in crate::kernel) fn decide_written_comparison(
        &self,
        format: MachineIntegerType,
        relation: CompareRelation,
        operands: [&OldMachineTerm; 2],
    ) -> Option<bool> {
        use crate::kernel::machine_integer::{
            Relation,
            comparison::{directed_machine_comparison, widen_written_narrow_comparison},
        };
        if format.format().bits() < 32 {
            return self
                .decide_stored(&widen_written_narrow_comparison(format, relation, operands));
        }
        let domain = order_domain(format)?;
        if relation == CompareRelation::Equal {
            let [left, right] = operands.map(V::Old);
            return self.decide_equality_views(format, left, right);
        }
        if self.contradictory {
            return None;
        }
        let (relation, [lower, upper]) = directed_machine_comparison(relation, operands, true);
        let strict = relation == Relation::Less;
        // An unsigned `a - b` with `b <= a` does not wrap, so it lies in
        // `[0, a]`: it is at most `a`, and below `a` when `b >= 1`.
        if let (
            Domain::UInt64,
            OldMachineTerm::Binary {
                format: MachineIntegerType::UInt64,
                op: MachineBinaryOp::Subtract,
                left: a,
                right: b,
            },
        ) = (domain, lower)
            && a.as_ref() == upper
        {
            // `a - a % k` by a nonzero `k`: the remainder is at most `a`.
            if !strict
                && let OldMachineTerm::Binary {
                    format: MachineIntegerType::UInt64,
                    op: MachineBinaryOp::Remainder,
                    left: dividend,
                    right: divisor,
                } = b.as_ref()
                && dividend == a
                && self.nonzero_divisor(domain, divisor)
            {
                return Some(true);
            }
            if let (Some(a), Some(b)) = (self.resolve(domain, a), self.resolve(domain, b))
                && self.difference_bound(a, b) <= 0
                && (!strict || self.affine_interval(b).0 >= 1)
            {
                return Some(true);
            }
        }
        if domain == Domain::UInt64
            && let Some(value) = self.decide_rounded_upper_bound(
                crate::kernel::MachineOperandView::Old(lower),
                crate::kernel::MachineOperandView::Old(upper),
                strict,
            )
        {
            return Some(value);
        }
        // An unsigned remainder by a nonzero divisor is at most its
        // dividend. `a % 0` is an opaque value and bounds nothing.
        if let (
            Domain::UInt64,
            OldMachineTerm::Binary {
                format: MachineIntegerType::UInt64,
                op: MachineBinaryOp::Remainder,
                left: a,
                right: b,
            },
        ) = (domain, lower)
            && a.as_ref() == upper
            && !strict
            && self.nonzero_divisor(domain, b)
        {
            return Some(true);
        }
        // lower < upper (or <=) holds when lower - upper <= -strict, and
        // fails when upper - lower <= -(not strict).
        let (holds, fails) = match (self.resolve(domain, lower), self.resolve(domain, upper)) {
            (Some(lower), Some(upper)) => {
                // Constants have no edge endpoints. Keep their existing
                // interval route without two fruitless direct-edge queries.
                if lower.0.is_some() && upper.0.is_some() {
                    if self
                        .direct_difference_bound(upper, lower)
                        .is_some_and(|bound| bound <= -i128::from(strict))
                    {
                        return Some(true);
                    }
                    if self
                        .direct_difference_bound(lower, upper)
                        .is_some_and(|bound| bound <= -i128::from(!strict))
                    {
                        return Some(false);
                    }
                }
                (
                    self.difference_bound(upper, lower),
                    self.difference_bound(lower, upper),
                )
            }
            // A side the graph has no node for is compared by interval.
            _ => {
                let (lower_low, lower_high) = self.term_interval(domain, lower);
                let (upper_low, upper_high) = self.term_interval(domain, upper);
                (lower_high - upper_low, upper_high - lower_low)
            }
        };
        if holds <= -i128::from(strict) {
            return Some(true);
        }
        if fails <= -i128::from(!strict) {
            return Some(false);
        }
        None
    }

    /// An interval holding `term`'s value in `domain`: a resolved term's
    /// stored bounds, narrowed for a sum or difference by the exact interval
    /// of its operands' mathematical result when that stays in `domain` (so
    /// the bitvector operation does not wrap). Anything else ranges over
    /// `domain`. Work is the term's size, plus the difference reads of
    /// `difference_interval`.
    fn term_interval(&self, domain: Domain, term: &OldMachineTerm) -> (i128, i128) {
        // A compound term a fact mentioned has a node of its own, whose
        // interval holds only what facts about the term said; its operands'
        // intervals may say more, so both are read.
        let (node_low, node_high) = self
            .resolve(domain, term)
            .map_or_else(|| domain.range(), |affine| self.affine_interval(affine));
        let (low, high) = self.structural_interval(domain, term);
        // A 64-bit word read as signed and as unsigned is one value modulo
        // 2^64, so the other reading's node bounds this one.
        let (other_low, other_high) = match domain {
            Domain::Int64 => Some(Domain::UInt64),
            Domain::UInt64 => Some(Domain::Int64),
            Domain::Int32 | Domain::UInt32 | Domain::Narrow(_) => None,
        }
        .and_then(|other| self.resolve(other, term))
        .map_or_else(
            || domain.range(),
            |affine| {
                let (low, high) = self.affine_interval(affine);
                wrap_interval(domain, low, high)
            },
        );
        (
            node_low.max(low).max(other_low),
            node_high.min(high).min(other_high),
        )
    }

    /// `term_interval` from `term`'s operands alone.
    fn structural_interval(&self, domain: Domain, term: &OldMachineTerm) -> (i128, i128) {
        use crate::kernel::MachineIntegerType as M;
        use OldMachineTerm as T;
        if domain == Domain::UInt32 {
            // Masking a word bounds its unsigned value even when no fact
            // has named the compound term. Inspect only its operands.
            if let Some((mask, value)) = word_constant_mask(term) {
                charge();
                let (low, high) = self.term_interval(domain, value);
                return if low == high {
                    (low & mask, low & mask)
                } else {
                    (0, high.min(mask))
                };
            }
            // A word read as unsigned is its signed reading modulo 2^32:
            // the same value when that reading is non-negative, 2^32 more
            // when it is negative.
            if matches!(term, int32_constant!(_)) {
                return domain.range();
            }
            charge();
            let (low, high) = self.term_interval(Domain::Int32, term);
            return wrap_interval(domain, low, high);
        }
        if matches!(term, T::Variable(_) | int32_constant!(_)) {
            // No operands to read: nothing to charge.
            return domain.range();
        }
        charge();
        let (low, high) = match (domain, term) {
            // A 32-bit widening of a narrow value holds its operand's value,
            // in the operand's format's range (rule K8, a relation).
            (
                Domain::Int32,
                T::Cast {
                    spelling: MachineCastSpelling::Generic,
                    value,
                    from: source,
                    ..
                },
            ) if term.narrow_widening32_operand().is_some() => {
                self.term_interval(Domain::Narrow(*source), value)
            }
            (Domain::Int32, binary_term!(Bits32, Add, a, b))
            | (
                Domain::Int64,
                T::Binary {
                    format: MachineIntegerType::Int64,
                    op: MachineBinaryOp::Add,
                    left: a,
                    right: b,
                },
            )
            | (
                Domain::UInt64,
                T::Binary {
                    format: MachineIntegerType::UInt64,
                    op: MachineBinaryOp::Add,
                    left: a,
                    right: b,
                },
            ) => {
                let (a_low, a_high) = self.term_interval(domain, a);
                let (b_low, b_high) = self.term_interval(domain, b);
                (a_low + b_low, a_high + b_high)
            }
            // `x - x % k` rounds an unsigned `x` down to a multiple of `k`.
            (
                Domain::UInt64,
                T::Binary {
                    format: MachineIntegerType::UInt64,
                    op: MachineBinaryOp::Subtract,
                    left: a,
                    right: b,
                },
            ) if matches!(b.as_ref(), T::Binary { format: MachineIntegerType::UInt64, op: MachineBinaryOp::Remainder, left: x, right: _ } if x == a) =>
            {
                let T::Binary {
                    format: MachineIntegerType::UInt64,
                    op: MachineBinaryOp::Remainder,
                    left: _,
                    right: k,
                } = b.as_ref()
                else {
                    unreachable!("matched above")
                };
                let (a_low, a_high) = self.term_interval(domain, a);
                let (k_low, k_high) = self.term_interval(domain, k);
                if k_low < 1 {
                    // `x % 0` is undefined; nothing is known.
                    return domain.range();
                }
                if k_low == k_high {
                    (a_low / k_low * k_low, a_high / k_low * k_low)
                } else {
                    ((a_low - (k_high - 1)).max(0), a_high)
                }
            }
            (Domain::Int32, binary_term!(Bits32, Subtract, a, b))
            | (
                Domain::Int64,
                T::Binary {
                    format: MachineIntegerType::Int64,
                    op: MachineBinaryOp::Subtract,
                    left: a,
                    right: b,
                },
            )
            | (
                Domain::UInt64,
                T::Binary {
                    format: MachineIntegerType::UInt64,
                    op: MachineBinaryOp::Subtract,
                    left: a,
                    right: b,
                },
            ) => self.difference_interval(domain, a, b),
            (Domain::Int32, binary_term!(Bits32, Multiply, a, b))
            | (
                Domain::Int64,
                T::Binary {
                    format: MachineIntegerType::Int64,
                    op: MachineBinaryOp::Multiply,
                    left: a,
                    right: b,
                },
            ) => {
                let (a_low, a_high) = self.term_interval(domain, a);
                let (b_low, b_high) = self.term_interval(domain, b);
                let products = [
                    a_low * b_low,
                    a_low * b_high,
                    a_high * b_low,
                    a_high * b_high,
                ];
                let low = products.iter().min().copied().unwrap_or(i128::MIN);
                let high = products.iter().max().copied().unwrap_or(i128::MAX);
                (low, high)
            }
            // C's truncating remainder by a divisor that cannot be zero:
            // its sign is the dividend's, and its magnitude is below the
            // divisor's and at most the dividend's.
            (Domain::Int32, binary_term!(Int32, Remainder, a, b))
            | (
                Domain::Int64,
                T::Binary {
                    format: MachineIntegerType::Int64,
                    op: MachineBinaryOp::Remainder,
                    left: a,
                    right: b,
                },
            ) => {
                let (a_low, a_high) = self.term_interval(domain, a);
                let (b_low, b_high) = self.term_interval(domain, b);
                if b_low <= 0 && b_high >= 0 {
                    return domain.range();
                }
                let bound = b_low.abs().max(b_high.abs()) - 1;
                if a_low == a_high && b_low == b_high {
                    (a_low % b_low, a_low % b_low)
                } else if a_low >= 0 {
                    (0, a_high.min(bound))
                } else if a_high <= 0 {
                    (a_low.max(-bound), 0)
                } else {
                    (-bound, bound)
                }
            }
            // C's truncating quotient by a divisor of one sign: monotone in
            // each operand, so the corners bound it. A quotient that leaves
            // the domain (`MIN / -1`) is caught below.
            (Domain::Int32, binary_term!(Int32, Divide, a, b))
            | (
                Domain::Int64,
                T::Binary {
                    format: MachineIntegerType::Int64,
                    op: MachineBinaryOp::Divide,
                    left: a,
                    right: b,
                },
            ) => {
                let (a_low, a_high) = self.term_interval(domain, a);
                let (b_low, b_high) = self.term_interval(domain, b);
                if b_low <= 0 && b_high >= 0 {
                    return domain.range();
                }
                let quotients = [
                    a_low / b_low,
                    a_low / b_high,
                    a_high / b_low,
                    a_high / b_high,
                ];
                (
                    quotients.iter().min().copied().unwrap_or(i128::MIN),
                    quotients.iter().max().copied().unwrap_or(i128::MAX),
                )
            }
            (
                Domain::UInt64,
                T::Binary {
                    format: MachineIntegerType::UInt64,
                    op: MachineBinaryOp::Remainder,
                    left: a,
                    right: b,
                },
            ) => {
                let (a_low, a_high) = self.term_interval(domain, a);
                let (b_low, b_high) = self.term_interval(domain, b);
                if b_low < 1 {
                    return domain.range();
                }
                if a_low == a_high && b_low == b_high {
                    (a_low % b_low, a_low % b_low)
                } else {
                    (0, a_high.min(b_high - 1))
                }
            }
            // A 32-bit unsigned quotient or remainder, read as the signed
            // value the domain holds: computed on the operands' unsigned
            // readings, for a divisor that cannot be zero.
            (
                Domain::Int32,
                binary_term!(UInt32, Divide, a, b) | binary_term!(UInt32, Remainder, a, b),
            ) => {
                let unsigned = |term| {
                    let (low, high) = self.term_interval(domain, term);
                    wrap_range((0, (1 << 32) - 1), low, high)
                };
                let ((a_low, a_high), (b_low, b_high)) = (unsigned(a), unsigned(b));
                if b_low < 1 {
                    return domain.range();
                }
                let (low, high) = if matches!(term, binary_term!(UInt32, Divide, ..)) {
                    (a_low / b_high, a_high / b_low)
                } else if a_low == a_high && b_low == b_high {
                    (a_low % b_low, a_low % b_low)
                } else {
                    (0, a_high.min(b_high - 1))
                };
                wrap_interval(domain, low, high)
            }
            // σ keeps every bit: the signed reading of σ(x) is `x`'s (the
            // unsigned reading wraps it above, as for any word).
            (
                Domain::Int32,
                T::Cast {
                    spelling: MachineCastSpelling::Generic,
                    value,
                    from: source,
                    to: destination,
                },
            ) if crate::kernel::is_sign_cast32(*source, *destination) => {
                self.term_interval(domain, value)
            }
            // Unsigned narrowing keeps the operand modulo 2^32.
            (Domain::Int32, cast_term!(UInt32From64, inner)) => {
                let (low, high) = self.term_interval(word_domain(inner), inner);
                wrap_interval(Domain::Int32, low, high)
            }
            // `x ^ MIN` moves a value of known sign by the modulus's half.
            (Domain::Int32, binary_term!(Bits32, BitwiseXor, ..))
            | (
                Domain::Int64,
                T::Binary {
                    format: MachineIntegerType::Int64,
                    op: MachineBinaryOp::BitwiseXor,
                    ..
                },
            ) if sign_flip_base(domain, term).is_some() => {
                let base = sign_flip_base(domain, term).expect("checked above");
                let (low, high) = self.term_interval(domain, base);
                if low >= 0 || high < 0 {
                    let (a, b) = (flip_sign(domain, low), flip_sign(domain, high));
                    (a.min(b), a.max(b))
                } else {
                    return domain.range();
                }
            }
            // A conditional value is its decided branch's, or either's.
            (
                _,
                T::If {
                    condition,
                    then_term,
                    else_term,
                },
            ) => match condition
                .try_old_form()
                .and_then(|guard| self.decide(guard))
            {
                Some(true) => self.term_interval(domain, then_term),
                Some(false) => self.term_interval(domain, else_term),
                None => {
                    let (then_low, then_high) = self.term_interval(domain, then_term);
                    let (else_low, else_high) = self.term_interval(domain, else_term);
                    (then_low.min(else_low), then_high.max(else_high))
                }
            },
            (Domain::Int64, cast_term!(Int64From32, inner)) => {
                self.term_interval(Domain::Int32, inner)
            }
            (Domain::UInt64, cast_term!(UInt64From32, inner)) => {
                self.term_interval(Domain::UInt32, inner)
            }
            // Unsigned division by a divisor known to be positive.
            (
                Domain::UInt64,
                T::Binary {
                    format: MachineIntegerType::UInt64,
                    op: MachineBinaryOp::Divide,
                    left: a,
                    right: b,
                },
            ) => {
                let (a_low, a_high) = self.term_interval(domain, a);
                let (b_low, b_high) = self.term_interval(domain, b);
                if b_low < 1 {
                    return domain.range();
                }
                (a_low / b_high, a_high / b_low)
            }
            // A constant mask: at most the mask and the masked value, and
            // exact for an exactly known value.
            (
                Domain::UInt64,
                T::Binary {
                    format: MachineIntegerType::UInt64,
                    op: MachineBinaryOp::BitwiseAnd,
                    left: a,
                    right: b,
                },
            ) if constant(domain, a)
                .or_else(|| constant(domain, b))
                .is_some() =>
            {
                let (mask, value) = match constant(domain, b) {
                    Some(mask) => (mask, a),
                    None => (constant(domain, a).expect("checked above"), b),
                };
                let (low, high) = self.term_interval(domain, value);
                if low == high {
                    (low & mask, low & mask)
                } else {
                    (0, high.min(mask))
                }
            }
            // A conversion between the 64-bit types keeps its operand
            // modulo 2^64.
            (
                Domain::Int64 | Domain::UInt64,
                T::Cast {
                    spelling: MachineCastSpelling::Generic,
                    value,
                    from: source @ (M::Int64 | M::UInt64),
                    to: M::Int64 | M::UInt64,
                },
            ) => {
                let source = if *source == M::Int64 {
                    Domain::Int64
                } else {
                    Domain::UInt64
                };
                let (low, high) = self.term_interval(source, value);
                wrap_interval(domain, low, high)
            }
            (Domain::UInt64, cast_term!(UInt64FromInt64, value)) => {
                let (low, high) = self.term_interval(Domain::Int64, value);
                wrap_interval(domain, low, high)
            }
            // Zero extension: a non-negative `int32` keeps its value, a
            // negative one gains 2^32, and an operand of unknown sign lands
            // in `[0, 2^32)`.
            (Domain::Int64, cast_term!(Int64FromUInt32, inner)) => {
                let (low, high) = self.term_interval(Domain::Int32, inner);
                if low >= 0 {
                    (low, high)
                } else if high < 0 {
                    (low + (1 << 32), high + (1 << 32))
                } else {
                    (0, (1 << 32) - 1)
                }
            }
            _ => return domain.range(),
        };
        let (min, max) = domain.range();
        if low >= min && high <= max {
            (low, high)
        } else {
            (min, max)
        }
    }

    /// The mathematical interval of `a - b` in `domain`: the operands'
    /// intervals, narrowed by the graph's bound on their difference when
    /// both resolve to nodes.
    fn difference_interval(
        &self,
        domain: Domain,
        a: &OldMachineTerm,
        b: &OldMachineTerm,
    ) -> (i128, i128) {
        if a == b {
            return (0, 0);
        }
        let (a_low, a_high) = self.term_interval(domain, a);
        let (b_low, b_high) = self.term_interval(domain, b);
        let mut high = a_high - b_low;
        let mut low = a_low - b_high;
        if let (Some(a), Some(b)) = (self.resolve(domain, a), self.resolve(domain, b)) {
            high = high.min(self.difference_bound(b, a));
            low = low.max(-self.difference_bound(a, b));
        }
        (low, high)
    }
}

/// A fact context's graph: extended as the context assumes condition
/// facts, cleared when the context is rebuilt, and rebuilt from the context's
/// facts by the next query that finds it cleared. Clones share it, as proof branches share the context.
#[derive(Clone)]
pub(crate) struct ContextDifferenceGraph(std::sync::Arc<std::sync::OnceLock<DifferenceGraph>>);

impl Default for ContextDifferenceGraph {
    fn default() -> Self {
        Self(std::sync::Arc::new(std::sync::OnceLock::from(
            DifferenceGraph::new(),
        )))
    }
}

impl std::fmt::Debug for ContextDifferenceGraph {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str("ContextDifferenceGraph")
    }
}

impl ContextDifferenceGraph {
    /// Follows the context assuming `condition` with `value`; a cleared
    /// graph stays cleared until its rebuild.
    pub(crate) fn assume(&mut self, condition: &crate::kernel::StoredConditionTerm, value: bool) {
        if let Some(graph) = self.0.get() {
            let view = condition.producer_view();
            let eligible = if let Some((format, operation, operands)) = view.overflow() {
                GraphOverflow::new(format, operation, operands).is_some()
            } else if let Some(view) = stored_graph_comparison(condition, value) {
                order_domain(view.format).is_some() || view.format.format().bits() < 32
            } else {
                !view.is_integer_comparison() && condition.try_old_form().is_some_and(expresses)
            };
            if eligible {
                let mut graph = graph.clone();
                graph.assume_stored_condition(condition, value);
                self.0 = std::sync::Arc::new(std::sync::OnceLock::from(graph));
            }
        }
    }

    /// Restarts from no facts, for a context about to re-assume all of its
    /// facts.
    pub(crate) fn reset(&mut self) {
        *self = Self::default();
    }

    /// The graph, unless it was cleared and not yet rebuilt.
    pub(crate) fn built(&self) -> Option<&DifferenceGraph> {
        self.0.get()
    }

    /// The graph of the context's `facts`, rebuilt from them when cleared.
    pub(crate) fn graph<'a>(
        &self,
        facts: impl FnOnce() -> Vec<(&'a crate::kernel::StoredConditionTerm, bool)>,
    ) -> &DifferenceGraph {
        self.0.get_or_init(|| {
            let mut graph = DifferenceGraph::new();
            for (condition, value) in facts() {
                graph.assume_stored_condition(condition, value);
            }
            graph
        })
    }
}

fn equality_domains(format: MachineIntegerType) -> &'static [Domain] {
    match format {
        MachineIntegerType::Int8 => &[Domain::Narrow(MachineIntegerType::Int8)],
        MachineIntegerType::UInt8 => &[Domain::Narrow(MachineIntegerType::UInt8)],
        MachineIntegerType::Int16 => &[Domain::Narrow(MachineIntegerType::Int16)],
        MachineIntegerType::UInt16 => &[Domain::Narrow(MachineIntegerType::UInt16)],
        MachineIntegerType::Int32 | MachineIntegerType::UInt32 => &[Domain::Int32],
        _ => &[Domain::Int64, Domain::UInt64],
    }
}

// Keep the existing native widening boundary for explicitly written inputs.
// Shared inputs add only the two cast roots, retaining the operand DAGs.
/// Whether difference logic reads anything from a fact about `condition`.
fn expresses(condition: &OldConditionTerm) -> bool {
    use OldConditionTerm as C;
    // The context cache must observe every order source accepted by
    // `assume_condition`, including retained Integer observations. Otherwise a
    // graph built before the source was added misses its incremental update.
    if crate::kernel::machine_integer::comparison::comparison_view(condition, true).is_some_and(
        |view| {
            (order_domain(view.format).is_some() || view.format.format().bits() < 32)
                && matches!(
                    view.relation,
                    crate::kernel::machine_integer::Relation::Less
                        | crate::kernel::machine_integer::Relation::LessEqual
                        | crate::kernel::machine_integer::Relation::Equal
                        | crate::kernel::machine_integer::Relation::NotEqual
                )
        },
    ) {
        return true;
    }

    matches!(
        condition,
        C::Compare { format, .. } if format.format().bits() < 32
    ) || matches!(condition, C::AddressEqual(..) | C::PointerEqual(..))
        || offset_equality(condition).is_some()
        || matches!(
            condition,
            C::Compare {
                format: MachineIntegerType::Int32
                    | MachineIntegerType::UInt32
                    | MachineIntegerType::Int64,
                relation: CompareRelation::Equal,
                ..
            }
        )
}

/// Signed overflow operations tracked by the difference graph.
#[derive(Clone, Copy)]
struct GraphOverflow<'a> {
    domain: Domain,
    operation: OverflowOperation,
    operands: [V<'a>; 2],
}

impl<'a> GraphOverflow<'a> {
    fn new(
        format: MachineIntegerType,
        operation: OverflowOperation,
        operands: [V<'a>; 2],
    ) -> Option<Self> {
        let domain = match format {
            MachineIntegerType::Int32 => Domain::Int32,
            MachineIntegerType::Int64 if operation != OverflowOperation::ShiftLeft => Domain::Int64,
            _ => return None,
        };
        Some(Self {
            domain,
            operation,
            operands,
        })
    }

    fn key(self, [mut a, mut b]: [Affine; 2]) -> OverflowKey {
        if matches!(
            self.operation,
            OverflowOperation::Add | OverflowOperation::Multiply
        ) && b < a
        {
            std::mem::swap(&mut a, &mut b);
        }
        (self.domain, self.operation, a, b)
    }
}

type OverflowKey = (Domain, OverflowOperation, Affine, Affine);

/// Whether a value in `(low, high)` plus `offset` stays in `domain` (and,
/// for a conversion that keeps only non-negative values, is non-negative).
fn link_fits((low, high): (i128, i128), offset: i128, domain: Domain, nonnegative: bool) -> bool {
    let (min, max) = domain.range();
    if nonnegative {
        low >= 0 && high <= max
    } else {
        low + offset >= min && high + offset <= max
    }
}

/// A cast between integer types held as `int32` values: its operand, the
/// source type's range, and the modulus of the destination's width.
#[derive(Clone, Copy, Debug)]
struct CastLink {
    base: NodeId,
    source: (i128, i128),
    modulus: i128,
}

/// The range of a narrow integer type as its `int32` value holds it.
fn narrow_range(kind: crate::kernel::MachineIntegerType) -> Option<(i128, i128)> {
    use crate::kernel::MachineIntegerType as M;
    Some(match kind {
        M::Int8 => (-128, 127),
        M::UInt8 => (0, 255),
        M::Int16 => (-32_768, 32_767),
        M::UInt16 => (0, 65_535),
        M::Int32 => (i128::from(i32::MIN), i128::from(i32::MAX)),
        _ => return None,
    })
}

/// A cast between narrow integer types (`int32` or narrower, as `int32`
/// values): its operand, the source and destination ranges, and the
/// destination's modulus. The cast keeps the operand modulo that modulus.
/// When `term` is `x ^ MIN` in a signed `domain`: `x`. Flipping the sign
/// bit moves a value of known sign by half the modulus.
fn sign_flip_base(domain: Domain, term: &OldMachineTerm) -> Option<&OldMachineTerm> {
    use OldMachineTerm as T;
    let (a, b) = match (domain, term) {
        (Domain::Int32, binary_term!(Bits32, BitwiseXor, a, b))
        | (
            Domain::Int64,
            T::Binary {
                format: MachineIntegerType::Int64,
                op: MachineBinaryOp::BitwiseXor,
                left: a,
                right: b,
            },
        ) => (a.as_ref(), b.as_ref()),
        _ => return None,
    };
    let min = Some(domain.range().0);
    if constant(domain, a) == min {
        Some(b)
    } else if constant(domain, b) == min {
        Some(a)
    } else {
        None
    }
}

/// A word AND a literal mask, in either operand order.
fn word_constant_mask(term: &OldMachineTerm) -> Option<(i128, &OldMachineTerm)> {
    let binary_term!(Bits32, BitwiseAnd, a, b) = term else {
        return None;
    };
    constant(Domain::UInt32, b)
        .map(|mask| (mask, a.as_ref()))
        .or_else(|| constant(Domain::UInt32, a).map(|mask| (mask, b.as_ref())))
}

/// The interval `[low, high]` of mathematical values taken modulo `domain`'s
/// width: shifted by the multiple of the modulus that lands its low end in
/// `domain`, or all of `domain` when it then does not fit.
fn wrap_interval(domain: Domain, low: i128, high: i128) -> (i128, i128) {
    wrap_range(domain.range(), low, high)
}

/// `wrap_interval` into the range `[min, max]`.
fn wrap_range((min, max): (i128, i128), low: i128, high: i128) -> (i128, i128) {
    let modulus = max - min + 1;
    let shift = (low - min).div_euclid(modulus) * modulus;
    let (low, high) = (low - shift, high - shift);
    if high <= max { (low, high) } else { (min, max) }
}

/// The domain a 64-bit operand's value is read in: unsigned for an unsigned
/// operation or constant, signed otherwise. Both readings bound each other
/// (`term_interval`), so either is sound.
fn word_domain(term: &OldMachineTerm) -> Domain {
    use OldMachineTerm as T;
    match term {
        uint64_constant!(_)
        | T::Binary {
            format: MachineIntegerType::UInt64,
            op:
                MachineBinaryOp::Add
                | MachineBinaryOp::Subtract
                | MachineBinaryOp::Multiply
                | MachineBinaryOp::Divide
                | MachineBinaryOp::Remainder
                | MachineBinaryOp::BitwiseAnd
                | MachineBinaryOp::BitwiseOr
                | MachineBinaryOp::BitwiseXor,
            ..
        }
        | T::Unary {
            format: MachineIntegerType::UInt64,
            op: MachineUnaryOp::BitwiseNot,
            ..
        }
        | cast_term!(UInt64From32, _)
        | cast_term!(UInt64FromInt32, _)
        | cast_term!(UInt64FromInt64, _) => Domain::UInt64,
        _ => Domain::Int64,
    }
}

/// `value ^ MIN` in a signed `domain`.
fn flip_sign(domain: Domain, value: i128) -> i128 {
    let min = domain.range().0;
    if value >= 0 { value + min } else { value - min }
}

/// A pointer offset as `value * width` for an `int32` value, or a constant
/// byte offset. Exact: the product is formed in 64 bits.
enum ScaledOffset {
    Scaled(crate::kernel::SharedMachineIntegerTerm, i64),
    Bytes(i64),
}

fn scaled_offset(offset: &crate::kernel::AddressOffset) -> Option<ScaledOffset> {
    match offset.view() {
        OffsetView::Int32Scaled { index, byte_width } if byte_width != 0 => {
            Some(ScaledOffset::Scaled(index, byte_width))
        }
        OffsetView::Constant(bytes) => Some(ScaledOffset::Bytes(bytes)),
        _ => None,
    }
}

/// `a == b` for two pointer offsets as an index-domain equality: equal widths
/// compare their values, and a constant byte offset that is a whole
/// number of elements compares the value with that count.
fn offset_equality(condition: &OldConditionTerm) -> Option<crate::kernel::StoredConditionTerm> {
    let OldConditionTerm::AddressOffsetEqual(a, b) = condition else {
        return None;
    };
    // Field offsets from equal bases (`p->size`, `q->size`) are equal
    // exactly when the bases are.
    if let Some((a, b)) = same_field_bases(a, b) {
        return offset_equality(&OldConditionTerm::AddressOffsetEqual(
            Box::new(a.clone()),
            Box::new(b.clone()),
        ));
    }
    // Wide scaled offsets also denote exact products, so cancelling their
    // common nonzero stride preserves equality and disequality. Keep the
    // full index domain; no low-word projection is involved.
    let wide = match (a.view(), b.view()) {
        (
            OffsetView::Int64Scaled {
                index: a,
                byte_width: wa,
                unsigned: ua,
            },
            OffsetView::Int64Scaled {
                index: b,
                byte_width: wb,
                unsigned: ub,
            },
        ) if wa == wb && wa != 0 && ua == ub => Some((a, b)),
        (
            OffsetView::Int64Scaled {
                index: value,
                byte_width,
                unsigned,
            },
            OffsetView::Constant(bytes),
        )
        | (
            OffsetView::Constant(bytes),
            OffsetView::Int64Scaled {
                index: value,
                byte_width,
                unsigned,
            },
        ) if bytes.checked_rem(byte_width) == Some(0) => {
            let count = bytes.checked_div(byte_width)?;
            let count = if unsigned {
                OldMachineTerm::uint64_constant(u64::try_from(count).ok()?)
            } else {
                OldMachineTerm::int64_constant(count)
            };
            Some((value, V::Old(&count).retain(MachineIntegerType::Int64)))
        }
        _ => None,
    };
    if let Some((a, b)) = wide {
        // Equality compares all 64 bits. The native int64 equality accepted
        // either literal spelling; the shared observation needs the literal
        // expressed at its signed comparison format.
        let operands = [a.operand_view(), b.operand_view()];
        let literals = operands.map(|operand| {
            operand
                .uint64_constant()
                .map(|bits| OldMachineTerm::int64_constant(bits as i64))
        });
        return Some(
            crate::kernel::machine_integer::comparison::condition_for_operand_views(
                MachineIntegerType::Int64,
                CompareRelation::Equal,
                std::array::from_fn(|i| literals[i].as_ref().map(V::Old).unwrap_or(operands[i])),
            ),
        );
    }
    let (a, b) = match (scaled_offset(a)?, scaled_offset(b)?) {
        (ScaledOffset::Scaled(a, wa), ScaledOffset::Scaled(b, wb)) if wa == wb => (
            a.operand_view().retain(MachineIntegerType::Int32),
            b.operand_view().retain(MachineIntegerType::Int32),
        ),
        (ScaledOffset::Scaled(value, width), ScaledOffset::Bytes(bytes))
        | (ScaledOffset::Bytes(bytes), ScaledOffset::Scaled(value, width))
            if bytes % width == 0 =>
        {
            let count = i32::try_from(bytes / width).ok()?;
            (
                value.operand_view().retain(MachineIntegerType::Int32),
                V::Old(&OldMachineTerm::constant(count as u32)).retain(MachineIntegerType::Int32),
            )
        }
        _ => return None,
    };
    Some(
        crate::kernel::machine_integer::comparison::condition_for_operand_views(
            MachineIntegerType::Int32,
            CompareRelation::Equal,
            [a.operand_view(), b.operand_view()],
        ),
    )
}

/// The bases of two offsets that add one constant field offset to each
/// (`p->size` and `q->size`): the offsets are equal exactly when the bases
/// are, since adding one constant is injective.
fn same_field_bases<'a>(
    a: &'a AddressOffset,
    b: &'a AddressOffset,
) -> Option<(&'a AddressOffset, &'a AddressOffset)> {
    match (a.view(), b.view()) {
        (OffsetView::Add(a_base, a_field), OffsetView::Add(b_base, b_field))
            if matches!(
                (a_field.view(), b_field.view()),
                (OffsetView::Constant(a_field), OffsetView::Constant(b_field)) if a_field == b_field
            ) =>
        {
            Some((a_base, b_base))
        }
        _ => None,
    }
}

/// Two pointer offsets that cannot be equal whatever their values: a
/// constant byte offset that no whole number of `int32` elements reaches.
fn offset_mismatch(
    a: &crate::kernel::AddressOffset,
    b: &crate::kernel::AddressOffset,
) -> Option<bool> {
    match (scaled_offset(a)?, scaled_offset(b)?) {
        (ScaledOffset::Scaled(_, width), ScaledOffset::Bytes(bytes))
        | (ScaledOffset::Bytes(bytes), ScaledOffset::Scaled(_, width)) => {
            let count = bytes / width;
            (bytes % width != 0 || i32::try_from(count).is_err()).then_some(false)
        }
        _ => None,
    }
}

/// Known low bits of 64-bit values: `term ≡ r (mod 2^k)`, from facts
/// `x & (2^k - 1) == c` and from 64-bit equalities, which define one side's
/// residue through the other's. Residues survive wrapping, so they relate
/// `addr + 1` to `addr` where a difference link (which needs no wrap) does
/// not: an 8-aligned `addr` gives `(addr + 1) & 3 == 1`.
#[derive(Clone, Debug, Default)]
struct Residues {
    known: PersistentMap<OperandKey, Residue>,
    native_keys: PersistentMap<OldMachineTerm, OperandKey>,
    has_shared_sources: bool,
    /// The terms each term was stated equal to, at most `EDGE_LIMIT` each.
    equal_to: PersistentMap<OperandKey, crate::persistent::PersistentSet<OperandKey>>,
}

/// `value mod 2^bits`, with `bits == 64` the exact value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Residue {
    bits: u32,
    value: u64,
}

impl Residue {
    fn new(bits: u32, value: u64) -> Self {
        let bits = bits.min(64);
        Self {
            bits,
            value: value & low_mask(bits),
        }
    }

    fn exact(value: u64) -> Self {
        Self::new(64, value)
    }

    fn combine(self, other: Self, op: impl Fn(u64, u64) -> u64) -> Self {
        Self::new(self.bits.min(other.bits), op(self.value, other.value))
    }

    fn better(a: Option<Self>, b: Option<Self>) -> Option<Self> {
        match (a, b) {
            (Some(a), Some(b)) => Some(if b.bits > a.bits { b } else { a }),
            (a, b) => a.or(b),
        }
    }
}

fn low_mask(bits: u32) -> u64 {
    if bits >= 64 {
        u64::MAX
    } else {
        (1u64 << bits) - 1
    }
}

impl Residues {
    /// How far a residue follows stated equalities and term structure.
    const DEPTH: u32 = 6;

    fn admission_key(&mut self, term: V<'_>) -> OperandKey {
        if let V::Old(written) = term {
            if let Some(key) = self.native_keys.get(written) {
                return key.clone();
            }
            let key = crate::kernel::SharedMachineIntegerTerm::import_arithmetic(
                MachineIntegerType::Int64,
                written,
            )
            .map(|shared| OperandKey::for_format(MachineIntegerType::Int64, shared.operand_view()))
            .unwrap_or_else(|| OperandKey::Written(written.clone()));
            self.native_keys.insert(written.clone(), key.clone());
            key
        } else {
            self.has_shared_sources = true;
            OperandKey::for_format(MachineIntegerType::Int64, term)
        }
    }

    fn query_key(&self, term: V<'_>) -> OperandKey {
        if let V::Old(written) = term {
            if let Some(key) = self.native_keys.get(written) {
                return key.clone();
            }
            if self.has_shared_sources
                && let Some(shared) = crate::kernel::SharedMachineIntegerTerm::import_arithmetic(
                    MachineIntegerType::Int64,
                    written,
                )
            {
                return OperandKey::for_format(MachineIntegerType::Int64, shared.operand_view());
            }
            return OperandKey::Written(written.clone());
        }
        OperandKey::for_format(MachineIntegerType::Int64, term)
    }

    fn constant(term: V<'_>) -> Option<u64> {
        term.int64_constant()
            .map(|value| value as u64)
            .or_else(|| term.uint64_constant())
    }

    fn assume_equal_views(&mut self, a: V<'_>, b: V<'_>) {
        charge();
        for (side, other) in [(a, b), (b, a)] {
            if let Some((
                MachineIntegerType::Int64 | MachineIntegerType::UInt64,
                MachineBinaryOp::BitwiseAnd,
                [x, mask],
            )) = side.binary()
                && let (Some(mask), Some(c)) = (Self::constant(mask), Self::constant(other))
                && mask != 0
                && mask & mask.wrapping_add(1) == 0
                && c & !mask == 0
            {
                let key = self.admission_key(x);
                self.known
                    .insert(key, Residue::new(64 - mask.leading_zeros(), c));
            }
            if Self::constant(side).is_none() {
                let key = self.admission_key(side);
                let set = self.equal_to.get(&key).cloned().unwrap_or_default();
                if set.len() < EDGE_LIMIT {
                    let other = self.admission_key(other);
                    self.equal_to.insert(key, set.with_value(other));
                }
            }
        }
    }

    fn decide_equal_views(&self, a: V<'_>, b: V<'_>) -> Option<bool> {
        let (a, b) = (self.residue(a, Self::DEPTH)?, self.residue(b, Self::DEPTH)?);
        let bits = a.bits.min(b.bits);
        if (a.value ^ b.value) & low_mask(bits) != 0 {
            return Some(false);
        }
        (a.bits == 64 && b.bits == 64).then_some(true)
    }

    fn residue(&self, term: V<'_>, depth: u32) -> Option<Residue> {
        charge();
        if let Some(value) = Self::constant(term) {
            return Some(Residue::exact(value));
        }
        let key = self.query_key(term);
        let mut best = self.known.get(&key).copied();
        if depth == 0 {
            return best;
        }
        if let Some(equal) = self.equal_to.get(&key) {
            for other in equal.iter().take(EDGE_LIMIT) {
                best = Residue::better(best, self.residue(other.operand_view(), depth - 1));
            }
        }
        let structural =
            if let Some((MachineIntegerType::Int64 | MachineIntegerType::UInt64, op, [a, b])) =
                term.binary()
            {
                match op {
                    MachineBinaryOp::Add => self
                        .residue(a, depth - 1)
                        .zip(self.residue(b, depth - 1))
                        .map(|(a, b)| a.combine(b, u64::wrapping_add)),
                    MachineBinaryOp::Subtract => self
                        .residue(a, depth - 1)
                        .zip(self.residue(b, depth - 1))
                        .map(|(a, b)| a.combine(b, u64::wrapping_sub)),
                    MachineBinaryOp::BitwiseAnd
                    | MachineBinaryOp::BitwiseOr
                    | MachineBinaryOp::BitwiseXor => {
                        let (operand, c) = match (Self::constant(a), Self::constant(b)) {
                            (_, Some(c)) => (a, c),
                            (Some(c), _) => (b, c),
                            _ => return best,
                        };
                        let x = self.residue(operand, depth - 1);
                        match op {
                            MachineBinaryOp::BitwiseAnd => {
                                let cleared = Residue::new(c.trailing_zeros(), 0);
                                let known = x.map(|x| {
                                    if c & !low_mask(x.bits) == 0 {
                                        Residue::exact(x.value & c)
                                    } else {
                                        Residue::new(x.bits, x.value & c)
                                    }
                                });
                                Residue::better(known, (cleared.bits > 0).then_some(cleared))
                            }
                            MachineBinaryOp::BitwiseOr => {
                                x.map(|x| Residue::new(x.bits, x.value | c))
                            }
                            _ => x.map(|x| Residue::new(x.bits, x.value ^ c)),
                        }
                    }
                    _ => None,
                }
            } else if let V::Old(OldMachineTerm::IntegerAddress(pointer, _)) = term {
                self.address_residue(pointer, depth - 1)
            } else {
                None
            };
        Residue::better(best, structural)
    }

    /// `addr(p + o)` is `addr(p) + o`: the address of a pointer whose
    /// offset is a sum, read through the address of one summand's pointer.
    fn address_residue(&self, pointer: &Address, depth: u32) -> Option<Residue> {
        let OffsetView::Add(left, right) = pointer.offset.view() else {
            return None;
        };
        let mut best = None;
        for (base, offset) in [(left, right), (right, left)] {
            let base = OldMachineTerm::IntegerAddress(
                Box::new(pointer.with_offset(base.clone())),
                crate::kernel::AddressObjectClass::NONE,
            );
            let found = self
                .residue(V::Old(&base), depth)
                .zip(offset_residue(offset))
                .map(|(a, b)| a.combine(b, u64::wrapping_add));
            best = Residue::better(best, found);
        }
        best
    }
}

/// The residue of a pointer offset's byte count: exact for constants, and
/// `0 mod 2^tz(w)` for `w` times an unknown index.
fn offset_residue(offset: &AddressOffset) -> Option<Residue> {
    charge();
    match offset.view() {
        OffsetView::Constant(bytes) => Some(Residue::exact(bytes as u64)),
        OffsetView::Int32Scaled { index, byte_width } => {
            match index.operand_view().word32_constant() {
                Some(index) => Some(Residue::exact(
                    i64::from(index as i32).wrapping_mul(byte_width) as u64,
                )),
                None => (byte_width != 0).then(|| Residue::new(byte_width.trailing_zeros(), 0)),
            }
        }
        OffsetView::Int64Scaled { byte_width, .. } => {
            (byte_width != 0).then(|| Residue::new(byte_width.trailing_zeros(), 0))
        }
        OffsetView::Add(a, b) => offset_residue(a)
            .zip(offset_residue(b))
            .map(|(a, b)| a.combine(b, u64::wrapping_add)),
        _ => None,
    }
}

/// Equality and disequality between pointer terms, as a union-find with
/// union by size (so a find walks at most a logarithmic chain) and, per
/// class root, the pointers known unequal to the class. A union merges the
/// smaller class's disequalities into the larger's.
#[derive(Clone, Debug, Default)]
struct PointerClasses {
    ids: PersistentMap<Address, NodeId>,
    terms: PersistentMap<NodeId, Address>,
    /// The ids of the pointers with each offset, for an offset question.
    by_offset: PersistentMap<AddressOffset, crate::persistent::PersistentSet<NodeId>>,
    parent: PersistentMap<NodeId, NodeId>,
    size: PersistentMap<NodeId, usize>,
    unequal: PersistentMap<NodeId, crate::persistent::PersistentSet<NodeId>>,
    next: NodeId,
}

impl PointerClasses {
    fn id(&mut self, pointer: &Address) -> NodeId {
        if let Some(id) = self.ids.get(pointer) {
            return *id;
        }
        charge();
        let id = self.next;
        self.next += 1;
        self.ids.insert(pointer.clone(), id);
        self.terms.insert(id, pointer.clone());
        let mut same_offset = self
            .by_offset
            .get(&pointer.offset)
            .cloned()
            .unwrap_or_default();
        same_offset = same_offset.with_value(id);
        self.by_offset.insert(pointer.offset.clone(), same_offset);
        id
    }

    fn find(&self, mut id: NodeId) -> NodeId {
        while let Some(parent) = self.parent.get(&id) {
            charge();
            id = *parent;
        }
        id
    }

    /// Whether two class roots are known unequal, from the smaller of their
    /// disequality sets. Past `EDGE_LIMIT` entries it answers no, which
    /// only answers less.
    fn roots_unequal(&self, a: NodeId, b: NodeId) -> bool {
        let empty = crate::persistent::PersistentSet::default();
        let (a_set, b_set) = (
            self.unequal.get(&a).unwrap_or(&empty),
            self.unequal.get(&b).unwrap_or(&empty),
        );
        let (set, other) = if a_set.len() <= b_set.len() {
            (a_set, b)
        } else {
            (b_set, a)
        };
        set.iter().take(EDGE_LIMIT).any(|id| {
            charge();
            self.find(*id) == other
        })
    }

    /// Records `a == b` (`value`) or `a != b`; false when that contradicts
    /// what is recorded.
    fn assume(&mut self, a: &Address, b: &Address, value: bool) -> bool {
        let (a, b) = (self.id(a), self.id(b));
        let (root_a, root_b) = (self.find(a), self.find(b));
        if !value {
            if root_a == root_b {
                return false;
            }
            for (root, other) in [(root_a, b), (root_b, a)] {
                let set = self.unequal.get(&root).cloned().unwrap_or_default();
                self.unequal.insert(root, set.with_value(other));
            }
            return true;
        }
        if root_a == root_b {
            return true;
        }
        if self.roots_unequal(root_a, root_b) {
            return false;
        }
        let size = |root| self.size.get(&root).copied().unwrap_or(1);
        let (small, large) = if size(root_a) <= size(root_b) {
            (root_a, root_b)
        } else {
            (root_b, root_a)
        };
        let merged = size(small) + size(large);
        self.parent.insert(small, large);
        self.size.insert(large, merged);
        if let Some(moved) = self.unequal.get(&small).cloned() {
            let mut set = self.unequal.get(&large).cloned().unwrap_or_default();
            for id in moved.iter() {
                charge();
                set = set.with_value(*id);
            }
            self.unequal.insert(large, set);
            self.unequal.remove(&small);
        }
        true
    }

    fn decide(&self, a: &Address, b: &Address) -> Option<bool> {
        let (a, b) = (self.ids.get(a)?, self.ids.get(b)?);
        let (root_a, root_b) = (self.find(*a), self.find(*b));
        if root_a == root_b {
            Some(true)
        } else {
            self.roots_unequal(root_a, root_b).then_some(false)
        }
    }

    /// `a == b` for two offsets of one block, read from recorded pointers
    /// in a common block with those offsets: such pointers are equal
    /// exactly when their offsets are.
    fn decide_offsets(&self, a: &AddressOffset, b: &AddressOffset) -> Option<bool> {
        let (with_a, with_b) = (self.by_offset.get(a)?, self.by_offset.get(b)?);
        let pairs = with_a
            .iter()
            .flat_map(|left| with_b.iter().map(move |right| (left, right)));
        for (left, right) in pairs.take(EDGE_LIMIT) {
            charge();
            let (left, right) = (self.terms.get(left)?, self.terms.get(right)?);
            if left.base != right.base {
                continue;
            }
            if let Some(answer) = self.decide(left, right) {
                return Some(answer);
            }
        }
        None
    }
}

/// A sum or difference with a constant, as its other operand and the
/// constant added.
fn modular_parts(domain: Domain, term: &OldMachineTerm) -> Option<(&OldMachineTerm, i128)> {
    use OldMachineTerm as T;
    match (domain, term) {
        (Domain::Int32, binary_term!(Bits32, Add, a, b))
        | (
            Domain::Int64,
            T::Binary {
                format: MachineIntegerType::Int64,
                op: MachineBinaryOp::Add,
                left: a,
                right: b,
            },
        )
        | (
            Domain::UInt64,
            T::Binary {
                format: MachineIntegerType::UInt64,
                op: MachineBinaryOp::Add,
                left: a,
                right: b,
            },
        ) => match (constant(domain, a), constant(domain, b)) {
            (_, Some(k)) => Some((a.as_ref(), k)),
            (Some(k), _) => Some((b.as_ref(), k)),
            _ => None,
        },
        (Domain::Int32, binary_term!(Bits32, Subtract, a, b))
        | (
            Domain::Int64,
            T::Binary {
                format: MachineIntegerType::Int64,
                op: MachineBinaryOp::Subtract,
                left: a,
                right: b,
            },
        )
        | (
            Domain::UInt64,
            T::Binary {
                format: MachineIntegerType::UInt64,
                op: MachineBinaryOp::Subtract,
                left: a,
                right: b,
            },
        ) => constant(domain, b).map(|k| (a.as_ref(), -k)),
        _ => None,
    }
}

/// `value` reduced modulo `domain`'s width, into `[0, 2^width)`.
fn wrap(domain: Domain, value: i128) -> i128 {
    let (min, max) = domain.range();
    value.rem_euclid(max - min + 1)
}

/// `term`'s value in `domain` when it is a constant there.
fn constant(domain: Domain, term: &OldMachineTerm) -> Option<i128> {
    match (domain, term) {
        // A `uint32` constant's word is the `Constant` of its bits (K1).
        (Domain::Int32, bits32_constant!(value)) => Some(i128::from(constant_u32(*value) as i32)),
        (Domain::Int64, int64_constant!(value)) => Some(i128::from(constant_i64(*value))),
        (Domain::UInt64, uint64_constant!(value)) => Some(i128::from(constant_u64(*value))),
        (Domain::UInt64, int64_constant!(value)) if constant_i64(*value) >= 0 => {
            Some(i128::from(constant_i64(*value)))
        }
        (Domain::UInt32, bits32_constant!(value)) => Some(i128::from(constant_u32(*value))),
        (Domain::Narrow(format), native_constant!(constant_format, bits))
            if *constant_format == format =>
        {
            crate::kernel::MachineIntegerConstant::from_term_bits(format.format(), *bits).to_i128()
        }
        _ => None,
    }
}

/// When `term` is a base plus a constant in `domain`, or a conversion that
/// keeps its operand's value: the base's domain, the base, the constant,
/// and whether only a non-negative base keeps its value.
fn link_parts(
    domain: Domain,
    term: &OldMachineTerm,
) -> Option<(Domain, &OldMachineTerm, i128, bool)> {
    use OldMachineTerm as T;
    match (domain, term) {
        // A 32-bit widening of a narrow value holds its operand's value, of
        // the operand's own format and range (rule K8, a relation across
        // widths).
        (
            Domain::Int32 | Domain::UInt32,
            T::Cast {
                spelling: MachineCastSpelling::Generic,
                value,
                from: source,
                to: destination,
            },
        ) if crate::kernel::is_narrow_widening32(*source, *destination) => {
            Some((Domain::Narrow(*source), value.as_ref(), 0, false))
        }
        // σ keeps every bit, so either 32-bit reading of σ(x) is the same
        // reading of `x`: a link of offset 0 in the domain ("Every format
        // its own nodes", step 4b; rule K3 read through σ's node).
        (
            Domain::Int32 | Domain::UInt32,
            T::Cast {
                spelling: MachineCastSpelling::Generic,
                value,
                from: source,
                to: destination,
            },
        ) if crate::kernel::is_sign_cast32(*source, *destination) => {
            Some((domain, value.as_ref(), 0, false))
        }
        (Domain::Int32, binary_term!(Bits32, Add, left, right))
        | (
            Domain::Int64,
            T::Binary {
                format: MachineIntegerType::Int64,
                op: MachineBinaryOp::Add,
                left,
                right,
            },
        )
        | (
            Domain::UInt64,
            T::Binary {
                format: MachineIntegerType::UInt64,
                op: MachineBinaryOp::Add,
                left,
                right,
            },
        ) => {
            if let Some(k) = constant(domain, right) {
                Some((domain, left, k, false))
            } else {
                constant(domain, left).map(|k| (domain, right.as_ref(), k, false))
            }
        }
        (Domain::Int32, binary_term!(Bits32, Subtract, left, right))
        | (
            Domain::Int64,
            T::Binary {
                format: MachineIntegerType::Int64,
                op: MachineBinaryOp::Subtract,
                left,
                right,
            },
        )
        | (
            Domain::UInt64,
            T::Binary {
                format: MachineIntegerType::UInt64,
                op: MachineBinaryOp::Subtract,
                left,
                right,
            },
        ) => constant(domain, right).map(|k| (domain, left.as_ref(), -k, false)),
        // Sign extension keeps every value.
        (Domain::Int64, cast_term!(Int64From32, inner)) => Some((Domain::Int32, inner, 0, false)),
        // Zero extension keeps the full unsigned word, including its high bit.
        (Domain::UInt64, cast_term!(UInt64From32, inner)) => {
            Some((Domain::UInt32, inner, 0, false))
        }
        // Reinterpreting a signed 64-bit value keeps a non-negative value.
        (Domain::UInt64, cast_term!(UInt64FromInt64, inner)) => {
            Some((Domain::Int64, inner, 0, true))
        }
        // Zero extension of an `int32` bit pattern keeps a non-negative
        // value; so does sign extension read as unsigned.
        (Domain::Int64, cast_term!(Int64FromUInt32, inner))
        | (Domain::UInt64, cast_term!(UInt64FromInt32, inner)) => {
            Some((Domain::Int32, inner, 0, true))
        }
        _ => None,
    }
}

/// The orders a condition with `value` states, as
/// `(domain, lower, upper, strict)` for `lower < upper` or `lower <= upper`;
/// a true equality is two. Empty for a fact difference logic does not
/// express.
fn condition_orders(
    condition: &OldConditionTerm,
    value: bool,
) -> Vec<(Domain, &OldMachineTerm, &OldMachineTerm, bool)> {
    use crate::kernel::BitvectorComparisonOp;
    use crate::kernel::machine_integer::{Relation, comparison::directed_machine_comparison};
    let Some((BitvectorComparisonOp::Compare(format, relation), left, right)) =
        condition.as_bitvector_comparison()
    else {
        return Vec::new();
    };
    if relation == CompareRelation::Equal {
        let domains = match (format, value) {
            (
                MachineIntegerType::Int32 | MachineIntegerType::UInt32 | MachineIntegerType::Int64,
                true,
            ) => equality_domains(format),
            _ => return Vec::new(),
        };
        return domains
            .iter()
            .flat_map(|&domain| [(domain, left, right, false), (domain, right, left, false)])
            .collect();
    }
    let Some(domain) = order_domain(format) else {
        return Vec::new();
    };
    let (relation, [left, right]) = directed_machine_comparison(relation, [left, right], value);
    vec![(domain, left, right, relation == Relation::Less)]
}

#[cfg(test)]
#[path = "difference_graph/tests.rs"]
pub(crate) mod tests;
