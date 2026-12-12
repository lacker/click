//! Tag arithmetic on pointer addresses.
//!
//! A word of the form `address(p) + t` is a tagged address. Addition and
//! subtraction keep that form by exact modular integer identities, so no
//! obligation is needed to track it. A bit operation relies on the low
//! address bits being zero: clearing tag bits with `& ~m` keeps the address
//! with a masked tag, reading them with `& m` yields the masked tag alone,
//! and setting them with `| b` folds into the tag. Each such step is valid
//! only when the pointer is aligned to the alignment the mask presumes and
//! the tag stays below it, so a tag can never carry into or read an address
//! bit. Evaluation never rewrites a word; the decision layer applies these
//! rules when their conditions are decided, and the cast back to a pointer
//! records the undecided ones as obligations.
//!
//! Every decision here also reports the exact facts it used, so a smart
//! closure can retain them and a simple `arithmetic using` step can check
//! the same decision from those facts alone.

use super::operators::BitwiseOperation;
use super::*;
use crate::kernel::OldMachineTerm;
use crate::kernel::{CompareRelation, MachineIntegerType, MachineOperandView};

#[derive(Clone)]
pub(in crate::kernel) struct TaggedAddress {
    pub(in crate::kernel) pointer: Address,
    pub(in crate::kernel) tag: crate::kernel::SharedMachineIntegerTerm,
    pub(in crate::kernel) object_class: Option<crate::kernel::effective_type::CAccessClass>,
}

/// The exact facts a decision consulted, and whether every step could name
/// its fact. An incomplete record still decides; it just cannot certify.
pub(in crate::kernel) struct UsedFacts {
    pub(in crate::kernel) premises: Vec<Proposition>,
    pub(in crate::kernel) complete: bool,
    /// Nesting of citing decisions in progress; a decision that re-enters
    /// itself through a tag relation stops here instead of recursing.
    pub(in crate::kernel) depth: u32,
    /// Leaves ask only the fast decisions (`fast_leaf_decision`), never the
    /// general decision: the difference graph's fast path uses these rules.
    pub(in crate::kernel) fast_only: bool,
}

/// How deep citing decisions may nest before falling back to the general
/// decider; a tagged word needs at most a few levels.
const MAX_CITING_DEPTH: u32 = 6;

impl Default for UsedFacts {
    fn default() -> Self {
        Self::new()
    }
}

impl UsedFacts {
    pub(in crate::kernel) fn new() -> Self {
        Self {
            premises: Vec::new(),
            complete: true,
            depth: 0,
            fast_only: false,
        }
    }

    /// A record whose leaves never ask the general decision.
    pub(in crate::kernel) fn fast_only() -> Self {
        Self {
            fast_only: true,
            ..Self::new()
        }
    }

    fn cite(&mut self, premise: Proposition) {
        if !self.premises.contains(&premise) {
            self.premises.push(premise);
        }
    }
}

/// How an undecided alignment or tag-bound condition is treated.
enum Undecided<'a> {
    /// Leave the word unrecognized.
    Reject,
    /// Record the condition as an obligation and continue.
    Oblige(&'a mut Vec<ProofObligation>),
}

/// A refuted condition names what the operation needed.
#[derive(Clone)]
pub(in crate::kernel) struct Refuted(pub(in crate::kernel) String);

/// Read a tag as uint64 using the C promotion rules. An existing uint64 keeps
/// its exact producer, even when the input is the numeric part of a pointer.
pub(super) fn tag_word(value: &ProgramValue) -> Option<KernelTerm> {
    if let ProgramValue::UInt64(word) = value.numeric_value() {
        return Some(word.operand_root().clone());
    }
    super::promote_program_path_root(value, MachineIntegerType::UInt64)
}

/// A tag sum with a zero side is the other side, so a tag read from a fact
/// such as `word == address(next) + color` is exactly `color`.
fn tag_constant(value: u64) -> crate::kernel::SharedMachineIntegerTerm {
    crate::kernel::SharedMachineIntegerTerm::intern(
        MachineIntegerType::UInt64,
        OldMachineTerm::uint64_constant(value),
    )
}

fn tag_binary(
    op: MachineBinaryOp,
    left: MachineOperandView<'_>,
    right: MachineOperandView<'_>,
) -> crate::kernel::SharedMachineIntegerTerm {
    let format = MachineIntegerType::UInt64;
    if let (MachineOperandView::Old(left), MachineOperandView::Old(right)) = (left, right) {
        return crate::kernel::SharedMachineIntegerTerm::intern(
            format,
            OldMachineTerm::machine_binary(format, op, left.clone(), right.clone()),
        );
    }
    let root = crate::kernel::KernelTerm::machine_binary_shared(
        format,
        op,
        [left, right]
            .map(|value| crate::kernel::KernelTerm::retained_machine_operand(format, value)),
    );
    crate::kernel::SharedMachineIntegerTerm::from_shared(
        format,
        crate::kernel::proof::term_rewrite::TermRewrite::checking_wide_syntax(&root),
    )
    .expect("retained tag arithmetic")
}

fn add_tag(
    left: MachineOperandView<'_>,
    right: MachineOperandView<'_>,
) -> crate::kernel::SharedMachineIntegerTerm {
    if left.uint64_constant() == Some(0) {
        return right.retain(MachineIntegerType::UInt64);
    }
    if right.uint64_constant() == Some(0) {
        return left.retain(MachineIntegerType::UInt64);
    }
    tag_binary(MachineBinaryOp::Add, left, right)
}

/// Numeric structural equality, independent of a retained leaf's exact
/// metadata identity. Native inputs may be imported; shared inputs stay shared.
pub(in crate::kernel) fn same_tag_syntax(
    left: &crate::kernel::SharedMachineIntegerTerm,
    right: &crate::kernel::SharedMachineIntegerTerm,
) -> bool {
    if left == right {
        return true;
    }
    let root = |value: &crate::kernel::SharedMachineIntegerTerm| {
        value.shared_operand().cloned().unwrap_or_else(|| {
            crate::kernel::KernelTerm::retained_machine_operand(
                MachineIntegerType::UInt64,
                value.operand_view(),
            )
        })
    };
    crate::kernel::shared_operand_leaf_pairs(MachineIntegerType::UInt64, &root(left), &root(right))
        .is_some_and(|pairs| pairs.is_empty())
}

fn tag_condition(
    relation: CompareRelation,
    left: MachineOperandView<'_>,
    right: MachineOperandView<'_>,
) -> StoredConditionTerm {
    crate::kernel::machine_integer::comparison::condition_for_operand_views(
        MachineIntegerType::UInt64,
        relation,
        [left, right],
    )
}

/// The alignment a tag-clearing mask presumes: `!mask + 1` when the mask
/// clears exactly the low bits.
fn clearing_mask_alignment(mask: u64) -> Option<u64> {
    let alignment = (!mask).checked_add(1)?;
    alignment.is_power_of_two().then_some(alignment)
}

/// The alignment a tag-reading mask presumes: `mask + 1` when the mask
/// selects exactly the low bits.
fn reading_mask_alignment(mask: u64) -> Option<u64> {
    let alignment = mask.checked_add(1)?;
    (alignment.is_power_of_two() && alignment > 1).then_some(alignment)
}

impl PureFactContext {
    /// Decides `condition` and cites the exact fact that settled it when one
    /// can be named: a stored fact in either orientation, an alignment base
    /// fact, or nothing for a constant or a structural pointer decision. Any
    /// other route leaves the record incomplete.
    pub(in crate::kernel) fn decide_citing(
        &self,
        condition: &StoredConditionTerm,
        used: &mut UsedFacts,
    ) -> Option<bool> {
        if let Some(value) = condition.producer_view().constant() {
            return Some(value);
        }
        let view = condition.producer_view();
        if view.is_integer_comparison() {
            for truth in [true, false] {
                if let Some(source) = self.selected_comparison_source(view, truth) {
                    used.cite(source.clone());
                    return Some(truth);
                }
            }
            if let Some(value) = self.condition_facts.stored_value(condition) {
                used.cite(Proposition::condition_is(condition.clone(), value));
                return Some(value);
            }
        } else if let Some((format, relation, [left, right])) = view.comparison() {
            let lookup = |a, b| {
                self.condition_facts
                    .retained_comparison_fact(format, relation, [a, b])
            };
            if let Some((source, truth)) = lookup(left, right).or_else(|| {
                (relation == crate::kernel::CompareRelation::Equal
                    && matches!(
                        format,
                        MachineIntegerType::Int32 | MachineIntegerType::Int64
                    ))
                .then(|| lookup(right, left))
                .flatten()
            }) {
                used.cite(Proposition::condition_is(source.clone(), truth));
                return Some(truth);
            }
            for truth in [true, false] {
                if let Some(source) = self.selected_comparison_source(view, truth) {
                    used.cite(source.clone());
                    return Some(truth);
                }
            }
        } else {
            let reversed = condition.mirrored_pointer_equality()?;
            if let Some((producer, truth)) = self
                .condition_facts
                .admitted_condition(condition)
                .or_else(|| self.condition_facts.admitted_condition(&reversed))
            {
                used.cite(Proposition::condition_is(producer.clone(), truth));
                return Some(truth);
            }
        }
        if let Some((pointer, alignment)) = condition.as_pointer_alignment()
            && let Some((aligned, premise)) =
                self.pointer_alignment_certificate_decision(pointer, alignment)
        {
            if let Some(premise) = premise {
                used.cite(premise);
            }
            return Some(aligned);
        }
        if let Some([left, right]) = view.pointer_addresses() {
            let (left, right) = (left.written().ok()?, right.written().ok()?);
            if left == right {
                return Some(true);
            }
            if left.blocks_proven_distinct(right) {
                return Some(false);
            }
        }
        if used.depth < MAX_CITING_DEPTH {
            used.depth += 1;
            let nested = self.decide_pointer_comparison_citing(view, used);
            used.depth -= 1;
            if let Some(decided) = nested {
                return Some(decided);
            }
        }
        // Shared mask equalities retain the same bound evidence as the
        // native pointer-word route above.
        if used.depth < MAX_CITING_DEPTH {
            used.depth += 1;
            let decided = self.decide_shared_mask_zero(view, used);
            used.depth -= 1;
            if let Some(value) = decided {
                return Some(value);
            }
        }
        let decided = if used.fast_only {
            if view.comparison().is_some() {
                self.stored_difference_decision(condition)
            } else {
                condition
                    .is_pointer_equality()
                    .then_some(condition)
                    .and_then(|condition| self.fast_leaf_decision(condition, &[]))
            }
        } else {
            self.decide_boolean_operand(view)
        };
        if decided.is_some() {
            used.complete = false;
        }
        decided
    }
}

/// A mask covering every possible tag bit. Symbolic tags use only exact
/// scalar bounds, so lookup work is independent of unrelated assumptions.
pub(in crate::kernel) fn tag_bound_citing(
    term: MachineOperandView<'_>,
    assumptions: &PureFactContext,
    used: &mut UsedFacts,
) -> Option<u64> {
    use crate::kernel::MachineCastSpelling as E;
    use MachineIntegerType as T;
    use MachineOperandView as V;
    if let Some(mask) = tag_bound(term) {
        return Some(mask);
    }
    let (format, value, signed) = match term.cast() {
        Some((E::UInt64FromInt32, T::Int32, T::UInt64, value)) => (T::Int32, value, true),
        Some((E::UInt64FromInt64, T::Int64, T::UInt64, value)) => (T::Int64, value, true),
        Some((E::UInt64From32, T::UInt32, T::UInt64, value)) => (T::UInt32, value, false),
        _ if term.variable().is_some() || term.read().is_some() => (T::UInt64, term, false),
        _ => return None,
    };
    let bounds = match format {
        T::Int32 => &assumptions.signed_order_bounds,
        T::UInt32 => &assumptions.uint32_order_bounds,
        T::Int64 => &assumptions.int64_signed_order_bounds,
        T::UInt64 => &assumptions.uint64_order_bounds,
        _ => unreachable!("tag bound format"),
    };
    let constant = |value| match format {
        T::Int32 | T::UInt32 => OldMachineTerm::constant(value),
        T::Int64 => OldMachineTerm::int64_constant(i64::from(value)),
        T::UInt64 => OldMachineTerm::uint64_constant(u64::from(value)),
        _ => unreachable!("tag bound format"),
    };
    // The common order index selects the original premise for this exact
    // non-strict edge. No other bounds or equality classes are searched.
    fn exact(
        bounds: &crate::kernel::assumptions::retained_order_bounds::OrderBoundIndex,
        left: MachineOperandView<'_>,
        right: MachineOperandView<'_>,
        used: &mut UsedFacts,
    ) -> bool {
        if let Some(source) = bounds.exact_source(left, right, false) {
            used.cite(source.clone());
            true
        } else {
            false
        }
    }
    if signed && !exact(bounds, V::Old(&constant(0)), value, used) {
        return None;
    }
    for mask in [1u32, 3, 7] {
        if exact(bounds, value, V::Old(&constant(mask)), used) {
            return Some(u64::from(mask));
        }
    }
    None
}

fn require(
    form: &TaggedAddress,
    alignment: u64,
    operation: &str,
    assumptions: &PureFactContext,
    undecided: &mut Undecided<'_>,
    used: &mut UsedFacts,
) -> Result<bool, Refuted> {
    let conditions = [
        (
            StoredConditionTerm::pointer_aligned(form.pointer.clone(), alignment),
            format!("the pointer aligned to {alignment} bytes"),
        ),
        (
            tag_condition(
                CompareRelation::LessThan,
                form.tag.operand_view(),
                MachineOperandView::Old(&OldMachineTerm::uint64_constant(alignment)),
            ),
            format!("the tag below {alignment}"),
        ),
    ];
    for (index, (condition, what)) in conditions.into_iter().enumerate() {
        if index == 1
            && tag_bound_citing(form.tag.operand_view(), assumptions, used)
                .is_some_and(|mask| mask < alignment)
        {
            continue;
        }
        match assumptions.decide_citing(&condition, used) {
            Some(true) => {}
            Some(false) => {
                return Err(Refuted(format!(
                    "{operation} on a tagged pointer address needs {what}, which is refuted"
                )));
            }
            None => match undecided {
                Undecided::Reject => return Ok(false),
                Undecided::Oblige(obligations) => {
                    let context = format!("{operation} on a tagged pointer address needs {what}");
                    if add_proof_obligation_with_context(
                        obligations,
                        assumptions,
                        Proposition::condition_is(condition, true),
                        Some(&context),
                    )
                    .is_none()
                    {
                        return Err(Refuted(format!("{context}, which is refuted")));
                    }
                }
            },
        }
    }
    Ok(true)
}

// The context identity includes the admitted facts and logical-read generation.
// Cache only shared entries: a native input still has its existing tree walk.
// Evidence travels with an answer, including facts consulted before a miss.
type TagFormKey = (u64, u64, bool, bool, u32);
#[derive(Clone)]
struct CachedTagForm {
    result: Result<Option<TaggedAddress>, Refuted>,
    premises: Vec<Proposition>,
    complete: bool,
    /// The fact-stability audit's fact-chosen routes the uncached form
    /// took, replayed on a hit; empty with the audit off.
    chosen: Vec<&'static str>,
}
thread_local! {
    static SHARED_TAG_FORMS: std::cell::RefCell<std::collections::HashMap<TagFormKey, CachedTagForm>> = Default::default();
}

fn form_of(
    term: MachineOperandView<'_>,
    assumptions: &PureFactContext,
    undecided: &mut Undecided<'_>,
    used: &mut UsedFacts,
    through_facts: bool,
) -> Result<Option<TaggedAddress>, Refuted> {
    let MachineOperandView::Shared(root) = term else {
        return form_of_uncached(term, assumptions, undecided, used, through_facts);
    };
    if !matches!(undecided, Undecided::Reject) {
        return form_of_uncached(term, assumptions, undecided, used, through_facts);
    }
    let _scope = crate::kernel::assumptions::PureFactContextIdScope::enter(assumptions);
    let key = (
        root.id(),
        crate::kernel::assumptions::dag_memo_assumptions_id(assumptions),
        through_facts,
        used.fast_only,
        used.depth,
    );
    if let Some(hit) = SHARED_TAG_FORMS.with(|cache| cache.borrow().get(&key).cloned()) {
        for premise in hit.premises {
            used.cite(premise);
        }
        used.complete &= hit.complete;
        for route in hit.chosen {
            crate::kernel::fact_stability::chosen_by_facts(route);
        }
        return hit.result;
    }
    let epoch = crate::kernel::assumptions::incomplete_reasoning_epoch();
    let choices = crate::kernel::fact_stability::choice_mark();
    let mut local = UsedFacts {
        depth: used.depth,
        fast_only: used.fast_only,
        ..UsedFacts::new()
    };
    let result = form_of_uncached(term, assumptions, undecided, &mut local, through_facts);
    if crate::kernel::assumptions::incomplete_reasoning_epoch() == epoch {
        SHARED_TAG_FORMS.with(|cache| {
            cache.borrow_mut().insert(
                key,
                CachedTagForm {
                    result: result.clone(),
                    premises: local.premises.clone(),
                    complete: local.complete,
                    chosen: crate::kernel::fact_stability::choices_since(choices),
                },
            )
        });
    }
    for premise in local.premises {
        used.cite(premise);
    }
    used.complete &= local.complete;
    result
}

fn form_of_uncached(
    term: MachineOperandView<'_>,
    assumptions: &PureFactContext,
    undecided: &mut Undecided<'_>,
    used: &mut UsedFacts,
    through_facts: bool,
) -> Result<Option<TaggedAddress>, Refuted> {
    crate::instrumentation::record_deterministic_work(1);
    // A structural miss says nothing about an exact address equation for
    // the complete word. In particular, an opaque input of `word & ~mask`
    // must not hide a checked `(word & ~mask) == address(p)` premise.
    let direct = structural_form_of(term, assumptions, undecided, used, through_facts)?;
    if direct.is_some() || !through_facts {
        return Ok(direct);
    }
    // One exact recorded 64-bit equality may name the word's address form,
    // as a resource fact `word == address(next) + tag` does. Only an equal
    // that mentions an address can (`structural_form_of`), so read those.
    for (equal, source) in assumptions.recorded_uint64_address_equals(term) {
        if let Some(form) = form_of(equal, assumptions, undecided, used, false)? {
            crate::kernel::fact_stability::chosen_by_facts(
                "tagged address from a recorded word equality",
            );
            used.cite(source.clone());
            return Ok(Some(form));
        }
    }
    // A native C read can be named by a retained specification comparison.
    // Query the same selected operand index for either carrier.
    for (equal, source) in assumptions
        .equality_graph
        .admitted
        .wide_constant_sources
        .normalized_neighbors(
            &crate::kernel::assumptions::checked_scalar_facts::ScalarOperandKey::for_format(
                MachineIntegerType::UInt64,
                term,
            ),
        )
    {
        if let Some(form) = form_of(equal, assumptions, undecided, used, false)? {
            crate::kernel::fact_stability::chosen_by_facts(
                "tagged address from a retained specification comparison",
            );
            used.cite(source.clone());
            return Ok(Some(form));
        }
    }
    // Or one recorded about a word the equality graph proves equal to this
    // one: a read spelled through one alias, the fact through another. The
    // graph's equality is not a named premise, so the record cannot certify.
    for endpoint in assumptions
        .equality_graph
        .wide_equation_endpoints_equal_to(term)
    {
        crate::instrumentation::record_deterministic_work(1);
        if term.retain(MachineIntegerType::UInt64)
            == endpoint.operand_view().retain(MachineIntegerType::UInt64)
        {
            continue;
        }
        for (equal, fact) in assumptions.recorded_uint64_address_equals(endpoint.operand_view()) {
            if let Some(form) = form_of(equal, assumptions, undecided, used, false)? {
                crate::kernel::fact_stability::chosen_by_facts(
                    "tagged address from an equal word's recorded equality",
                );
                used.cite(fact.clone());
                used.complete = false;
                return Ok(Some(form));
            }
        }
    }
    Ok(None)
}

fn structural_form_of(
    term: MachineOperandView<'_>,
    assumptions: &PureFactContext,
    undecided: &mut Undecided<'_>,
    used: &mut UsedFacts,
    through_facts: bool,
) -> Result<Option<TaggedAddress>, Refuted> {
    let leaf = match term {
        MachineOperandView::Shared(root) => root
            .machine_conversion_leaf()
            .map(MachineOperandView::Old)
            .unwrap_or(term),
        _ => term,
    };
    if let MachineOperandView::Old(OldMachineTerm::IntegerAddress(pointer, class)) = leaf {
        return Ok(Some(TaggedAddress {
            pointer: pointer.as_ref().clone(),
            object_class: class.class(),
            tag: tag_constant(0),
        }));
    }
    let direct = match term.binary() {
        Some((MachineIntegerType::UInt64, MachineBinaryOp::Add, [left, right])) => {
            if let Some(form) = form_of(left, assumptions, undecided, used, through_facts)? {
                Some(TaggedAddress {
                    pointer: form.pointer,
                    object_class: form.object_class,
                    tag: add_tag(form.tag.operand_view(), right),
                })
            } else {
                form_of(right, assumptions, undecided, used, through_facts)?.map(|form| {
                    TaggedAddress {
                        pointer: form.pointer,
                        object_class: form.object_class,
                        tag: add_tag(left, form.tag.operand_view()),
                    }
                })
            }
        }
        Some((MachineIntegerType::UInt64, MachineBinaryOp::Subtract, [left, right])) => {
            form_of(left, assumptions, undecided, used, through_facts)?.map(|form| TaggedAddress {
                pointer: form.pointer,
                object_class: form.object_class,
                tag: tag_binary(MachineBinaryOp::Subtract, form.tag.operand_view(), right),
            })
        }
        Some((
            MachineIntegerType::UInt64,
            op @ (MachineBinaryOp::BitwiseAnd | MachineBinaryOp::BitwiseOr),
            [left, right],
        )) => {
            let operation = if op == MachineBinaryOp::BitwiseAnd {
                BitwiseOperation::And
            } else {
                BitwiseOperation::Or
            };
            // The tag side is a constant, or for `|` a masked term `x & m`
            // (rbtree's `rb_color(rb) | (unsigned long)p`), whose bound the
            // mask constant gives.
            let masked_bound = |term: MachineOperandView<'_>, used: &mut UsedFacts| {
                tag_bound_citing(term, assumptions, used)
            };
            let (inner, tag, constant) = match (left.uint64_constant(), right.uint64_constant()) {
                (None, Some(constant)) => (left, None, constant),
                (Some(constant), None) => (right, None, constant),
                (None, None) if matches!(operation, BitwiseOperation::Or) => {
                    let cited = used.premises.len();
                    let bounds = (masked_bound(left, used), masked_bound(right, used));
                    if bounds.0.is_some() != bounds.1.is_some() && used.premises.len() > cited {
                        crate::kernel::fact_stability::chosen_by_facts(
                            "tag side of `|` chosen by a fact bound",
                        );
                    }
                    match bounds {
                        (None, Some(bound)) => {
                            (left, Some(right.retain(MachineIntegerType::UInt64)), bound)
                        }
                        (Some(bound), None) => {
                            (right, Some(left.retain(MachineIntegerType::UInt64)), bound)
                        }
                        _ => return Ok(None),
                    }
                }
                _ => return Ok(None),
            };
            let Some(form) = form_of(inner, assumptions, undecided, used, through_facts)? else {
                return Ok(None);
            };
            match operation {
                BitwiseOperation::And => {
                    let Some(alignment) = clearing_mask_alignment(constant) else {
                        return Ok(None);
                    };
                    if !require(
                        &form,
                        alignment,
                        "clearing tag bits",
                        assumptions,
                        undecided,
                        used,
                    )? {
                        return Ok(None);
                    }
                    let cited = used.premises.len();
                    let cleared = tag_bound_citing(form.tag.operand_view(), assumptions, used)
                        .is_some_and(|mask| mask & constant == 0);
                    if cleared && used.premises.len() > cited {
                        crate::kernel::fact_stability::chosen_by_facts(
                            "tag cleared by a fact bound",
                        );
                    }
                    Some(TaggedAddress {
                        pointer: form.pointer,
                        object_class: form.object_class,
                        tag: if cleared {
                            tag_constant(0)
                        } else {
                            tag_binary(
                                MachineBinaryOp::BitwiseAnd,
                                form.tag.operand_view(),
                                MachineOperandView::Old(&OldMachineTerm::uint64_constant(constant)),
                            )
                        },
                    })
                }
                BitwiseOperation::Or => {
                    let Some(alignment) = constant
                        .checked_add(1)
                        .and_then(u64::checked_next_power_of_two)
                    else {
                        return Ok(None);
                    };
                    if constant != 0
                        && !require(
                            &form,
                            alignment,
                            "setting tag bits",
                            assumptions,
                            undecided,
                            used,
                        )?
                    {
                        return Ok(None);
                    }
                    Some(TaggedAddress {
                        pointer: form.pointer,
                        object_class: form.object_class,
                        tag: tag_binary(
                            MachineBinaryOp::BitwiseOr,
                            form.tag.operand_view(),
                            tag.unwrap_or_else(|| tag_constant(constant)).operand_view(),
                        ),
                    })
                }
                BitwiseOperation::Xor => None,
            }
        }
        _ => None,
    };
    Ok(direct)
}

/// `term` as `address(pointer) + tag` using only decided conditions.
pub(in crate::kernel) fn tagged_address_form_view(
    term: MachineOperandView<'_>,
    assumptions: &PureFactContext,
    used: &mut UsedFacts,
) -> Option<TaggedAddress> {
    form_of(term, assumptions, &mut Undecided::Reject, used, true)
        .ok()
        .flatten()
}

pub(in crate::kernel) fn tagged_address_form(
    term: &OldMachineTerm,
    assumptions: &PureFactContext,
    used: &mut UsedFacts,
) -> Option<TaggedAddress> {
    tagged_address_form_view(MachineOperandView::Old(term), assumptions, used)
}

thread_local! {
    // Bounds depend only on syntax. Cache each shared node once per
    // verification, including misses, across changing proof contexts.
    static SHARED_TAG_BOUNDS: std::cell::RefCell<std::collections::HashMap<u64, Option<u64>>> = Default::default();
}

pub(in crate::kernel) fn clear_tag_bound_cache() {
    SHARED_TAG_BOUNDS.with(|cache| cache.borrow_mut().clear());
    SHARED_TAG_FORMS.with(|cache| cache.borrow_mut().clear());
}

/// An upper bound on a tag term: a constant is its own bound, `x & m` is
/// bounded by `m`, and `a | b` by the all-ones value covering both bounds.
pub(in crate::kernel) fn tag_bound(term: MachineOperandView<'_>) -> Option<u64> {
    enum Task<'a> {
        Read(MachineOperandView<'a>),
        AfterLeft(Option<u64>, MachineOperandView<'a>),
        FinishOr(Option<u64>, u64),
    }
    // Match the native rule's literal roots. A constant arithmetic expression
    // is simplified by checking elsewhere, not by this tag-bound rule.
    let literal = |term: MachineOperandView<'_>| term.written_literal()?.unsigned64();
    SHARED_TAG_BOUNDS.with(|cache| {
        let mut cache = cache.borrow_mut();
        let mut pending = vec![Task::Read(term)];
        let mut values: Vec<Option<u64>> = Vec::new();
        while let Some(task) = pending.pop() {
            crate::instrumentation::record_deterministic_work(1);
            let (key, result) = match task {
                Task::AfterLeft(key, right) => {
                    if let Some(left) = values.pop().expect("left tag bound") {
                        pending.push(Task::FinishOr(key, left));
                        pending.push(Task::Read(right));
                        continue;
                    }
                    (key, None)
                }
                Task::FinishOr(key, left) => {
                    let right = values.pop().expect("right tag bound");
                    let bound = right.and_then(|right| {
                        left.max(right)
                            .checked_add(1)?
                            .checked_next_power_of_two()
                            .map(|n| n - 1)
                    });
                    (key, bound)
                }
                Task::Read(term) => {
                    let key = match term {
                        MachineOperandView::Shared(term) => Some(term.id()),
                        MachineOperandView::Old(_) => None,
                    };
                    if let Some(key) = key
                        && let Some(bound) = cache.get(&key)
                    {
                        values.push(*bound);
                        continue;
                    }
                    let result = if let Some(value) = literal(term) {
                        Some(value)
                    } else {
                        match term.binary() {
                            Some((
                                MachineIntegerType::UInt64,
                                MachineBinaryOp::BitwiseAnd,
                                [left, right],
                            )) => literal(left).or_else(|| literal(right)),
                            Some((
                                MachineIntegerType::UInt64,
                                MachineBinaryOp::BitwiseOr,
                                [left, right],
                            )) => {
                                pending.push(Task::AfterLeft(key, right));
                                pending.push(Task::Read(left));
                                continue;
                            }
                            _ => None,
                        }
                    };
                    (key, result)
                }
            };
            if let Some(key) = key {
                cache.insert(key, result);
            }
            values.push(result);
        }
        values.pop().expect("root tag bound")
    })
}

/// `term & mask` with a tag-reading mask, as the masked tag alone, using
/// only decided conditions.
pub(in crate::kernel) fn masked_tag_value(
    term: MachineOperandView<'_>,
    assumptions: &PureFactContext,
    used: &mut UsedFacts,
) -> Option<crate::kernel::SharedMachineIntegerTerm> {
    let (MachineIntegerType::UInt64, MachineBinaryOp::BitwiseAnd, [left, right]) = term.binary()?
    else {
        return None;
    };
    let (inner, mask) = match (left.uint64_constant(), right.uint64_constant()) {
        (None, Some(mask)) => (left, mask),
        (Some(mask), None) => (right, mask),
        _ => return None,
    };
    let alignment = reading_mask_alignment(mask)?;
    let form = tagged_address_form_view(inner, assumptions, used)?;
    require(
        &form,
        alignment,
        "reading tag bits",
        assumptions,
        &mut Undecided::Reject,
        used,
    )
    .ok()
    .filter(|decided| *decided)?;
    let value = tag_binary(
        MachineBinaryOp::BitwiseAnd,
        form.tag.operand_view(),
        MachineOperandView::Old(&OldMachineTerm::uint64_constant(mask)),
    );
    // A tag read that rewrites to itself makes no progress; deciding it
    // again would only recurse.
    (value != term.retain(MachineIntegerType::UInt64)).then_some(value)
}

/// The pointer a 64-bit word converts back to: its recorded address with the
/// tag proven zero. Undecided alignment, tag-bound, and zero-tag conditions
/// become obligations; a refuted one is an error. `Ok(None)` means the word
/// has no recorded pointer origin.
/// Discharge one tag check a word carrier recorded: `(term & mask) == 0`.
/// A cited tag bound or the fact index proves it; otherwise it becomes an
/// obligation. A refuted check refuses the cast.
pub(in crate::kernel) fn discharge_word_tag_check(
    check: &WordTagCheck,
    assumptions: &PureFactContext,
    obligations: &mut Vec<ProofObligation>,
) -> Result<(), String> {
    let operand = MachineOperandView::Shared(&check.operand);
    let mask = OldMachineTerm::uint64_constant(check.mask);
    let masked = tag_binary(
        MachineBinaryOp::BitwiseAnd,
        operand,
        MachineOperandView::Old(&mask),
    );
    let condition = StoredConditionTerm::pointer_word_is_zero(masked.operand_view());
    if condition.producer_view().constant() == Some(true) {
        return Ok(());
    }
    if check.kind == WordTagCheckKind::VariableTag
        && tag_bound_citing(operand, assumptions, &mut UsedFacts::new())
            .is_some_and(|bound| bound & check.mask == 0)
    {
        return Ok(());
    }
    let context = match check.kind {
        WordTagCheckKind::VariableTag => {
            "integer-to-pointer cast of a tagged word requires the tag bits proven cleared"
        }
        WordTagCheckKind::CarryFree => {
            "integer-to-pointer cast of a tagged word requires the tag addition proven carry-free"
        }
    };
    add_proof_obligation_with_context(
        obligations,
        assumptions,
        Proposition::condition_is(condition, true),
        Some(context),
    )
    .ok_or_else(|| format!("{context}; it is refuted"))
}

#[cfg(test)]
pub(in crate::kernel) fn cast_tagged_address_to_pointer(
    term: &OldMachineTerm,
    assumptions: &PureFactContext,
    obligations: &mut Vec<ProofObligation>,
    target_type: ProgramType,
) -> Result<Option<Pointer>, String> {
    cast_tagged_address_to_pointer_view(
        MachineOperandView::Old(term),
        assumptions,
        obligations,
        target_type,
    )
}

pub(in crate::kernel) fn cast_tagged_address_to_pointer_view(
    term: MachineOperandView<'_>,
    assumptions: &PureFactContext,
    obligations: &mut Vec<ProofObligation>,
    target_type: ProgramType,
) -> Result<Option<Pointer>, String> {
    let mut used = UsedFacts::new();
    let form = match form_of(
        term,
        assumptions,
        &mut Undecided::Oblige(obligations),
        &mut used,
        true,
    ) {
        Ok(Some(form)) => form,
        Ok(None) => return Ok(None),
        Err(Refuted(message)) => return Err(message),
    };
    let tag_is_zero = tag_condition(
        CompareRelation::Equal,
        form.tag.operand_view(),
        MachineOperandView::Old(&OldMachineTerm::uint64_constant(0)),
    );
    match assumptions.decide_boolean_operand(tag_is_zero.producer_view()) {
        Some(true) => Ok(Some(
            Pointer::new(form.pointer, target_type).with_declared_object_class(form.object_class),
        )),
        Some(false) => Err(
            "integer-to-pointer cast of a tagged address requires the tag bits proven zero; \
             they are refuted"
                .to_string(),
        ),
        None => {
            let context = "integer-to-pointer cast of a tagged address requires the tag bits \
                           proven zero";
            if add_proof_obligation_with_context(
                obligations,
                assumptions,
                Proposition::condition_is(tag_is_zero, true),
                Some(context),
            )
            .is_none()
            {
                return Err(format!("{context}; they are refuted"));
            }
            Ok(Some(
                Pointer::new(form.pointer, target_type)
                    .with_declared_object_class(form.object_class),
            ))
        }
    }
}

#[cfg(test)]
mod exact_word_address_tests {
    use super::*;

    #[test]
    fn direct_shared_read_tag_bound_cites_only_its_exact_state() {
        use crate::kernel::{KernelTermExport, KernelTermImport};
        let _session = crate::kernel::VerificationSession::enter();
        let pointer = Address::symbolic(Variable(985_331));
        let memory = SymbolicMemory::new();
        let read = |memory| {
            OldMachineTerm::read_named(
                ProgramPoint::at(&(crate::kernel::intern_memory(memory))),
                Box::new(pointer.clone()),
                LoadKind::Bits64,
            )
        };
        let raw = read(memory.clone());
        let other = read(memory.with_block("other-tag-retained_state", 0));
        let import = |term: &OldMachineTerm| {
            KernelTermImport::default()
                .machine_arithmetic(MachineIntegerType::UInt64, term)
                .unwrap()
        };
        let shared = import(&raw);
        let other = import(&other);
        let bound =
            StoredConditionTerm::uint64_less_equal(raw.clone(), OldMachineTerm::uint64_constant(3));
        let context = PureFactContext::new().assume_condition_field(bound.clone(), true);
        let exports = KernelTermExport::machine_export_count();
        for value in [
            MachineOperandView::Old(&raw),
            MachineOperandView::Shared(&shared),
        ] {
            let mut used = UsedFacts::new();
            assert_eq!(tag_bound_citing(value, &context, &mut used), Some(3));
            assert!(
                used.premises
                    .contains(&Proposition::condition_is(bound.clone(), true))
            );
            assert_eq!(
                tag_bound_citing(value, &PureFactContext::new(), &mut UsedFacts::new()),
                None
            );
        }
        assert_eq!(
            tag_bound_citing(
                MachineOperandView::Shared(&other),
                &context,
                &mut UsedFacts::new()
            ),
            None
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn tag_bound_views_preserve_literal_masks_and_unknown_shapes() {
        use crate::kernel::{KernelTermExport, KernelTermImport};
        let _session = crate::kernel::VerificationSession::enter();
        let variable = || OldMachineTerm::var(Variable(985301));
        let constant = OldMachineTerm::uint64_constant;
        let binary = |format, op, left: OldMachineTerm, right: OldMachineTerm| {
            OldMachineTerm::written_binary(format, op, left, right)
        };
        let and = |left, right| {
            binary(
                MachineIntegerType::UInt64,
                MachineBinaryOp::BitwiseAnd,
                left,
                right,
            )
        };
        let or = |left, right| {
            binary(
                MachineIntegerType::UInt64,
                MachineBinaryOp::BitwiseOr,
                left,
                right,
            )
        };
        let cases = [
            (constant(0), Some(0)),
            (constant(u64::MAX), Some(u64::MAX)),
            (variable(), None),
            (and(variable(), constant(3)), Some(3)),
            (and(constant(3), variable()), Some(3)),
            (
                or(and(variable(), constant(1)), and(variable(), constant(3))),
                Some(3),
            ),
            (
                or(and(variable(), constant(0)), and(variable(), constant(0))),
                Some(0),
            ),
            (or(and(variable(), constant(1 << 63)), constant(1)), None),
            (or(variable(), and(variable(), constant(3))), None),
            (
                binary(
                    MachineIntegerType::UInt64,
                    MachineBinaryOp::Add,
                    constant(1),
                    constant(1),
                ),
                None,
            ),
            (
                and(
                    binary(
                        MachineIntegerType::UInt64,
                        MachineBinaryOp::Add,
                        constant(1),
                        constant(1),
                    ),
                    variable(),
                ),
                None,
            ),
            (
                binary(
                    MachineIntegerType::Int64,
                    MachineBinaryOp::BitwiseAnd,
                    variable(),
                    constant(3),
                ),
                None,
            ),
        ];
        for (native, expected) in cases {
            let root = KernelTermImport::default()
                .machine_arithmetic(MachineIntegerType::UInt64, &native)
                .unwrap();
            let exports = KernelTermExport::machine_export_count();
            assert_eq!(
                tag_bound(MachineOperandView::Shared(&root)),
                expected,
                "shared {native:?}"
            );
            assert_eq!(
                tag_bound(MachineOperandView::Old(&native)),
                expected,
                "native {native:?}"
            );
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }

    #[test]
    fn different_tags_on_aligned_addresses_need_no_pointer_inequality() {
        let _session = crate::kernel::VerificationSession::enter();
        let p = Address::symbolic(Variable(980030));
        let q = Address::symbolic(Variable(980031));
        let bare = PureFactContext::new();
        let aligned = bare
            .clone()
            .assume_condition_field(StoredConditionTerm::pointer_aligned(p.clone(), 8), true)
            .assume_condition_field(StoredConditionTerm::pointer_aligned(q.clone(), 8), true);
        let word = |pointer: Address, tag| {
            OldMachineTerm::uint64_add(
                OldMachineTerm::integer_address(pointer),
                OldMachineTerm::uint64_constant(tag),
            )
        };
        let mut used = UsedFacts::new();
        assert_eq!(
            aligned.decide_pointer_word_equality_citing(
                &word(p.clone(), 1),
                &word(q.clone(), 0),
                &mut used,
            ),
            Some(false)
        );
        assert!(used.complete);
        assert_eq!(used.premises.len(), 2);
        // Neither missing alignment nor equal tags establish inequality.
        assert_eq!(
            bare.decide_pointer_word_equality_citing(
                &word(p.clone(), 1),
                &word(q.clone(), 0),
                &mut UsedFacts::new(),
            ),
            None
        );
        assert_eq!(
            aligned.decide_pointer_word_equality_citing(
                &word(p, 1),
                &word(q, 1),
                &mut UsedFacts::new(),
            ),
            None
        );
    }

    #[test]
    fn classed_and_bare_spellings_of_one_address_are_one_term() {
        use crate::kernel::effective_type::{CAccessClass, CStructClass};
        use std::hash::{Hash, Hasher};
        let _session = crate::kernel::VerificationSession::enter();
        let pointer = Address::symbolic(Variable(980120));
        let other = Address::symbolic(Variable(980121));
        let class = CAccessClass::Struct(CStructClass::opaque("node"));
        let classed = OldMachineTerm::object_pointer_address(pointer.clone(), Some(class.clone()));
        let bare = OldMachineTerm::integer_address(pointer.clone());
        assert_eq!(classed, bare);
        assert_eq!(classed.cmp(&bare), std::cmp::Ordering::Equal);
        let hash = |term: &OldMachineTerm| {
            let mut hasher = std::collections::hash_map::DefaultHasher::new();
            term.hash(&mut hasher);
            hasher.finish()
        };
        assert_eq!(hash(&classed), hash(&bare));
        // A premise stated over the classed spelling is the exact fact a
        // query over the bare spelling asks for, in either polarity.
        let stated = StoredConditionTerm::uint64_equal(
            classed.clone(),
            OldMachineTerm::integer_address(other.clone()),
        );
        let asked =
            StoredConditionTerm::uint64_equal(bare.clone(), OldMachineTerm::integer_address(other));
        let assumptions = PureFactContext::new().assume_condition_field(stated, false);
        assert!(
            crate::kernel::reasoning::path_facts::required_obligation_is_exactly_discharged(
                &assumptions,
                &Proposition::condition_is(asked, false),
            )
        );
        // The class is evidence for decoding, and identity never erases it.
        let OldMachineTerm::IntegerAddress(_, retained) = &classed else {
            panic!("an address term");
        };
        assert_eq!(retained.class(), Some(class));
    }

    #[test]
    fn an_alignment_premise_over_a_classed_address_is_cited_as_admitted() {
        use crate::kernel::effective_type::{CAccessClass, CStructClass};
        let _session = crate::kernel::VerificationSession::enter();
        let pointer = Address::symbolic(Variable(980110));
        let class = CAccessClass::Struct(CStructClass::opaque("node"));
        let premise = StoredConditionTerm::uint64_equal(
            OldMachineTerm::uint64_bitwise_and(
                OldMachineTerm::object_pointer_address(pointer.clone(), Some(class.clone())),
                OldMachineTerm::uint64_constant(7),
            ),
            OldMachineTerm::uint64_constant(0),
        );
        let assumptions = PureFactContext::new().assume_condition_field(premise.clone(), true);
        let (aligned, cited) = assumptions
            .pointer_alignment_certificate_decision(&pointer, 8)
            .unwrap();
        assert!(aligned);
        assert_eq!(cited, Some(Proposition::condition_is(premise, true)));
        for address in [
            OldMachineTerm::integer_address(pointer.clone()),
            OldMachineTerm::object_pointer_address(pointer.clone(), Some(class.clone())),
        ] {
            let tagged = StoredConditionTerm::uint64_equal(
                OldMachineTerm::uint64_bitwise_or(
                    address.clone(),
                    OldMachineTerm::uint64_constant(1),
                ),
                OldMachineTerm::uint64_add(address, OldMachineTerm::uint64_constant(1)),
            );
            assert_eq!(
                assumptions.decide_boolean_operand(tagged.producer_view()),
                Some(true)
            );
        }
    }

    #[test]
    fn encoded_object_class_survives_tags_and_a_different_cast_type() {
        use crate::kernel::effective_type::{CAccessClass, CScalarClass};
        let _session = crate::kernel::VerificationSession::enter();
        let pointer = Address::symbolic(Variable(980010));
        let class = CAccessClass::Scalar(CScalarClass::Int);
        let assumptions = PureFactContext::new().assume_condition_field(
            StoredConditionTerm::pointer_aligned(pointer.clone(), 4),
            true,
        );
        let mut obligations = Vec::new();
        let encoded = cast_program_value_to_type(
            ProgramValue::Pointer(
                Pointer::new(pointer.clone(), ProgramType::Int32Pointer)
                    .with_object_class(Some(class.clone())),
            ),
            ProgramType::UInt64,
            IntegerConversion::Modular,
            &mut obligations,
            &assumptions,
        )
        .unwrap();
        let decoded = cast_program_value_to_type(
            encoded.clone(),
            ProgramType::Float64Pointer,
            IntegerConversion::Modular,
            &mut obligations,
            &assumptions,
        )
        .unwrap();
        assert!(
            matches!(decoded, ProgramValue::Pointer(ref value) if value.object_class() == Some(class.clone()))
        );
        let ProgramValue::UInt64(address) = encoded.numeric_value() else {
            panic!("encoded address")
        };
        let address = address
            .export_written_word()
            .expect("written pointer projection");
        let tagged =
            OldMachineTerm::uint64_bitwise_or(address.clone(), OldMachineTerm::uint64_constant(1));
        let cleared =
            OldMachineTerm::uint64_bitwise_and(tagged.clone(), OldMachineTerm::uint64_constant(!3));
        let subtracted = OldMachineTerm::uint64_subtract(
            OldMachineTerm::uint64_add(address.clone(), OldMachineTerm::uint64_constant(1)),
            OldMachineTerm::uint64_constant(1),
        );
        for word in [address.clone(), cleared, subtracted] {
            // The numeric decoder recovers only coordinates and object class.
            // A cast producer separately supplies the complete value identity.
            let decoded = cast_tagged_address_to_pointer(
                &word,
                &assumptions,
                &mut obligations,
                ProgramType::Float64Pointer,
            )
            .unwrap()
            .unwrap();
            assert_eq!(decoded.address(), &pointer);
            assert_eq!(decoded.object_class(), Some(class.clone()));
            assert_eq!(decoded.program_type(), ProgramType::Float64Pointer);
        }
        assert!(
            cast_tagged_address_to_pointer(
                &tagged,
                &assumptions,
                &mut obligations,
                ProgramType::Int32Pointer
            )
            .is_err()
        );
        assert!(obligations.is_empty());
        assert_eq!(
            assumptions.decide_boolean_operand(
                StoredConditionTerm::uint64_equal(
                    address,
                    OldMachineTerm::integer_address(pointer)
                )
                .producer_view()
            ),
            Some(true)
        );
    }

    #[test]
    fn object_class_recovery_uses_only_available_origin_evidence() {
        use crate::kernel::effective_type::{CAccessClass, CScalarClass};
        let _session = crate::kernel::VerificationSession::enter();
        let pointer = Address::symbolic(Variable(980020));
        let class = CAccessClass::Scalar(CScalarClass::Int);
        let word = OldMachineTerm::var(Variable(980021));
        let premise = Proposition::condition_is(
            StoredConditionTerm::uint64_equal(
                word.clone(),
                OldMachineTerm::object_pointer_address(pointer.clone(), Some(class.clone())),
            ),
            true,
        );
        let parent = PureFactContext::new();
        let branch = parent.clone().assume_proposition(premise.clone());
        let mut obligations = Vec::new();
        let decoded = cast_tagged_address_to_pointer(
            &word,
            &branch,
            &mut obligations,
            ProgramType::Float64Pointer,
        )
        .unwrap()
        .unwrap();
        assert_eq!(decoded.address(), &pointer);
        assert_eq!(decoded.object_class(), Some(class));
        for context in [parent, branch.restricted_to_facts(&[], &[])] {
            assert!(
                cast_tagged_address_to_pointer(
                    &word,
                    &context,
                    &mut obligations,
                    ProgramType::Float64Pointer
                )
                .unwrap()
                .is_none()
            );
        }
        let bare = cast_tagged_address_to_pointer(
            &OldMachineTerm::integer_address(pointer),
            &PureFactContext::new(),
            &mut obligations,
            ProgramType::Float64Pointer,
        )
        .unwrap()
        .unwrap();
        assert_eq!(
            bare.object_class(),
            None,
            "the target cast must not invent a class"
        );
        assert!(obligations.is_empty());
    }

    #[test]
    fn compound_word_address_requires_origin_and_stops_at_cyclic_equations() {
        let _session = crate::kernel::VerificationSession::enter();
        let expression = OldMachineTerm::uint64_bitwise_and(
            OldMachineTerm::var(Variable(980001)),
            OldMachineTerm::uint64_constant(!3),
        );
        let alias = OldMachineTerm::var(Variable(980002));
        for assumptions in [
            PureFactContext::new(),
            PureFactContext::new().assume_condition_field(
                StoredConditionTerm::uint64_equal(expression.clone(), alias),
                true,
            ),
        ] {
            let mut obligations = Vec::new();
            assert_eq!(
                cast_tagged_address_to_pointer(
                    &expression,
                    &assumptions,
                    &mut obligations,
                    ProgramType::Int32Pointer
                )
                .unwrap(),
                None
            );
            assert!(obligations.is_empty());
        }
    }

    #[test]
    fn shared_tag_bound_guards_preserve_sources_width_and_scope() {
        use crate::kernel::{KernelTermExport, KernelTermImport};
        use MachineCastSpelling as E;
        use MachineIntegerType as T;
        for (format, encoding, signed) in [
            (T::Int32, E::UInt64FromInt32, true),
            (T::Int64, E::UInt64FromInt64, true),
            (T::UInt32, E::UInt64From32, false),
        ] {
            for mirrored in [false, true] {
                let _session = crate::kernel::VerificationSession::enter();
                let value = OldMachineTerm::written_binary(
                    format,
                    MachineBinaryOp::Add,
                    OldMachineTerm::var(Variable(985321)),
                    OldMachineTerm::var(Variable(985322)),
                );
                let constant = |n| {
                    crate::kernel::machine_integer::range::constant_word(
                        format,
                        &num_bigint::BigInt::from(n),
                    )
                    .unwrap()
                };
                let bound = |left, right| {
                    let (relation, operands) = if mirrored {
                        (CompareRelation::GreaterEqual, [right, left])
                    } else {
                        (CompareRelation::LessEqual, [left, right])
                    };
                    StoredConditionTerm::from_written_machine_comparison(
                        format,
                        relation,
                        operands.each_ref(),
                    )
                };
                let lower = bound(constant(0), value.clone());
                let upper = bound(value.clone(), constant(3));
                let converted = OldMachineTerm::legacy_cast(encoding, value.into());
                let shared = KernelTermImport::default()
                    .machine_arithmetic(T::UInt64, &converted)
                    .unwrap();
                for lower_truth in [None, Some(false), Some(true)] {
                    if !signed && lower_truth.is_some() {
                        continue;
                    }
                    for upper_truth in [None, Some(false), Some(true)] {
                        let parent = PureFactContext::new();
                        let mut context = parent.clone();
                        if let Some(truth) = lower_truth {
                            context = context.assume_condition_field(lower.clone(), truth);
                        }
                        if let Some(truth) = upper_truth {
                            context = context.assume_condition_field(upper.clone(), truth);
                        }
                        let expected = (upper_truth == Some(true)
                            && (!signed || lower_truth == Some(true)))
                        .then_some(3);
                        let exports = KernelTermExport::machine_export_count();
                        for view in [
                            MachineOperandView::Shared(&shared),
                            MachineOperandView::Old(&converted),
                        ] {
                            let mut used = UsedFacts::new();
                            assert_eq!(
                                tag_bound_citing(view, &context, &mut used),
                                expected,
                                "{format:?}, {lower_truth:?}, {upper_truth:?}, mirrored={mirrored}"
                            );
                            if expected.is_some() {
                                assert!(
                                    used.premises
                                        .contains(&Proposition::condition_is(upper.clone(), true))
                                );
                                if signed {
                                    assert!(
                                        used.premises.contains(&Proposition::condition_is(
                                            lower.clone(),
                                            true
                                        ))
                                    );
                                }
                                assert!(
                                    used.complete
                                        && used
                                            .premises
                                            .iter()
                                            .all(|p| context.contains_assumed_exact(p))
                                );
                            }
                            assert_eq!(
                                tag_bound_citing(view, &parent, &mut UsedFacts::new()),
                                None
                            );
                        }
                        assert_eq!(KernelTermExport::machine_export_count(), exports);
                    }
                }
            }
        }
    }

    #[test]
    fn symbolic_tag_bounds_require_nonnegative_and_upper_premises() {
        let _session = crate::kernel::VerificationSession::enter();
        let tag = OldMachineTerm::var(Variable(980_011));
        let converted = OldMachineTerm::legacy_cast(
            MachineCastSpelling::UInt64FromInt32,
            Box::new(tag.clone()),
        );
        let lower = StoredConditionTerm::signed_less_equal(0u32.into(), tag.clone());
        let upper = StoredConditionTerm::signed_less_equal(tag, 1u32.into());
        for context in [
            PureFactContext::new(),
            PureFactContext::new().assume_condition_field(lower.clone(), true),
            PureFactContext::new().assume_condition_field(upper.clone(), true),
        ] {
            assert_eq!(
                tag_bound_citing(
                    MachineOperandView::Old(&converted),
                    &context,
                    &mut UsedFacts::new()
                ),
                None
            );
        }
        let pointer = Address::symbolic(Variable(980_012));
        let context = PureFactContext::new()
            .assume_condition_field(lower.clone(), true)
            .assume_condition_field(upper.clone(), true)
            .assume_condition_field(
                StoredConditionTerm::pointer_aligned(pointer.clone(), 8),
                true,
            );
        let tagged = OldMachineTerm::uint64_bitwise_or(
            OldMachineTerm::integer_address(pointer.clone()),
            converted,
        );
        let cleared =
            OldMachineTerm::uint64_bitwise_and(tagged, OldMachineTerm::uint64_constant(!3));
        let mut used = UsedFacts::new();
        let form = tagged_address_form(&cleared, &context, &mut used).unwrap();
        assert_eq!(form.pointer, pointer);
        assert_eq!(form.tag.operand_view().uint64_constant(), Some(0));
        assert!(used.complete);
        for condition in [lower, upper] {
            assert!(
                used.premises
                    .contains(&Proposition::condition_is(condition, true))
            );
        }
    }

    #[cfg(test)]
    mod scaling_tests {
        include!("../../scaling_tests/kernel/eval/pointer_tags/exact_word_address_tests.rs");
    }
}

#[cfg(test)]
mod retained_tag_tests {
    use super::*;
    use crate::kernel::{KernelTerm, KernelTermExport, KernelTermImport};

    #[test]
    fn word_tag_check_retains_the_selected_read_until_discharge() {
        use crate::kernel::{RetainedUInt64, WrittenMachineRead};

        let _session = crate::kernel::VerificationSession::enter();
        let memory = SymbolicMemory::new();
        let point = ProgramPoint::starting_at(&memory).for_exact_read();
        let address = Address::symbolic(Variable(986_010));
        let kind = LoadKind::of_type(ProgramType::UInt64).unwrap();
        let read = WrittenMachineRead::named(point, Box::new(address.clone()), kind);
        let tag = ProgramValue::UInt64(RetainedUInt64::from_read(read.clone()).unwrap());
        let exports = KernelTermExport::machine_export_count();
        let operand = tag_word(&tag).unwrap();
        let held = operand.held_written_machine_read().unwrap();
        assert_eq!(operand.ty(), &KernelType::Program(ProgramType::UInt64));
        assert_eq!(held.borrowed_identity(), read.borrowed_identity());
        assert_eq!(held.written_read_parts(), read.written_read_parts());
        assert_eq!(KernelTermExport::machine_export_count(), exports);

        let receiver = ProgramValue::uint64_literal(32).complete_word(address);
        let paths = crate::kernel::eval::operators::apply_program_bitwise_binary(
            receiver,
            tag,
            ExecutionFacts::new(),
            Vec::new(),
            &PureFactContext::new(),
            BitwiseOperation::Or,
        );
        let [path] = paths.as_slice() else {
            panic!("expected one tag operation");
        };
        let ExpressionOutcome::Value(ProgramValue::PointerInteger(pointer)) = &path.outcome else {
            panic!("expected a retained pointer word");
        };
        let PointerIntegerKind::Word { unchecked, .. } = &pointer.kind else {
            panic!("expected an opaque pointer word");
        };
        let [check] = unchecked.as_slice() else {
            panic!("expected one tag check");
        };
        assert_eq!(check.operand, operand);
        assert_eq!(check.kind, WordTagCheckKind::VariableTag);
        assert_eq!(check.mask, !0);
        let mut obligations = Vec::new();
        discharge_word_tag_check(check, &PureFactContext::new(), &mut obligations).unwrap();
        assert_eq!(obligations.len(), 1);
    }

    #[test]
    fn mixed_tag_retains_native_payload_shared_suffix_and_exact_evidence() {
        let _session = crate::kernel::VerificationSession::enter();
        let ty = MachineIntegerType::UInt64;
        let p = Address::symbolic(Variable(986001));
        let q = Address::symbolic(Variable(986002));
        let x = OldMachineTerm::var(Variable(986003));
        let y = OldMachineTerm::var(Variable(986004));
        let opaque = OldMachineTerm::integer_address(q);
        let source = Proposition::condition_is(
            StoredConditionTerm::uint64_equal(
                x.clone(),
                OldMachineTerm::uint64_add(
                    OldMachineTerm::integer_address(p.clone()),
                    opaque.clone(),
                ),
            ),
            true,
        );
        let parent = PureFactContext::new().assume_condition_field(
            StoredConditionTerm::uint64_equal(
                OldMachineTerm::var(Variable(986005)),
                OldMachineTerm::integer_address(Address::symbolic(Variable(986006))),
            ),
            true,
        );
        let branch = parent.clone().assume_proposition(source.clone());
        let shared = KernelTerm::machine_binary_shared(
            ty,
            MachineBinaryOp::Add,
            [
                KernelTermImport::default()
                    .machine_arithmetic(ty, &x)
                    .unwrap(),
                KernelTermImport::default()
                    .machine_arithmetic(ty, &y)
                    .unwrap(),
            ],
        );
        let exports = KernelTermExport::machine_export_count();
        let mut tags = Vec::new();
        for _ in 0..2 {
            let mut used = UsedFacts::new();
            let form =
                tagged_address_form_view(MachineOperandView::Shared(&shared), &branch, &mut used)
                    .unwrap();
            assert_eq!(form.pointer, p);
            assert!(used.complete);
            assert_eq!(used.premises, vec![source.clone()]);
            tags.push(form.tag);
        }
        assert!(
            tagged_address_form_view(
                MachineOperandView::Shared(&shared),
                &parent,
                &mut UsedFacts::new()
            )
            .is_none()
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert_eq!(tags[0], tags[1]);
        assert_eq!(tags[0].value(), &OldMachineTerm::uint64_add(opaque, y));
    }

    #[test]
    fn equal_mixed_tags_preserve_pointer_equality_evidence() {
        let _session = crate::kernel::VerificationSession::enter();
        let ty = MachineIntegerType::UInt64;
        let p = Address::symbolic(Variable(986040));
        let q = Address::symbolic(Variable(986041));
        let opaque = OldMachineTerm::integer_address(Address::symbolic(Variable(986042)));
        let x = OldMachineTerm::var(Variable(986043));
        let y = OldMachineTerm::var(Variable(986044));
        let suffix = OldMachineTerm::var(Variable(986045));
        let source = |word, pointer| {
            StoredConditionTerm::uint64_equal(
                word,
                OldMachineTerm::uint64_add(
                    OldMachineTerm::integer_address(pointer),
                    opaque.clone(),
                ),
            )
        };
        let equality = StoredConditionTerm::address_equal(&p.clone(), &q.clone());
        let context = PureFactContext::new()
            .assume_condition_field(source(x.clone(), p), true)
            .assume_condition_field(source(y.clone(), q), true)
            .assume_condition_field(equality.clone(), true);
        let word = |value: OldMachineTerm| OldMachineTerm::uint64_add(value, suffix.clone());
        let native = [word(x), word(y)];
        let shared = native.each_ref().map(|value| {
            KernelTermImport::default()
                .machine_arithmetic(ty, value)
                .unwrap()
        });
        for mixed in [false, true] {
            let exports = KernelTermExport::machine_export_count();
            let mut used = UsedFacts::new();
            assert_eq!(
                context.decide_uint64_equality_extras_views(
                    MachineOperandView::Shared(&shared[0]),
                    if mixed {
                        MachineOperandView::Old(&native[1])
                    } else {
                        MachineOperandView::Shared(&shared[1])
                    },
                    &mut used
                ),
                Some(true)
            );
            assert!(used.complete);
            assert!(
                used.premises
                    .contains(&Proposition::condition_is(equality.clone(), true))
            );
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }

    /// A cast of a word whose address only a fact names: without facts the
    /// cast is refused, so the audit's refusal alone would hide that the
    /// facts chose the pointer. The route is noted, and the audit reports it.
    #[test]
    fn a_cast_whose_address_a_fact_names_is_reported_as_fact_chosen() {
        let _session = crate::kernel::VerificationSession::enter();
        let word = OldMachineTerm::var(Variable(992590));
        let pointer = Address::symbolic(Variable(992591));
        let facts = PureFactContext::new().assume_condition_field(
            StoredConditionTerm::uint64_equal(
                word.clone(),
                OldMachineTerm::integer_address(pointer.clone()),
            ),
            true,
        );
        let cast = |assumptions: &PureFactContext| {
            cast_tagged_address_to_pointer(
                &word,
                assumptions,
                &mut Vec::new(),
                ProgramType::Int32Pointer,
            )
        };
        let mut routes = Vec::new();
        let lines = crate::kernel::fact_stability::capture(|| {
            let scope = crate::kernel::fact_stability::ChoiceScope::enter();
            let cast_pointer = cast(&facts).unwrap().expect("the fact names the address");
            assert_eq!(cast_pointer.address(), &pointer);
            routes = scope.routes();
            let fact_free = crate::kernel::fact_stability::shadow(|| {
                cast(&PureFactContext::new()).ok().flatten()
            });
            assert!(
                fact_free.is_none(),
                "without the fact the cast has no address"
            );
            crate::kernel::fact_stability::compare_with_choices(
                "cast",
                &Proposition::condition_is(StoredConditionTerm::constant(true), true),
                &crate::kernel::fact_stability::FactFree::Refused,
                &routes,
            );
        });
        assert_eq!(routes, ["tagged address from a recorded word equality"]);
        assert_eq!(lines.len(), 1, "{lines:?}");
        assert!(
            lines[0].starts_with(
                "differs\tfact-chosen (tagged address from a recorded word equality): cast\t"
            ),
            "{lines:?}"
        );
        // A shared word's form is memoized; a later lookup that reuses it
        // still notes the route the facts chose.
        let root = KernelTermImport::default()
            .machine_arithmetic(MachineIntegerType::UInt64, &word)
            .unwrap();
        let mut reused = Vec::new();
        crate::kernel::fact_stability::capture(|| {
            for _ in 0..2 {
                let scope = crate::kernel::fact_stability::ChoiceScope::enter();
                let form = tagged_address_form_view(
                    MachineOperandView::Shared(&root),
                    &facts,
                    &mut UsedFacts::new(),
                )
                .expect("the fact names the address");
                assert_eq!(form.pointer, pointer);
                reused.push(scope.routes());
            }
        });
        assert_eq!(
            reused,
            [
                ["tagged address from a recorded word equality"],
                ["tagged address from a recorded word equality"]
            ]
        );
        // Outside a scope, or with the audit off, nothing is kept.
        assert!(
            crate::kernel::fact_stability::ChoiceScope::enter()
                .routes()
                .is_empty()
        );
    }

    #[test]
    fn native_word_reads_a_retained_address_equation() {
        let _session = crate::kernel::VerificationSession::enter();
        let ty = MachineIntegerType::UInt64;
        let word = OldMachineTerm::var(Variable(992580));
        let pointer = Address::symbolic(Variable(992581));
        let tagged = OldMachineTerm::uint64_add(
            OldMachineTerm::integer_address(pointer.clone()),
            OldMachineTerm::uint64_constant(1),
        );
        let roots = [&word, &tagged]
            .map(|value| KernelTerm::retained_machine_operand(ty, MachineOperandView::Old(value)));
        let source = Proposition::condition_is(
            crate::kernel::machine_integer::comparison::condition_for_operand_views(
                ty,
                CompareRelation::Equal,
                roots.each_ref().map(MachineOperandView::Shared),
            ),
            true,
        );
        let context = PureFactContext::new().assume_proposition(source.clone());
        let exports = KernelTermExport::machine_export_count();
        let mut used = UsedFacts::new();
        let form = tagged_address_form(&word, &context, &mut used).unwrap();
        assert_eq!(form.pointer, pointer);
        assert_eq!(form.tag.operand_view().uint64_constant(), Some(1));
        assert_eq!(used.premises, vec![source]);
        assert!(used.complete);
        assert!(
            tagged_address_form(
                &OldMachineTerm::var(Variable(992582)),
                &context,
                &mut UsedFacts::new()
            )
            .is_none()
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn shared_read_form_keeps_existing_state_transport() {
        let _session = crate::kernel::VerificationSession::enter();
        let cell = Address::new("tag-cell".into(), AddressOffset::constant(0));
        let pointer = Address::symbolic(Variable(986030));
        let memory = SymbolicMemory::new().with_block("tag-cell", 8);
        let read = |memory| {
            OldMachineTerm::read_named(
                ProgramPoint::at(&(crate::kernel::intern_memory(memory))),
                Box::new(cell.clone()),
                LoadKind::Bits64,
            )
        };
        let raw = read(memory.clone());
        let other = read(memory.with_block("other-tag-cell", 8));
        let source = Proposition::condition_is(
            StoredConditionTerm::uint64_equal(
                raw,
                OldMachineTerm::uint64_add(
                    OldMachineTerm::integer_address(pointer.clone()),
                    OldMachineTerm::uint64_constant(1),
                ),
            ),
            true,
        );
        let context = PureFactContext::new().assume_proposition(source.clone());
        let root = KernelTermImport::default()
            .machine_arithmetic(MachineIntegerType::UInt64, &other)
            .unwrap();
        let exports = KernelTermExport::machine_export_count();
        for view in [
            MachineOperandView::Old(&other),
            MachineOperandView::Shared(&root),
        ] {
            let mut used = UsedFacts::new();
            let form = tagged_address_form_view(view, &context, &mut used).unwrap();
            assert_eq!(form.pointer, pointer);
            assert_eq!(form.tag.operand_view().uint64_constant(), Some(1));
            assert!(used.complete);
            assert_eq!(used.premises, vec![source.clone()]);
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn retained_address_leaf_keeps_class_and_tag_operations() {
        use crate::kernel::effective_type::{CAccessClass, CScalarClass};
        let _session = crate::kernel::VerificationSession::enter();
        let ty = MachineIntegerType::UInt64;
        let p = Address::symbolic(Variable(986010));
        let class = CAccessClass::Scalar(CScalarClass::Int);
        let address = OldMachineTerm::object_pointer_address(p.clone(), Some(class.clone()));
        let aligned = PureFactContext::new()
            .assume_condition_field(StoredConditionTerm::pointer_aligned(p.clone(), 8), true);
        let bare = KernelTerm::retained_machine_operand(
            ty,
            MachineOperandView::Old(&OldMachineTerm::integer_address(p.clone())),
        );
        let root = KernelTerm::retained_machine_operand(ty, MachineOperandView::Old(&address));
        assert_ne!(
            bare, root,
            "numerically equal addresses must retain their own evidence"
        );
        assert_eq!(
            tagged_address_form_view(
                MachineOperandView::Shared(&bare),
                &aligned,
                &mut UsedFacts::new()
            )
            .unwrap()
            .object_class,
            None
        );
        for op in [
            MachineBinaryOp::Add,
            MachineBinaryOp::Subtract,
            MachineBinaryOp::BitwiseOr,
            MachineBinaryOp::BitwiseAnd,
        ] {
            let constant = OldMachineTerm::uint64_constant(if op == MachineBinaryOp::BitwiseAnd {
                !7
            } else {
                1
            });
            let shared = KernelTerm::machine_binary_shared(
                ty,
                op,
                [
                    root.clone(),
                    KernelTerm::retained_machine_operand(ty, MachineOperandView::Old(&constant)),
                ],
            );
            let native = OldMachineTerm::machine_binary(ty, op, address.clone(), constant);
            let expected = tagged_address_form(&native, &aligned, &mut UsedFacts::new()).unwrap();
            let exports = KernelTermExport::machine_export_count();
            let form = tagged_address_form_view(
                MachineOperandView::Shared(&shared),
                &aligned,
                &mut UsedFacts::new(),
            )
            .unwrap();
            assert_eq!(form.pointer, p);
            assert_eq!(form.object_class, Some(class.clone()));
            assert_eq!(
                form.tag.operand_view().uint64_constant(),
                expected.tag.operand_view().uint64_constant()
            );
            // Checking the tag may materialize the fixed-size alignment mask twice.
            assert!(
                KernelTermExport::machine_export_count() - exports <= 6,
                "{op:?}"
            );
        }
    }
}
