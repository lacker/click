//! Expand signed interval plans into ordinary facts and Integer laws.
//! The plan supplies topology and endpoints, never semantic authority.
use super::super::wide_arithmetic::to_integer;
use super::*;
use crate::kernel::IntegerComparisonOperator as Op;
use crate::kernel::{IntegerNode, KernelIntegerOperator as IntOp, SharedIntegerTerm};

/// Whether two terms read as the same value under their observations' value
/// relations (rule W), as native `value_read` equality compared them.
fn same_reading(left: &SharedIntegerTerm, right: &SharedIntegerTerm) -> bool {
    left.value_reading_or_self()
        .same_node(&right.value_reading_or_self())
}

#[derive(Clone)]
enum Value {
    Claim(SyntaxProposition),
    Interval {
        term: SyntaxTerm,
        lower: SyntaxProposition,
        upper: SyntaxProposition,
        lower_endpoint: i64,
    },
    Defined(SyntaxProposition),
    /// A sum used only to read one atom's bound: its consumer cites the
    /// sum's own inputs, so the sum itself is never stated.
    Inputs(Vec<SyntaxProposition>),
}
impl Value {
    fn facts(&self) -> Vec<SyntaxProposition> {
        match self {
            Self::Claim(p) | Self::Defined(p) => vec![p.clone()],
            Self::Inputs(facts) => facts.clone(),
            Self::Interval { lower, upper, .. } => vec![lower.clone(), upper.clone()],
        }
    }
    fn term(&self) -> Option<SyntaxTerm> {
        if let Self::Interval { term, .. } = self {
            Some(term.clone())
        } else {
            None
        }
    }
}
/// The earlier nodes a signed plan node reads.
fn node_refs(node: &SignedArithmeticStep) -> Vec<usize> {
    use SignedArithmeticStep::*;
    match node {
        Premise { .. }
        | DefinedPremise { .. }
        | Trivial { .. }
        | Int32Range { .. }
        | IntervalAtom { .. } => Vec::new(),
        Scale { source, .. }
        | EqualityToLessEqual { source, .. }
        | IntervalFromAffine { source, .. }
        | IntervalFromAffineDirect { source, .. } => vec![*source],
        Add { left, right, .. }
        | IntervalIntersect { left, right, .. }
        | IntervalAddBounded { left, right, .. }
        | IntervalCompare { left, right, .. } => vec![*left, *right],
        EqualityFromBounds { lower, upper, .. } => vec![*lower, *upper],
        StrictFromDisequal {
            bound, disequal, ..
        } => vec![*bound, *disequal],
        IntervalAdd {
            left,
            right,
            defined,
            ..
        }
        | IntervalSubtract {
            left,
            right,
            defined,
            ..
        }
        | IntervalMultiply {
            left,
            right,
            defined,
            ..
        } => vec![*left, *right, *defined],
        IntervalRemainderAdd {
            operand, remainder, ..
        } => vec![*operand, *remainder],
        IntervalRemainder {
            operand, defined, ..
        }
        | IntervalShiftLeft {
            operand, defined, ..
        } => vec![*operand, *defined],
        IntervalArithmeticShiftRight { operand, .. }
        | IntervalBitwiseAnd { operand, .. }
        | IntervalNarrowedCast { operand, .. } => vec![*operand],
        AffinePremise {
            source,
            left_evidence,
            right_evidence,
            ..
        }
        | AffineConclusionWithEvidence {
            source,
            left_evidence,
            right_evidence,
            ..
        } => vec![*source, *left_evidence, *right_evidence],
        AffineConclusion {
            source, evidence, ..
        } => vec![*source, *evidence],
    }
}

/// The `Add` nodes read only by interval extraction. Such a sum need not be
/// stated: the extraction proves its endpoint from the sum's inputs.
fn extraction_only_sums(certificate: &SignedIntervalPlan) -> Vec<bool> {
    let nodes = &certificate.nodes;
    let mut extracted = vec![false; nodes.len()];
    let mut other = vec![false; nodes.len()];
    other[certificate.conclusion] = true;
    for node in nodes {
        crate::instrumentation::record_deterministic_work(1);
        let extraction = matches!(
            node,
            SignedArithmeticStep::IntervalFromAffine { .. }
                | SignedArithmeticStep::IntervalFromAffineDirect { .. }
        );
        for index in node_refs(node) {
            if extraction {
                extracted[index] = true;
            } else {
                other[index] = true;
            }
        }
    }
    nodes
        .iter()
        .enumerate()
        .map(|(index, node)| {
            matches!(node, SignedArithmeticStep::Add { .. }) && extracted[index] && !other[index]
        })
        .collect()
}

fn number(n: i64) -> SyntaxTerm {
    surface_signed_integer_literal(&BigInt::from(n))
}
fn le(a: SyntaxTerm, b: SyntaxTerm) -> SyntaxProposition {
    SyntaxProposition::Comparison {
        left: a,
        operator: ComparisonOperator::LessEqual,
        right: b,
    }
}
fn eq(a: SyntaxTerm, b: SyntaxTerm) -> SyntaxProposition {
    SyntaxProposition::Comparison {
        left: a,
        operator: ComparisonOperator::Equal,
        right: b,
    }
}
fn observed(term: &SyntaxTerm) -> SyntaxTerm {
    to_integer(&native_int32_split_operand(term.clone()))
}

fn add(a: SyntaxTerm, b: SyntaxTerm) -> SyntaxTerm {
    SyntaxTerm::Add(Box::new(a), Box::new(b))
}
fn mul(a: SyntaxTerm, b: SyntaxTerm) -> SyntaxTerm {
    SyntaxTerm::Multiply(Box::new(a), Box::new(b))
}
fn truncating(name: &str, n: SyntaxTerm, d: SyntaxTerm) -> SyntaxTerm {
    SyntaxTerm::Call {
        name: name.into(),
        arguments: vec![n, d],
    }
}
fn apply(name: &str, arguments: Vec<SyntaxTerm>, premises: Vec<SyntaxProposition>) -> ProofStep {
    ProofStep::ApplyPlannedTheorem {
        application: TheoremApplication {
            name: format!("click::integer::{name}"),
            arguments,
        },
        premises,
    }
}

fn have_applied(
    proposition: SyntaxProposition,
    name: &str,
    arguments: Vec<SyntaxTerm>,
    premises: Vec<SyntaxProposition>,
) -> ProofStep {
    super::super::wide_arithmetic::have(
        proposition,
        vec![apply(name, arguments, premises), ProofStep::CloseByFact],
    )
}

/// History and memory reads keep the selected compatibility adapter while
/// scalar arithmetic is migrated independently of read/state transport.
pub(super) fn has_retained_read_source(proposition: &SyntaxProposition) -> bool {
    let expressions = match proposition {
        SyntaxProposition::Comparison { left, right, .. } => vec![left, right],
        SyntaxProposition::Defined { expression } => vec![expression],
        SyntaxProposition::And(a, b) | SyntaxProposition::Or(a, b) => {
            return has_retained_read_source(a) || has_retained_read_source(b);
        }
        SyntaxProposition::Not(p) => return has_retained_read_source(p),
        SyntaxProposition::At { .. } => return true,
        _ => return false,
    };
    let mut found = false;
    for expression in expressions {
        super::super::fixed_state_proofs::conversion_conditions::walk_written_expressions(
            expression,
            &mut |part| {
                found |= matches!(
                    part,
                    SyntaxTerm::At { .. }
                        | SyntaxTerm::Old(_)
                        | SyntaxTerm::Field { .. }
                        | SyntaxTerm::Index(..)
                        | SyntaxTerm::ArrayIndex { .. }
                        | SyntaxTerm::ProgramExpression(
                            ProgramExpression::Load(_) | ProgramExpression::TypedLoad { .. }
                        )
                );
            },
        );
    }
    found
}

/// Result range and native observation bridge for signed int32 addition or subtraction.
pub(super) fn is_int32_add_sub_obligation(goal: &Proposition) -> bool {
    let operation = |term: &SharedIntegerTerm| {
        let (op, a, b) = match term.node() {
            IntegerNode::Binary(IntOp::Add, a, b) => (MachineBinaryOp::Add, a, b),
            IntegerNode::Binary(IntOp::Subtract, a, b) => (MachineBinaryOp::Subtract, a, b),
            _ => return None,
        };
        [a, b]
            .iter()
            .all(|operand| match operand.node() {
                IntegerNode::Machine(value) => value.ty() == MachineIntegerType::Int32,
                IntegerNode::Constant(_) => true,
                _ => false,
            })
            .then_some(op)
    };
    let observation = |native: &SharedIntegerTerm, exact: &SharedIntegerTerm| {
        native.machine().is_some_and(|value| {
            value.ty() == MachineIntegerType::Int32
                && matches!(value.operand_view().binary(),
                    Some((MachineIntegerType::Int32, op, _)) if operation(exact) == Some(op))
        })
    };
    let Some((operator, [left, right], true)) = &goal.written_integer_comparison() else {
        return false;
    };
    let at_limit = |endpoint: &SharedIntegerTerm, limit: i32| {
        endpoint
            .as_constant()
            .is_some_and(|n| n == &BigInt::from(limit))
    };
    let (left, right) = match operator {
        Op::LessEqual => (left, right),
        Op::GreaterEqual => (right, left),
        Op::Equal => {
            return observation(left, right) || observation(right, left);
        }
        _ => return false,
    };
    (at_limit(left, i32::MIN) && operation(right).is_some())
        || (operation(left).is_some() && at_limit(right, i32::MAX))
}

/// The observation format and the side naming its exact Integer value.
fn bounded_observation_shape(
    goal: &Proposition,
) -> Option<(
    crate::kernel::MachineIntegerFormat,
    bool,
    crate::kernel::SharedIntegerTerm,
)> {
    use crate::kernel::IntegerTerm;
    use crate::kernel::machine_integer::{conversion, identity};
    let Some((crate::kernel::IntegerComparisonOperator::Equal, [a, b], true)) =
        goal.written_integer_comparison()
    else {
        return None;
    };
    // The machine helpers act only on observations, so each side enters
    // them as its observation; a side that is not one gives no format.
    let observation = |term: &SharedIntegerTerm| term.machine().map(IntegerTerm::Machine);
    for (observed, exact, exact_on_left) in [(&a, &b, false), (&b, &a, true)] {
        let product = matches!(exact.node(), IntegerNode::Binary(IntOp::Multiply, ..));
        let native = observation(observed);
        let format = product
            .then(|| identity::explicit_mathematical(native.as_ref()?))
            .flatten()
            .filter(|(_, value)| {
                identity::same_exact_value_shared(&SharedIntegerTerm::from(value.clone()), exact)
            })
            .map(|(ty, _)| ty.format())
            .or_else(|| conversion::cast(native.as_ref()?, &observation(exact)?))
            .or_else(|| {
                conversion::integer_conversion(native.as_ref()?)
                    .filter(|(operand, _)| operand == exact)
                    .map(|(_, ty)| ty.format())
            });
        if let Some(format) = format {
            return Some((format, exact_on_left, exact.clone()));
        }
    }
    None
}

/// View an Integer order as lower endpoint, upper endpoint, and strictness.
fn integer_order(
    proposition: &Proposition,
) -> Option<(
    crate::kernel::SharedIntegerTerm,
    crate::kernel::SharedIntegerTerm,
    bool,
)> {
    let (operator, operands, true) = proposition.written_integer_comparison()? else {
        return None;
    };
    use crate::kernel::machine_integer::{Relation, comparison::order_integer_operands};
    let (relation, left, right) = order_integer_operands(operator, operands, true);
    match relation {
        Relation::Less | Relation::LessEqual => Some((left, right, relation == Relation::Less)),
        _ => None,
    }
}

impl<'a> crate::kernel::search::ProofSearch<Proof<'a>> {
    /// Carry one checked native order to an exact Integer endpoint. A change
    /// in strictness needs an explicit discreteness law. Keep the value at the
    /// cited read's exact state.
    pub(in crate::surface::proof) fn try_native_integer_bound(
        input: &Proof<'a>,
        source: &Proposition,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_native_integer_bound");
        let (Some(goal), Some(written)) = (input.goal(), input.surface_goal()) else {
            return Ok(None);
        };
        // A written Integer observation can retain the native comparison
        // in the kernel. Match both sides in their exact Integer reading.
        let goal_readings =
            crate::kernel::machine_integer::comparison::integer_readings_with_promotions(goal);
        let Some((goal_lo, goal_hi, goal_strict)) = std::iter::once(goal)
            .chain(&goal_readings)
            .find_map(integer_order)
        else {
            return Ok(None);
        };
        let readings =
            crate::kernel::machine_integer::comparison::integer_readings_with_promotions(source);
        for reading in std::iter::once(source).chain(&readings) {
            let Some((lo, hi, strict)) = integer_order(reading) else {
                continue;
            };
            if strict == goal_strict && same_reading(&lo, &goal_lo) && same_reading(&hi, &goal_hi) {
                return attempt::candidate_outcome(
                    input.driver().apply_step(ProofStep::CloseByFact),
                );
            }
            if !strict
                && goal_strict
                && same_reading(&hi, &goal_hi)
                && let (Some(successor), Some(lower)) = (lo.as_constant(), goal_lo.as_constant())
                && &(lower + BigInt::one()) == successor
            {
                let observed = observed_native_surface_comparison(goal, written);
                let Some((lower, ComparisonOperator::LessThan, upper)) =
                    integer_surface_ordered_parts(&observed)
                else {
                    return Ok(None);
                };
                use super::super::wide_arithmetic::have;
                let bound = le(add(lower.clone(), number(1)), upper.clone());
                let strict_bound = SyntaxProposition::Comparison {
                    left: lower.clone(),
                    operator: ComparisonOperator::LessThan,
                    right: upper.clone(),
                };
                let proof = (|| {
                    let proof = input
                        .driver()
                        .apply_step(have(bound.clone(), vec![ProofStep::CloseByFact]))?;
                    let proof = proof.driver().apply_step(have_applied(
                        strict_bound,
                        "lt_of_add_one_le",
                        vec![lower, upper],
                        vec![bound],
                    ))?;
                    proof.driver().apply_step(ProofStep::CloseByFact)
                })();
                return attempt::candidate_outcome(proof);
            }
            if !strict || goal_strict {
                continue;
            }
            let Some((lower, ComparisonOperator::LessEqual, upper)) =
                integer_surface_ordered_parts(written)
            else {
                return Ok(None);
            };
            let one = || Box::new(number(1));
            let (law, left, right, adjustment) =
                if let IntegerNode::Binary(IntOp::Add, value, increment) = goal_lo.node()
                    && same_reading(&value, &lo)
                    && increment.as_constant().is_some_and(num_traits::One::is_one)
                    && same_reading(&hi, &goal_hi)
                    && let SyntaxTerm::Add(observed, _) = lower
                {
                    ("add_one_le_of_lt", *observed, upper, None)
                } else if let (Some(bound), Some(target)) =
                    (lo.as_constant(), goal_lo.as_constant())
                    && hi == goal_hi
                    && &(bound + BigInt::one()) == target
                {
                    let original = surface_signed_integer_literal(bound);
                    let shifted = SyntaxTerm::Add(Box::new(original.clone()), one());
                    (
                        "add_one_le_of_lt",
                        original,
                        upper,
                        Some(eq(lower, shifted)),
                    )
                } else if let (Some(bound), Some(target)) =
                    (hi.as_constant(), goal_hi.as_constant())
                    && lo == goal_lo
                    && &(bound - BigInt::one()) == target
                {
                    let original = surface_signed_integer_literal(bound);
                    let shifted = SyntaxTerm::Subtract(Box::new(original.clone()), one());
                    (
                        "le_sub_one_of_lt",
                        lower,
                        original,
                        Some(eq(upper, shifted)),
                    )
                } else {
                    continue;
                };
            let granted = SyntaxProposition::Comparison {
                left: left.clone(),
                operator: ComparisonOperator::LessThan,
                right: right.clone(),
            };
            let proof = (|| {
                let scope = input.driver().open_have(granted.clone())?;
                let closed = scope.driver().apply_step(ProofStep::CloseByFact)?;
                let observed = closed.join()?;
                // The instantiated law retains its arithmetic endpoint.
                // Rewrite the printed literal to that exact expression.
                let rewritten = if let Some(adjustment) = adjustment {
                    observed
                        .driver()
                        .apply_step(ProofStep::Rewrite(adjustment))?
                } else {
                    observed
                };
                rewritten.driver().apply_step_then_close(apply(
                    law,
                    vec![left, right],
                    vec![granted],
                ))
            })();
            return attempt::candidate_outcome(proof);
        }
        Ok(None)
    }

    /// Retain a native read's available domain or its recorded initialization.
    /// Observation identities themselves need only their outer range guards.
    pub(in crate::surface::proof) fn prepare_integer_read_domain(
        proof: &Proof<'a>,
        domain: SyntaxProposition,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("prepare_integer_read_domain");
        let scope = proof.driver().open_have(domain)?;
        if let Ok(closed) = scope.driver().apply_step(ProofStep::CloseByFact) {
            return Ok(Some(closed.join()?));
        }
        Ok(None)
    }

    /// Discover connected bounds within the solve budget and replay the same
    /// proof as the selected form. The fast identity rule checks exact ranges.
    pub(in crate::surface::proof) fn try_bounded_observation_identity_closure(
        input: &Proof<'a>,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_bounded_observation_identity_closure");
        let (Some(goal), Some(surface)) = (input.goal(), input.surface_goal()) else {
            return Ok(None);
        };
        if bounded_observation_shape(goal).is_none() || has_retained_read_source(surface) {
            return Ok(None);
        }
        let Some(candidates) =
            crate::kernel::search::proposition_search::arithmetic_connected_premises(
                input.facts().assumptions(),
                goal,
            )
        else {
            return Ok(None);
        };
        if candidates.len() > 64 {
            return Ok(None);
        }
        let Some(pairs) = Self::resolve_solve_premises(input, &candidates, &[]) else {
            return Ok(None);
        };
        let premises = pairs
            .into_iter()
            .map(|(kernel, spelling)| CitedPremise { kernel, spelling })
            .collect::<Vec<_>>();
        Self::try_bounded_observation_identity_using(input, &premises)
    }

    /// Weaken the selected bounds to the observation's exact range, then
    /// let known check the explicit operation or conversion.
    pub(in crate::surface::proof) fn try_bounded_observation_identity_using(
        input: &Proof<'a>,
        premises: &[crate::surface::proof::smart_closures::CitedPremise],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_bounded_observation_identity_using");
        use super::super::wide_arithmetic::have;
        let (Some(goal), Some(surface)) = (input.goal(), input.surface_goal()) else {
            return Ok(None);
        };
        let Some(SyntaxProposition::Comparison {
            mut left,
            operator: ComparisonOperator::Equal,
            mut right,
        }) = integer_composition::canonical_surface(surface)
        else {
            return Ok(None);
        };
        // A C comparison may promote a narrow result to the input's format.
        // State the two original observations at their own types first.
        let observed = if bounded_observation_shape(goal).is_none()
            && matches!(
                goal.machine_comparison_kind(),
                Some((_, crate::kernel::CompareRelation::Equal, true))
            ) {
            left = to_integer(&left);
            right = to_integer(&right);
            let comparison = eq(left.clone(), right.clone());
            let kernel = input.lower_cited_surface_proposition(&comparison, "cast observation")?;
            Some((comparison, kernel))
        } else {
            None
        };
        let Some((format, exact_on_left, exact)) =
            bounded_observation_shape(observed.as_ref().map_or(goal, |(_, kernel)| kernel))
        else {
            return Ok(None);
        };
        for premise in premises {
            let kernel = premise.kernel.clone();
            if !input.facts().listed_premise_available(&kernel, &[], false) {
                return Ok(None);
            }
        }
        let (source, result) = if exact_on_left {
            (left, right)
        } else {
            (right, left)
        };
        let (min, max) = format.bounds();
        let integer_literal = |value: &BigInt| {
            super::super::surface_synthesis::integer_typed_expression(
                surface_signed_integer_literal(value),
            )
        };
        let source_range = exact
            .machine()
            .map(|value| crate::kernel::machine_integer::range::observation_range(&value));
        let mut proof = input.clone();
        for (upper, endpoint) in [(false, min), (true, max)] {
            let bound = |n: &BigInt| {
                if upper {
                    le(source.clone(), integer_literal(n))
                } else {
                    le(integer_literal(n), source.clone())
                }
            };
            let target = bound(&endpoint);
            let intrinsic = source_range.as_ref().and_then(|(min, max)| {
                if upper && max <= &endpoint {
                    Some(max)
                } else if !upper && min >= &endpoint {
                    Some(min)
                } else {
                    None
                }
            });
            if let Some(intrinsic) = intrinsic {
                if intrinsic == &endpoint {
                    proof = proof
                        .driver()
                        .apply_step(have(target, vec![ProofStep::CloseByFact]))?;
                } else {
                    let source_bound = bound(intrinsic);
                    proof = proof
                        .driver()
                        .apply_step(have(source_bound.clone(), vec![ProofStep::CloseByFact]))?;
                    let scope = proof.driver().open_have(target)?;
                    let source_bound =
                        proof.cite_premise(source_bound, "observation source bound")?;
                    let Some(closed) = scope
                        .driver()
                        .try_integer_composition_using(&[source_bound])?
                    else {
                        return Ok(None);
                    };
                    proof = closed.join()?;
                }
            } else {
                let scope = proof.driver().open_have(target)?;
                let Some(closed) = scope.driver().try_integer_composition_using(premises)? else {
                    return Ok(None);
                };
                proof = closed.join()?;
            }
        }
        if let Some((comparison, _)) = &observed {
            proof = proof
                .driver()
                .apply_step(have(comparison.clone(), vec![ProofStep::CloseByFact]))?;
            // C promotes a signed narrow result to uint32 when comparing it
            // with its unsigned source. That promotion preserves the value
            // only once the equality above supplies the unsigned range.
            if format.is_signed()
                && format.bits() < 32
                && exact
                    .machine()
                    .is_some_and(|value| value.ty() == MachineIntegerType::UInt32)
                && matches!(
                    goal.machine_comparison_kind(),
                    Some((MachineIntegerType::UInt32, _, true))
                )
            {
                let Some(native) = integer_composition::observed_argument(&result) else {
                    return Ok(None);
                };
                let identity = eq(result.clone(), source.clone());
                let (min, max) = MachineIntegerType::UInt32.format().bounds();
                for (source_bound, result_bound) in [
                    (
                        le(integer_literal(&min), source.clone()),
                        le(integer_literal(&min), result.clone()),
                    ),
                    (
                        le(source.clone(), integer_literal(&max)),
                        le(result.clone(), integer_literal(&max)),
                    ),
                ] {
                    proof = proof
                        .driver()
                        .apply_step(have(source_bound, vec![ProofStep::CloseByFact]))?;
                    proof = proof.driver().apply_step(have(
                        result_bound,
                        vec![ProofStep::Rewrite(identity.clone()), ProofStep::CloseByFact],
                    ))?;
                }
                let promoted = to_integer(&native_uint32_split_operand(native));
                proof = proof
                    .driver()
                    .apply_step(have(eq(promoted, result), vec![ProofStep::CloseByFact]))?;
            }
        }
        proof.driver().apply_step(ProofStep::CloseByFact).map(Some)
    }

    /// Use one endpoint per operand, then weaken the resulting endpoint.
    /// All nonliteral endpoints come from the checked selected premises.
    pub(in crate::surface::proof) fn try_int32_add_sub_using(
        input: &Proof<'a>,
        premises: &[crate::surface::proof::smart_closures::CitedPremise],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_int32_add_sub_using");
        use super::super::wide_arithmetic::have;
        let Some((operator, [left, right], true)) = &input
            .goal()
            .and_then(Proposition::written_integer_comparison)
        else {
            return Ok(None);
        };
        if *operator == Op::Equal {
            return if Self::known_bridge_using(input, premises)? {
                input.driver().apply_step(ProofStep::CloseByFact).map(Some)
            } else {
                Ok(None)
            };
        }
        let (left, right) = match operator {
            Op::LessEqual => (left, right),
            Op::GreaterEqual => (right, left),
            _ => return Ok(None),
        };
        let Some(SyntaxProposition::Comparison {
            left: written_left,
            right: written_right,
            ..
        }) = input
            .surface_goal()
            .and_then(integer_composition::canonical_surface)
        else {
            return Ok(None);
        };
        let lower = left.as_constant().is_some();
        let (result, written_result, limit) = if lower {
            (right, written_right, left)
        } else {
            (left, written_left, right)
        };
        let Some(limit) = limit.as_constant().and_then(ToPrimitive::to_i64) else {
            return Ok(None);
        };
        let (subtract, operands, written_a, written_b) = match (result.node(), &written_result) {
            (IntegerNode::Binary(IntOp::Add, a, b), SyntaxTerm::Add(written_a, written_b)) => {
                (false, [a, b], written_a, written_b)
            }
            (
                IntegerNode::Binary(IntOp::Subtract, a, b),
                SyntaxTerm::Subtract(written_a, written_b),
            ) => (true, [a, b], written_a, written_b),
            _ => return Ok(None),
        };
        // Subtracting a larger right operand gives a smaller result.
        let directions = [lower, lower != subtract];
        let literal = |term: &SharedIntegerTerm| {
            term.as_constant()
                .and_then(ToPrimitive::to_i32)
                .or_else(|| {
                    let value = term.machine()?;
                    value
                        .ty()
                        .constant_from_term(&value.operand_view().literal()?)?
                        .to_integer()
                        .to_i32()
                })
        };
        let mut endpoints = operands.each_ref().map(literal);
        for source in premises {
            let premise = source.kernel.clone();
            if !input.facts().listed_premise_available(&premise, &[], false) {
                return Ok(None);
            }
            let readings =
                crate::kernel::machine_integer::comparison::integer_readings_with_promotions(
                    &premise,
                );
            for premise in std::iter::once(&premise).chain(&readings) {
                let Some((lo, hi, false)) = &integer_order(premise) else {
                    continue;
                };
                for ((operand, slot), lower) in operands.iter().zip(&mut endpoints).zip(directions)
                {
                    let (value, endpoint) = if lower { (hi, lo) } else { (lo, hi) };
                    let Some(endpoint) = literal(endpoint) else {
                        continue;
                    };
                    if same_reading(&operand, &value)
                        && slot.is_none_or(|old| {
                            if lower {
                                endpoint > old
                            } else {
                                endpoint < old
                            }
                        })
                    {
                        *slot = Some(endpoint);
                    }
                }
            }
        }
        let [Some(a), Some(b)] = endpoints else {
            return Ok(None);
        };
        let total = if subtract {
            i64::from(a) - i64::from(b)
        } else {
            i64::from(a) + i64::from(b)
        };
        if (lower && total < limit) || (!lower && total > limit) {
            return Ok(None);
        }
        let typed =
            |value| super::super::surface_synthesis::integer_typed_expression(number(value));
        let endpoint_a = typed(i64::from(a));
        let endpoint_b = typed(i64::from(b));
        let (a, b, c, d) = if lower {
            (
                endpoint_a.clone(),
                (**written_a).clone(),
                endpoint_b.clone(),
                (**written_b).clone(),
            )
        } else {
            (
                (**written_a).clone(),
                endpoint_a.clone(),
                (**written_b).clone(),
                endpoint_b.clone(),
            )
        };
        let (law, right_bound, endpoint) = if subtract {
            (
                "subtract_le",
                le(d.clone(), c.clone()),
                SyntaxTerm::Subtract(Box::new(endpoint_a), Box::new(endpoint_b)),
            )
        } else {
            (
                "add_le",
                le(c.clone(), d.clone()),
                add(endpoint_a, endpoint_b),
            )
        };
        let sources = vec![le(a.clone(), b.clone()), right_bound];
        let limit = typed(limit);
        let (first, middle, last) = if lower {
            (limit, endpoint, written_result)
        } else {
            (written_result, endpoint, limit)
        };
        let before = le(first.clone(), middle.clone());
        let after = le(middle.clone(), last.clone());
        let (combined, weakened) = if lower {
            (after.clone(), before.clone())
        } else {
            (before.clone(), after.clone())
        };
        let proof =
            input
                .driver()
                .apply_step(have_applied(combined, law, vec![a, b, c, d], sources))?;
        let proof = proof
            .driver()
            .apply_step(have(weakened, vec![ProofStep::CloseByFact]))?;
        let proof = proof.driver().apply_step(apply(
            "le_trans",
            vec![first, middle, last],
            vec![before, after],
        ))?;
        if proof.focused_discharged() {
            Ok(Some(proof))
        } else {
            // The law publishes <= even when the written goal uses >=.
            proof.driver().apply_step(ProofStep::CloseByFact).map(Some)
        }
    }

    /// Close a selected interval obligation by computing or composing bounds.
    /// A cast comparison asks for the uncast order over the same premises.
    pub(in crate::surface::proof) fn try_interval_fact_using(
        input: &Proof<'a>,
        premises: &[crate::surface::proof::smart_closures::CitedPremise],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_interval_fact_using");
        let Some(goal) = input.goal() else {
            return Ok(None);
        };
        let mut selected = Vec::with_capacity(premises.len());
        for source in premises {
            let kernel = source.kernel.clone();
            if !input.facts().listed_premise_available(&kernel, &[], false) {
                return Ok(None);
            }
            selected.push(kernel);
        }
        let facts = crate::kernel::proof::PureFactStore::from_selected_premises(&selected);
        if crate::surface::planning::solve::computes_with_known(goal)
            || facts.pure_known_available(goal)
            || Self::known_bridge_using(input, premises)?
        {
            return input.driver().apply_step(ProofStep::CloseByFact).map(Some);
        }
        if let Some(closed) = Self::try_bounded_observation_identity_using(input, premises)? {
            return Ok(Some(closed));
        }
        // Native unsigned comparisons use their own observation, rather than
        // relabelling their bits int32. Transport a written cast explicitly.
        if matches!(goal, Proposition::ConditionIs(condition, _) if
            crate::kernel::machine_integer::comparison::structural_boolean_comparison_view(condition.producer_view())
                .is_some_and(|view| view.format == MachineIntegerType::UInt32))
            && let Some(surface @ SyntaxProposition::Comparison { left, right, .. }) =
                input.surface_goal()
            && let SyntaxProposition::Comparison {
                left: observed_left,
                operator,
                right: observed_right,
            } = observed_native_surface_comparison(goal, surface)
        {
            let mut casts = Vec::new();
            let mut uncast = |expression: &SyntaxTerm, observed| {
                let operand = match expression {
                    SyntaxTerm::CUnary {
                        operand,
                        op:
                            CUnaryOp::Cast(CastShape {
                                target_type: crate::kernel::ProgramType::UInt32,
                                ..
                            }),
                    } => Some(operand.as_ref().clone()),
                    SyntaxTerm::ProgramExpression(ProgramExpression::Cast {
                        expression,
                        target_type: crate::kernel::ProgramType::UInt32,
                        ..
                    }) => Some(SyntaxTerm::ProgramExpression(expression.as_ref().clone())),
                    _ => None,
                };
                let Some(operand) = operand else {
                    return observed;
                };
                let exact = to_integer(&operand);
                casts.push(eq(to_integer(expression), exact.clone()));
                exact
            };
            let left = uncast(left, observed_left);
            let right = uncast(right, observed_right);
            if !casts.is_empty() {
                let mut proof = input.clone();
                for identity in &casts {
                    let scope = proof.driver().open_have(identity.clone())?;
                    let Some(closed) = scope.driver().try_interval_fact_using(premises)? else {
                        return Ok(None);
                    };
                    proof = closed.join()?;
                }
                // Prove the uncast order independently, while its written
                // Integer observations are still available to the interval
                // planner. Then substitute the checked identities in the
                // original comparison and read the established order.
                let scope = proof.driver().open_have(SyntaxProposition::Comparison {
                    left,
                    operator,
                    right,
                })?;
                let Some(closed) = scope
                    .driver()
                    .try_deduce(&CitedPremise::spellings(premises))
                else {
                    return Ok(None);
                };
                proof = closed.join()?;
                for identity in casts {
                    proof = proof.driver().apply_step(ProofStep::Rewrite(identity))?;
                }
                return proof.driver().apply_step(ProofStep::CloseByFact).map(Some);
            }
        }
        if let Some(closed) = Self::try_machine_bridge_using(input, premises)? {
            return Ok(Some(closed));
        }
        if let Some(closed) = Self::try_division_bound_using(input, premises)? {
            return Ok(Some(closed));
        }
        if let Some(closed) = Self::try_multiply_order_using(input, premises)? {
            return Ok(Some(closed));
        }
        if let Some(closed) = Self::try_product_bound_using(input, premises)? {
            return Ok(Some(closed));
        }
        Self::try_integer_composition_using(input, premises)
    }

    /// Use the selected positivity and exact subtraction identity to close a
    /// signed countdown bound. Keep both observations at their written points.
    pub(in crate::surface::proof) fn try_signed_countdown_using(
        input: &Proof<'a>,
        premises: &[crate::surface::proof::smart_closures::CitedPremise],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_signed_countdown_using");
        use super::super::wide_arithmetic::have;
        use crate::kernel::IntegerTerm;

        const MAX_PREMISES: usize = 16;
        if premises.len() < 2 || premises.len() > MAX_PREMISES {
            return Ok(None);
        }
        let Some((zero, current)) = input.goal().and_then(signed_nonstrict_parts) else {
            return Ok(None);
        };
        if zero.0.written_input_view().word32_constant() != Some(0) {
            return Ok(None);
        }
        let Some((_, ComparisonOperator::LessEqual, written_current)) =
            input.surface_goal().and_then(integer_surface_ordered_parts)
        else {
            return Ok(None);
        };
        let current = current.0.retain(MachineIntegerType::Int32);

        let mut selected = Vec::with_capacity(premises.len());
        for source in premises {
            let premise = source.kernel.clone();
            if !input.facts().listed_premise_available(&premise, &[], false) {
                return Ok(None);
            }
            selected.push((premise, source));
        }

        let Some((difference, previous, amount)) = selected.iter().find_map(|(premise, source)| {
            let (Op::Equal, [left, right], true) = &premise.written_integer_comparison()?
            else {
                return None;
            };
            let (written_left, ComparisonOperator::Equal, written_right) =
                integer_surface_ordered_parts(&source.spelling)?
            else {
                return None;
            };
            for (result, exact, written_exact) in
                [(left, right, &written_right), (right, left, &written_left)]
            {
                let Some(observation) = result.machine() else {
                    continue;
                };
                if observation != current
                    && !input.facts().pure_known_available(&Proposition::condition_is(
                        crate::kernel::IntegerComparisonOperator::Equal.written(
                            IntegerTerm::Machine(current.clone()).into(),
                            result.clone(),
                        ),
                        true,
                    ))
                {
                    continue;
                }
                let IntegerNode::Binary(IntOp::Subtract, base, unit) = exact.node() else {
                    continue;
                };
                let SyntaxTerm::Subtract(written_base, written_unit) = written_exact else {
                    continue;
                };
                if unit
                    .value_reading_or_self()
                    .as_constant()
                    .and_then(ToPrimitive::to_i32)
                    != Some(1)
                    || !selected.iter().any(|(premise, _)| {
                        let readings =
                            crate::kernel::machine_integer::comparison::integer_readings_with_promotions(premise);
                        std::iter::once(premise).chain(&readings).any(|reading| {
                            integer_order(reading).is_some_and(|(lower, upper, strict)| {
                                strict
                                    && lower
                                        .value_reading_or_self()
                                        .as_constant()
                                        .is_some_and(Zero::is_zero)
                                    && same_reading(&upper, &base)
                            })
                        })
                    })
                {
                    continue;
                }
                return Some((
                    written_exact.clone(),
                    (**written_base).clone(),
                    (**written_unit).clone(),
                ));
            }
            None
        }) else {
            return Ok(None);
        };

        let proof = (|| {
            let zero = number(0);
            let one = super::super::surface_synthesis::integer_typed_expression(number(1));
            let positive = SyntaxProposition::Comparison {
                left: zero.clone(),
                operator: ComparisonOperator::LessThan,
                right: previous.clone(),
            };
            let step = le(add(zero.clone(), one.clone()), previous.clone());
            let lower = le(one.clone(), previous.clone());
            let unit = le(amount.clone(), one.clone());
            let exact_bound = le(
                SyntaxTerm::Subtract(Box::new(one.clone()), Box::new(one.clone())),
                difference.clone(),
            );
            let observed = to_integer(&written_current);
            let identity = eq(observed.clone(), difference);
            let proof = input
                .driver()
                .apply_step(have(positive.clone(), vec![ProofStep::CloseByFact]))?;
            let proof = proof.driver().apply_step(have_applied(
                step,
                "add_one_le_of_lt",
                vec![zero.clone(), previous.clone()],
                vec![positive],
            ))?;
            let proof = proof
                .driver()
                .apply_step(have(lower.clone(), vec![ProofStep::CloseByFact]))?;
            let proof = proof
                .driver()
                .apply_step(have(unit.clone(), vec![ProofStep::CloseByFact]))?;
            let proof = proof.driver().apply_step(have_applied(
                exact_bound,
                "subtract_le",
                vec![one.clone(), previous, one, amount],
                vec![lower, unit],
            ))?;
            let proof = proof
                .driver()
                .apply_step(have(identity.clone(), vec![ProofStep::CloseByFact]))?;
            let proof = proof.driver().apply_step(have(
                le(zero, observed),
                vec![ProofStep::Rewrite(identity), ProofStep::CloseByFact],
            ))?;
            proof.driver().apply_step(ProofStep::CloseByFact)
        })();
        attempt::candidate_outcome(proof)
    }

    /// Prove a stated fact without any route back to a signed certificate.
    pub(in crate::surface::proof) fn ordinary_integer_fact(
        proof: &Proof<'a>,
        target: SyntaxProposition,
        premises: &[crate::surface::proof::smart_closures::CitedPremise],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("ordinary_integer_fact");
        let mut atomic = Vec::new();
        let mut pending = premises.iter().rev().cloned().collect::<Vec<_>>();
        while let Some(premise) = pending.pop() {
            if let (SyntaxProposition::And(a, b), Proposition::And(ka, kb)) =
                (&premise.spelling, &premise.kernel)
            {
                pending.push(CitedPremise {
                    kernel: kb.as_ref().clone(),
                    spelling: b.as_ref().clone(),
                });
                pending.push(CitedPremise {
                    kernel: ka.as_ref().clone(),
                    spelling: a.as_ref().clone(),
                });
            } else {
                atomic.push(premise);
            }
        }
        let premises = atomic.as_slice();
        let scope = proof.driver().open_have(target.clone())?;
        let retained = has_retained_read_source(&target)
            || premises
                .iter()
                .any(|premise| has_retained_read_source(&premise.spelling));
        let add_sub = retained && scope.body().goal().is_some_and(is_int32_add_sub_obligation);
        let driver = scope.driver();
        if add_sub
            && let Some(closed) =
                attempt::candidate_outcome(driver.try_int32_add_sub_using(premises))?.flatten()
        {
            return Ok(Some(closed.join()?));
        }
        if retained && let Some(closed) = driver.try_signed_countdown_using(premises)? {
            return Ok(Some(closed.join()?));
        }
        if retained
            && let Some(closed) = {
                // A cited copy of the goal, or a goal-local computation,
                // needs no retained-read compatibility rule.
                let body = scope.body();
                let goal = body.goal();
                let mut known =
                    goal.is_some_and(crate::surface::planning::solve::computes_with_known);
                let mut sources = Vec::with_capacity(premises.len());
                let all_available = premises.iter().all(|source| {
                    let premise = source.kernel.clone();
                    known |= goal == Some(&premise);
                    let available = body.facts().listed_premise_available(&premise, &[], false);
                    sources.push(premise);
                    available
                });
                if all_available && !known {
                    for source in &sources {
                        if let Some(closed) = driver.try_native_integer_bound(source)?
                            && closed.is_complete()
                        {
                            return Ok(Some(closed.join()?));
                        }
                    }
                }
                if all_available && known {
                    attempt::candidate_outcome(driver.apply_step(ProofStep::CloseByFact))?
                } else {
                    None
                }
            }
            && closed.is_complete()
        {
            return Ok(Some(closed.join()?));
        }
        if let Some(closed) = driver.try_interval_fact_using(premises)? {
            return Ok(Some(closed.join()?));
        }
        // A visible initialized read is not necessarily a stored pure fact.
        // Publish its domain before lowering
        // arithmetic premises or using the read as a theorem argument.
        let mut prepared = proof.clone();
        for written in written_integer_observations_with_entry(
            std::iter::once(&target).chain(premises.iter().map(|premise| &premise.spelling)),
            false,
        ) {
            let Some(expression) = integer_composition::observed_argument(&written) else {
                continue;
            };
            let domain = SyntaxProposition::Defined { expression };
            let Ok(kernel) =
                prepared.lower_cited_surface_proposition(&domain, "Integer read domain")
            else {
                continue;
            };
            if matches!(kernel, Proposition::MemoryReadDefined { .. })
                && !prepared
                    .facts()
                    .listed_premise_available(&kernel, &[], false)
            {
                let Some(next) = Self::prepare_integer_read_domain(&prepared, domain)? else {
                    return Ok(None);
                };
                prepared = next;
            }
        }
        let mut scope = prepared.driver().open_have(target)?;
        if let Some(closed) = scope.driver().try_interval_fact_using(premises)? {
            return Ok(Some(closed.join()?));
        }
        // These are the exact observation identities the plan published.
        // Rewrite the outermost recent operation first, leaving child values
        // opaque so their selected interval endpoints still name them directly.
        for premise in premises.iter().rev() {
            if let SyntaxProposition::Comparison {
                left: SyntaxTerm::Call { name, .. },
                operator: ComparisonOperator::Equal,
                ..
            } = &premise.spelling
                && name == "to_integer"
            {
                scope = scope
                    .driver()
                    .apply_step(ProofStep::Rewrite(premise.spelling.clone()))?;
                if let Some(closed) = scope.driver().try_interval_fact_using(premises)? {
                    return Ok(Some(closed.join()?));
                }
            }
        }
        Ok(None)
    }

    pub(in crate::surface::proof) fn apply_signed_interval_composition(
        proof: &Proof<'a>,
        certificate: &SignedIntervalPlan,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("apply_signed_interval_composition");
        let mut proof = proof.clone();
        let mut values = Vec::<Value>::new();
        let mut identities = Vec::new();
        // Each endpoint fact is established once per certificate; a later
        // interval with the same endpoint cites the earlier `have`.
        let mut established = std::collections::HashSet::<SyntaxProposition>::new();
        let unstated_sums = extraction_only_sums(certificate);
        let last_interval = certificate.nodes.iter().rposition(|node| {
            crate::instrumentation::record_deterministic_work(1);
            matches!(
                node,
                SignedArithmeticStep::IntervalFromAffine { .. }
                    | SignedArithmeticStep::IntervalFromAffineDirect { .. }
                    | SignedArithmeticStep::IntervalAtom { .. }
                    | SignedArithmeticStep::IntervalIntersect { .. }
                    | SignedArithmeticStep::IntervalAdd { .. }
                    | SignedArithmeticStep::IntervalSubtract { .. }
                    | SignedArithmeticStep::IntervalMultiply { .. }
                    | SignedArithmeticStep::IntervalAddBounded { .. }
                    | SignedArithmeticStep::IntervalRemainder { .. }
                    | SignedArithmeticStep::IntervalRemainderAdd { .. }
                    | SignedArithmeticStep::IntervalShiftLeft { .. }
                    | SignedArithmeticStep::IntervalArithmeticShiftRight { .. }
                    | SignedArithmeticStep::IntervalBitwiseAnd { .. }
                    | SignedArithmeticStep::IntervalNarrowedCast { .. }
            )
        });
        for (node_index, node) in certificate.nodes.iter().enumerate() {
            crate::instrumentation::record_deterministic_work(1);
            let mut inputs = Vec::new();
            let mut refs = Vec::new();
            use SignedArithmeticStep::*;
            let claim = match node {
                Premise { proposition, .. } => {
                    values.push(Value::Claim(proposition.clone()));
                    continue;
                }
                DefinedPremise { term, .. } => {
                    let proposition = SyntaxProposition::Defined {
                        expression: term.clone(),
                    };
                    let scope = proof.driver().open_have(proposition.clone())?;
                    let closed = scope.driver().apply_step(ProofStep::CloseByFact)?;
                    proof = closed.join()?;
                    values.push(Value::Defined(proposition));
                    continue;
                }
                Trivial { result } | Int32Range { result } => Some(result.clone()),
                Scale { source, result, .. } | EqualityToLessEqual { source, result, .. } => {
                    refs.push(*source);
                    Some(result.clone())
                }
                Add { left, right, .. } if unstated_sums[node_index] => {
                    values.push(Value::Inputs(
                        [*left, *right]
                            .into_iter()
                            .flat_map(|index| values[index].facts())
                            .collect(),
                    ));
                    continue;
                }
                Add {
                    left,
                    right,
                    result,
                } => {
                    refs.extend([*left, *right]);
                    Some(result.clone())
                }
                EqualityFromBounds {
                    lower,
                    upper,
                    result,
                } => {
                    refs.extend([*lower, *upper]);
                    Some(result.clone())
                }
                StrictFromDisequal {
                    bound,
                    disequal,
                    result,
                } => {
                    refs.extend([*bound, *disequal]);
                    Some(result.clone())
                }
                AffinePremise {
                    source,
                    left_evidence,
                    right_evidence,
                    result,
                } => {
                    refs.extend([*source, *left_evidence, *right_evidence]);
                    Some(result.clone())
                }
                AffineConclusion {
                    source,
                    evidence,
                    result,
                } => {
                    refs.extend([*source, *evidence]);
                    Some(result.clone())
                }
                AffineConclusionWithEvidence {
                    source,
                    left_evidence,
                    right_evidence,
                    result,
                } => {
                    refs.extend([*source, *left_evidence, *right_evidence]);
                    Some(result.clone())
                }
                IntervalCompare {
                    left,
                    right,
                    result,
                    ..
                } => {
                    refs.extend([*left, *right]);
                    Some(result.clone())
                }
                _ => None,
            };
            let interval = match node {
                IntervalFromAffine {
                    source,
                    term,
                    lower,
                    upper,
                }
                | IntervalFromAffineDirect {
                    source,
                    term,
                    lower,
                    upper,
                } => {
                    refs.push(*source);
                    Some((term.clone(), *lower, *upper))
                }
                IntervalAtom { term, lower, upper } => Some((term.clone(), *lower, *upper)),
                IntervalIntersect {
                    left,
                    right,
                    result,
                } => {
                    refs.extend([*left, *right]);
                    Some((values[*left].term().unwrap(), result.lower, result.upper))
                }
                IntervalAdd {
                    left,
                    right,
                    defined,
                    result,
                }
                | IntervalSubtract {
                    left,
                    right,
                    defined,
                    result,
                }
                | IntervalMultiply {
                    left,
                    right,
                    defined,
                    result,
                } => {
                    refs.extend([*left, *right, *defined]);
                    let (a, b) = (
                        Box::new(values[*left].term().unwrap()),
                        Box::new(values[*right].term().unwrap()),
                    );
                    let term = match node {
                        IntervalAdd { .. } => SyntaxTerm::Add(a, b),
                        IntervalSubtract { .. } => SyntaxTerm::Subtract(a, b),
                        _ => SyntaxTerm::Multiply(a, b),
                    };
                    Some((term, result.lower, result.upper))
                }
                IntervalAddBounded {
                    left,
                    right,
                    result,
                } => {
                    refs.extend([*left, *right]);
                    Some((
                        SyntaxTerm::Add(
                            Box::new(values[*left].term().unwrap()),
                            Box::new(values[*right].term().unwrap()),
                        ),
                        result.lower,
                        result.upper,
                    ))
                }
                IntervalRemainder {
                    operand,
                    divisor,
                    defined,
                    result,
                } => {
                    refs.extend([*operand, *defined]);
                    Some((
                        SyntaxTerm::Remainder(
                            Box::new(values[*operand].term().unwrap()),
                            Box::new(number(i64::from(*divisor))),
                        ),
                        result.lower,
                        result.upper,
                    ))
                }
                IntervalRemainderAdd {
                    operand,
                    remainder,
                    addend,
                    divisor,
                    result,
                } => {
                    refs.extend([*operand, *remainder]);
                    Some((
                        SyntaxTerm::Remainder(
                            Box::new(SyntaxTerm::Add(
                                Box::new(values[*operand].term().unwrap()),
                                Box::new(number(i64::from(*addend))),
                            )),
                            Box::new(number(i64::from(*divisor))),
                        ),
                        result.lower,
                        result.upper,
                    ))
                }
                IntervalShiftLeft {
                    operand,
                    shift,
                    defined,
                    result,
                } => {
                    refs.extend([*operand, *defined]);
                    Some((
                        SyntaxTerm::ShiftLeft(
                            Box::new(values[*operand].term().unwrap()),
                            Box::new(number(i64::from(*shift))),
                        ),
                        result.lower,
                        result.upper,
                    ))
                }
                IntervalArithmeticShiftRight {
                    operand,
                    shift,
                    result,
                } => {
                    refs.push(*operand);
                    Some((
                        SyntaxTerm::ShiftRight(
                            Box::new(values[*operand].term().unwrap()),
                            Box::new(number(i64::from(*shift))),
                        ),
                        result.lower,
                        result.upper,
                    ))
                }
                IntervalBitwiseAnd {
                    operand,
                    mask,
                    result,
                } => {
                    refs.push(*operand);
                    Some((
                        SyntaxTerm::BitwiseAnd(
                            Box::new(values[*operand].term().unwrap()),
                            Box::new(number(i64::from(*mask as i32))),
                        ),
                        result.lower,
                        result.upper,
                    ))
                }
                IntervalNarrowedCast {
                    operand,
                    destination,
                    result,
                    ..
                } => {
                    refs.push(*operand);
                    Some((
                        SyntaxTerm::CUnary {
                            operand: Box::new(values[*operand].term().unwrap()),
                            op: CUnaryOp::Cast(CastShape::new(
                                destination.program_type(),
                                crate::kernel::IntegerCastMode::Standard,
                            )),
                        },
                        result.lower,
                        result.upper,
                    ))
                }
                _ => None,
            };
            for index in refs {
                inputs.extend(values[index].facts());
            }
            if let Some(claim) = claim {
                if let Some(scope) =
                    attempt::candidate_outcome(proof.driver().open_have(claim.clone()))?
                    && let Some(closed) = scope.driver().try_interval_fact_using(
                        &proof.cite_premises(&inputs, "interval premise")?,
                    )?
                {
                    proof = closed.join()?;
                    values.push(Value::Claim(claim));
                    continue;
                }
                inputs.extend(identities.iter().cloned());
                let Some(next) = Self::ordinary_integer_fact(
                    &proof,
                    claim.clone(),
                    &proof.cite_premises(&inputs, "interval premise")?,
                )?
                else {
                    return Ok(None);
                };
                proof = next;
                values.push(Value::Claim(claim));
            } else if let Some((term, lo, hi)) = interval {
                if let IntervalNarrowedCast { operand, .. } = node {
                    let identity = eq(observed(&term), observed(&values[*operand].term().unwrap()));
                    let Some(next) = Self::ordinary_integer_fact(
                        &proof,
                        identity.clone(),
                        &proof.cite_premises(&values[*operand].facts(), "interval premise")?,
                    )?
                    else {
                        return Ok(None);
                    };
                    proof = next;
                    inputs.push(identity.clone());
                    identities.push(identity);
                }
                if let IntervalRemainderAdd {
                    operand,
                    remainder,
                    addend,
                    divisor,
                    ..
                } = node
                {
                    let base = values[*operand].term().unwrap();
                    let old_remainder = values[*remainder].term().unwrap();
                    let k = number(i64::from(*addend));
                    let d = number(i64::from(*divisor));
                    let sum = add(base.clone(), k.clone());
                    let n = add(observed(&base), k.clone());
                    let exact_bounds = [
                        le(number(i64::from(i32::MIN)), n.clone()),
                        le(n.clone(), number(i64::from(i32::MAX))),
                    ];
                    for bound in &exact_bounds {
                        let Some(next) = Self::ordinary_integer_fact(
                            &proof,
                            bound.clone(),
                            &proof.cite_premises(&values[*operand].facts(), "interval premise")?,
                        )?
                        else {
                            return Ok(None);
                        };
                        proof = next;
                    }
                    let sum_identity = eq(observed(&sum), n.clone());
                    let Some(next) = Self::ordinary_integer_fact(
                        &proof,
                        sum_identity.clone(),
                        &proof.cite_premises(&exact_bounds, "interval premise")?,
                    )?
                    else {
                        return Ok(None);
                    };
                    proof = next;

                    let positive = le(number(1), d.clone());
                    let nonzero = SyntaxProposition::Comparison {
                        left: observed(&d),
                        operator: ComparisonOperator::NotEqual,
                        right: number(0),
                    };
                    for guard in [positive.clone(), nonzero.clone()] {
                        proof = proof
                            .driver()
                            .apply_step(super::super::wide_arithmetic::have(
                                guard,
                                vec![ProofStep::CloseByFact],
                            ))?;
                    }
                    let math_old =
                        truncating("truncating_remainder", observed(&base), observed(&d));
                    let math_new = truncating("truncating_remainder", observed(&sum), observed(&d));
                    let mut observations = Vec::new();
                    for (dividend, native, mathematical) in [
                        (base.clone(), old_remainder.clone(), math_old.clone()),
                        (sum.clone(), term.clone(), math_new.clone()),
                    ] {
                        // `defined(dividend % d)` claims the remainder alone;
                        // the dividend argument owes its own domain.
                        let dividend_domain = SyntaxProposition::Defined {
                            expression: dividend.clone(),
                        };
                        let domain = SyntaxProposition::Defined {
                            expression: native.clone(),
                        };
                        for guard in [dividend_domain.clone(), domain.clone()] {
                            proof =
                                proof
                                    .driver()
                                    .apply_step(super::super::wide_arithmetic::have(
                                        guard,
                                        vec![ProofStep::CloseByFact],
                                    ))?;
                        }
                        let identity = eq(observed(&native), mathematical);
                        proof = proof.driver().apply_step(have_applied(
                            identity.clone(),
                            "int32_remainder_to_integer",
                            vec![dividend, d.clone()],
                            vec![dividend_domain, domain, nonzero.clone()],
                        ))?;
                        observations.push(identity);
                    }
                    let Value::Interval {
                        lower_endpoint: old_lo,
                        ..
                    } = &values[*remainder]
                    else {
                        return Ok(None);
                    };
                    let shift = (*old_lo + i64::from(*addend)).div_euclid(i64::from(*divisor));
                    let adjustment = i64::from(*addend) - shift * i64::from(*divisor);
                    let q = truncating("truncating_quotient", observed(&base), d.clone());
                    let translated_q = add(q.clone(), number(shift));
                    let residue = add(observed(&old_remainder), number(adjustment));
                    let original = eq(
                        observed(&base),
                        add(mul(q.clone(), d.clone()), math_old.clone()),
                    );
                    proof = proof.driver().apply_step(have_applied(
                        original.clone(),
                        "truncation_identity",
                        vec![observed(&base), d.clone()],
                        vec![nonzero.clone()],
                    ))?;
                    let expanded_product = eq(
                        mul(translated_q.clone(), d.clone()),
                        add(mul(q.clone(), d.clone()), mul(number(shift), d.clone())),
                    );
                    proof = proof.driver().apply_step(have_applied(
                        expanded_product.clone(),
                        "multiply_add",
                        vec![q.clone(), number(shift), d.clone()],
                        vec![nonzero.clone()],
                    ))?;
                    let expanded_sum_rhs =
                        add(add(mul(q.clone(), d.clone()), math_old.clone()), k.clone());
                    let expanded_sum = eq(n.clone(), expanded_sum_rhs.clone());
                    proof = proof.driver().apply_step(have_applied(
                        expanded_sum,
                        "equal_add",
                        vec![
                            observed(&base),
                            add(mul(q.clone(), d.clone()), math_old.clone()),
                            k.clone(),
                            k,
                        ],
                        vec![original, nonzero.clone()],
                    ))?;
                    let residue_algebra = eq(
                        add(
                            add(mul(q.clone(), d.clone()), mul(number(shift), d.clone())),
                            add(math_old.clone(), number(adjustment)),
                        ),
                        expanded_sum_rhs,
                    );
                    proof = proof
                        .driver()
                        .apply_step(super::super::wide_arithmetic::have(
                            residue_algebra.clone(),
                            vec![ProofStep::CloseByFact],
                        ))?;
                    let reconstruction = eq(
                        n.clone(),
                        add(mul(translated_q.clone(), d.clone()), residue.clone()),
                    );
                    proof = proof
                        .driver()
                        .apply_step(super::super::wide_arithmetic::have(
                            reconstruction.clone(),
                            vec![
                                ProofStep::Rewrite(expanded_product),
                                ProofStep::Rewrite(observations[0].clone()),
                                ProofStep::Rewrite(residue_algebra),
                                ProofStep::CloseByFact,
                            ],
                        ))?;
                    let guards = vec![
                        nonzero,
                        positive,
                        le(number(0), n.clone()),
                        le(number(0), residue.clone()),
                        le(
                            residue.clone(),
                            SyntaxTerm::Subtract(Box::new(d.clone()), Box::new(number(1))),
                        ),
                        reconstruction,
                    ];
                    for guard in &guards[2..5] {
                        let Some(next) = Self::ordinary_integer_fact(
                            &proof,
                            guard.clone(),
                            &proof.cite_premises(&inputs, "interval premise")?,
                        )?
                        else {
                            return Ok(None);
                        };
                        proof = next;
                    }
                    let mathematical = eq(
                        truncating("truncating_remainder", n.clone(), d.clone()),
                        residue.clone(),
                    );
                    proof = proof.driver().apply_step(have_applied(
                        mathematical,
                        "nonnegative_remainder_from_reconstruction",
                        vec![n, d, translated_q, residue.clone()],
                        guards,
                    ))?;
                    let translated = eq(observed(&term), residue);
                    proof = proof
                        .driver()
                        .apply_step(super::super::wide_arithmetic::have(
                            translated.clone(),
                            vec![
                                ProofStep::Rewrite(observations[1].clone()),
                                ProofStep::Rewrite(sum_identity),
                                ProofStep::CloseByFact,
                            ],
                        ))?;
                    inputs.push(translated.clone());
                    identities.push(translated);
                }
                // Prove the exact Integer range from the children's bounds,
                // then publish the native observation identity. Endpoint proofs
                // rewrite that identity and use ordinary Integer laws.
                let exact = match &term {
                    SyntaxTerm::Add(a, b) => Some(SyntaxTerm::Add(
                        Box::new(observed(a)),
                        Box::new(observed(b)),
                    )),
                    SyntaxTerm::Subtract(a, b) => Some(SyntaxTerm::Subtract(
                        Box::new(observed(a)),
                        Box::new(observed(b)),
                    )),
                    SyntaxTerm::Multiply(a, b) => Some(SyntaxTerm::Multiply(
                        Box::new(observed(a)),
                        Box::new(observed(b)),
                    )),
                    _ => None,
                };
                let retained_product = matches!(node, IntervalMultiply { .. })
                    && inputs.iter().any(has_retained_read_source);
                let result_identity = if let Some(exact) = exact {
                    let bounds = [
                        le(number(i64::from(i32::MIN)), exact.clone()),
                        le(exact.clone(), number(i64::from(i32::MAX))),
                    ];
                    for bound in &bounds {
                        if retained_product {
                            let candidate = (|| {
                                let scope = proof.driver().open_have(bound.clone())?;
                                scope
                                    .driver()
                                    .try_product_bound_using(
                                        &proof.cite_premises(&inputs, "interval premise")?,
                                    )?
                                    .filter(|closed| closed.is_complete())
                                    .map(|closed| closed.join())
                                    .transpose()
                            })();
                            if let Some(next) = attempt::candidate_outcome(candidate)?.flatten() {
                                proof = next;
                                continue;
                            }
                        }
                        let Some(next) = Self::ordinary_integer_fact(
                            &proof,
                            bound.clone(),
                            &proof.cite_premises(&inputs, "interval premise")?,
                        )?
                        else {
                            return Ok(None);
                        };
                        proof = next;
                    }
                    let identity = eq(observed(&term), exact);
                    let Some(next) = Self::ordinary_integer_fact(
                        &proof,
                        identity.clone(),
                        &proof.cite_premises(&bounds, "interval premise")?,
                    )?
                    else {
                        return Ok(None);
                    };
                    proof = next;
                    inputs.push(identity.clone());
                    identities.push(identity.clone());
                    Some(identity)
                } else {
                    None
                };
                // The final operation can close the original goal directly
                // from its children's bounds. Avoid publishing an unused
                // pair of native endpoints and then restating that same goal.
                if last_interval == Some(node_index)
                    && let Some(closed) = Self::try_interval_fact_using(
                        &proof,
                        &proof.cite_premises(
                            &inputs
                                .iter()
                                .cloned()
                                .chain(certificate.nodes.iter().filter_map(|node| match node {
                                    Premise { proposition, .. } => Some(proposition.clone()),
                                    _ => None,
                                }))
                                .collect::<Vec<_>>(),
                            "interval premise",
                        )?,
                    )?
                {
                    return Ok(Some(closed));
                }
                let lower = le(number(lo), observed(&term));
                let upper = le(observed(&term), number(hi));
                let retained_identity = result_identity.filter(|_| {
                    retained_product
                        || (matches!(term, SyntaxTerm::Add(..) | SyntaxTerm::Subtract(..))
                            && inputs.iter().any(has_retained_read_source))
                });
                for bound in [&lower, &upper] {
                    if !established.insert(bound.clone()) {
                        continue;
                    }
                    if let Some(identity) = &retained_identity {
                        // Retain the native endpoint after proving its bound
                        // through the checked exact-operation identity.
                        let candidate = (|| {
                            let scope = proof.driver().open_have(bound.clone())?;
                            let rewritten = scope
                                .driver()
                                .apply_step(ProofStep::Rewrite(identity.clone()))?;
                            let closed = if retained_product {
                                rewritten.driver().try_product_bound_using(
                                    &proof.cite_premises(&inputs, "interval premise")?,
                                )?
                            } else {
                                rewritten.driver().try_int32_add_sub_using(
                                    &proof.cite_premises(&inputs, "interval premise")?,
                                )?
                            };
                            closed
                                .filter(|closed| closed.is_complete())
                                .map(|closed| closed.join())
                                .transpose()
                        })();
                        if let Some(next) = attempt::candidate_outcome(candidate)?.flatten() {
                            proof = next;
                            continue;
                        }
                    }
                    let Some(next) = Self::ordinary_integer_fact(
                        &proof,
                        bound.clone(),
                        &proof.cite_premises(&inputs, "interval premise")?,
                    )?
                    else {
                        return Ok(None);
                    };
                    proof = next;
                }
                values.push(Value::Interval {
                    term,
                    lower,
                    upper,
                    lower_endpoint: lo,
                });
            }
            if proof.focused_discharged() {
                return Ok(Some(proof));
            }
        }
        if proof.surface_goal().is_some_and(|goal| {
            !matches!(
                surface_comparison_with_anchored_operands(goal),
                SyntaxProposition::Comparison { .. }
            )
        }) && let Ok(closed) = proof.driver().apply_step(ProofStep::CloseByFact)
        {
            return Ok(Some(closed));
        }
        let Some(target) = proof.surface_goal().cloned() else {
            return Ok(Some(proof.driver().apply_step(ProofStep::CloseByFact)?));
        };
        let mut premises = values[certificate.conclusion].facts();
        premises.extend(identities);
        let scope = Self::ordinary_integer_fact(
            &proof,
            target,
            &proof.cite_premises(&premises, "interval premise")?,
        )?;
        let Some(scope) = scope else {
            return Ok(None);
        };
        Ok(Some(scope.driver().apply_step(ProofStep::CloseByFact)?))
    }
}

#[cfg(test)]
mod tests {
    use crate::surface::{
        expand_c_claim_source_by_label, verify_c_sources, without_implicit_solve,
    };
    fn check(parameters: &str, requires: &str, goal: &str) {
        let source = format!(
            "theorem migrated({parameters}) {{ {requires} ensures {goal} by {{ deduce({}); }} }}",
            requires
                .replace("requires ", "")
                .trim_end_matches(';')
                .replace(';', ",")
        );
        let expanded = expand_c_claim_source_by_label(
            &source,
            &[],
            &crate::surface::claim_labels::claim(&source, &[], "ensures"),
        )
        .unwrap_or_else(|e| panic!("{}", e.message()));
        assert!(!expanded.contains("solve("), "{expanded}");
        assert!(!expanded.contains("normalize("), "{source}\n{expanded}");
        without_implicit_solve(|| verify_c_sources(&expanded, &[]))
            .unwrap_or_else(|e| panic!("{}\n{expanded}", e.message()));
    }
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 1.6s in the parallel gate"]
    fn signed_interval_addition_expands_ordinary() {
        check(
            "x: int32, y: int32",
            "requires x < y;",
            "to_integer(x + 1) <= to_integer(y)",
        );
    }
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.8s in the parallel gate"]
    fn signed_interval_product_expands_ordinary() {
        check(
            "x: int32",
            "requires 0 <= x; requires x <= 10; requires defined(x * x);",
            "to_integer((x * x) as int32) <= 100",
        );
    }
    #[test]
    fn signed_interval_mask_expands_ordinary() {
        check("x: int32", "", "(x & 255) <= 255");
    }
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 1.2s in the parallel gate"]
    fn native_interval_observations_survive_fresh_replay() {
        check(
            "x: int32",
            "requires 0 <= x; requires x <= 100; requires defined(x << 2);",
            "to_integer((x << 2) as int32) <= 400",
        );
        check(
            "x: int32",
            "requires -100 <= x; requires x <= -1;",
            "to_integer((x >> 2) as int32) <= -1",
        );
    }
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: complete signed interval expansion and fresh replay"]
    fn signed_interval_operations_expand_and_replay_without_certificates() {
        let mut failures = Vec::new();
        for (requirements, goal) in [
            (
                "requires 0 <= x; requires x <= 100;",
                "to_integer(x + 1) <= to_integer(x + 2)",
            ),
            ("requires 0 <= x;", "to_integer(x - 1) < to_integer(x)"),
            (
                "requires 0 <= x; requires x <= 10;",
                "to_integer((x + x) as int32) <= 20",
            ),
            (
                "requires 0 <= x; requires x <= 100; requires defined(x % 7);",
                "to_integer((x % 7) as int32) <= 6",
            ),
            (
                "requires 0 <= x; requires x <= 100; requires 0 <= x % 8; requires x % 8 <= 2;",
                "to_integer(((x + 1) % 8) as int32) <= 3",
            ),
            (
                "requires 0 <= x; requires x <= 100; requires 6 <= x % 8; requires x % 8 <= 7;",
                "to_integer(((x + 3) % 8) as int32) <= 2",
            ),
            (
                "requires 8 <= x; requires x <= 100; requires 2 <= x % 8; requires x % 8 <= 3;",
                "1 <= to_integer(((x + -1) % 8) as int32)",
            ),
            (
                "requires -10 <= x; requires x <= 10;",
                "to_integer(x as int8) == to_integer(x)",
            ),
            (
                "requires 0 <= x; requires x <= 100;",
                "(x as uint32) <= 100u32",
            ),
        ] {
            if std::panic::catch_unwind(|| check("x: int32", requirements, goal)).is_err() {
                failures.push(goal);
            }
        }
        for (parameters, requirements, goal) in [
            (
                "a: int32, b: int32",
                "requires a == b + 1; requires 0 <= b; requires b <= 100;",
                "to_integer(a - 1) == to_integer(b)",
            ),
            (
                "a: int64",
                "requires a > -9223372036854775808i64;",
                "defined(-a)",
            ),
        ] {
            if std::panic::catch_unwind(|| check(parameters, requirements, goal)).is_err() {
                failures.push(goal);
            }
        }
        assert!(failures.is_empty(), "{failures:?}");
    }
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 2.0s in the parallel gate"]
    fn signed_interval_migration_rejects_missing_evidence_and_undefined_operations() {
        for source in [
            "theorem rejected(x: int32,y: int32) {requires 0<=x; requires x<=10; requires 0<=y; requires y<=10; ensures defined(x+y) by {deduce(0<=x,0<=y);}}",
            "theorem rejected(x: int32,y: int32) {requires defined(x+y); ensures defined(x+y) by {deduce();}}",
            "theorem rejected(a: int32,b: int32) {requires 0<=a; requires 0<=b; requires defined(a+b); ensures 0<=to_integer(a+b) by {deduce(0<=a,0<=b);}}",
            "theorem rejected(x: int32) {requires x==1; ensures defined(x+1) by {deduce(x==1,defined(x+2147483647));}}",
            "theorem rejected(x: int32,y: int32) {requires x<=y; ensures to_integer(x+1)<=to_integer(y) by {deduce(x<=y);}}",
            "theorem rejected(x: int64) {requires x==9223372036854775807i64; ensures defined(x+1i64) by {deduce(x==9223372036854775807i64);}}",
            "theorem rejected(x: int32) {requires x == -1; ensures defined(x << 1) by {deduce(x == -1);}}",
            "theorem rejected(x: int32) {requires x == -2147483648; ensures defined(x % -1) by {deduce(x == -2147483648);}}",
        ] {
            crate::surface::parse(source).unwrap();
            assert!(
                verify_c_sources(source, &[]).is_err(),
                "accepted missing evidence: {source}"
            );
        }
    }
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: C field-read definedness expansion and replay"]
    fn signed_definedness_over_a_produced_read_expands_ordinary() {
        let c = "struct pool { int32 used; int32 capacity; }; void init(struct pool* pool, int32 capacity) { pool->capacity = capacity; } void f(struct pool* pool) { init(pool, 1); }";
        let source = r#"
resource control(pool: struct pool*) { owns *pool; }
verifying "read.c";
void init(struct pool* pool,int32 capacity) {
    consumes *pool;
    produces control(pool);
    ensures pool->capacity == capacity;
    ensures defined(pool->capacity);
} by {step(); fold(control(pool));}
void f(struct pool* pool) {consumes *pool; produces control(pool);}
by {step(); have defined(pool->capacity - 1) by close();}
"#;
        let mut expanded = source.to_owned();
        for function in ["init", "f"] {
            expanded = crate::surface::expand_c_claim_source(
                &expanded,
                &[("read.c", c)],
                function,
                crate::surface::ContractProofClaim::Grouped,
            )
            .unwrap();
        }
        without_implicit_solve(|| verify_c_sources(&expanded, &[("read.c", c)]))
            .unwrap_or_else(|e| panic!("{}\n{expanded}", e.message()));
    }
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 1.1s in the parallel gate"]
    fn signed_definedness_32_expands_ordinary() {
        check(
            "x: int32, y: int32",
            "requires 0 <= x; requires x <= 10; requires 0 <= y; requires y <= 20;",
            "defined(x + y)",
        );
    }
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 1.0s in the parallel gate"]
    fn signed_definedness_64_expands_ordinary() {
        check(
            "x: int64, y: int64",
            "requires 0i64 <= x; requires x <= 10i64; requires 0i64 <= y; requires y <= 20i64;",
            "defined(x - y)",
        );
    }
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: grouped struct-field expansion and strict replay"]
    fn signed_unfolded_struct_field_expands_and_replays_with_scalar_reads() {
        let c = "struct pair { int32 low; int32 high; }; void bump(struct pair* pair) { pair->low = pair->low + 1; }";
        let source = r#"
            predicate ordered_pair(pair: struct pair*) { 0 <= pair->low and pair->low <= pair->high }
            verifying "bump.c";
            void bump(struct pair* pair) {
                requires ordered_pair(pair);
                requires pair->low < pair->high;
                owns *pair;
                ensures ordered_pair(pair);
            } by { reveal(ordered_pair(pair)); step_until(function.exit); close(); }
        "#;
        let expanded = crate::surface::expand_c_claim_source(
            source,
            &[("bump.c", c)],
            "bump",
            crate::surface::ContractProofClaim::Grouped,
        )
        .unwrap_or_else(|error| panic!("{}", error.message()));
        without_implicit_solve(|| verify_c_sources(&expanded, &[("bump.c", c)]))
            .unwrap_or_else(|error| panic!("{}\n{expanded}", error.message()));
    }
}

#[cfg(test)]
mod bounded_cast_tests {
    #[cfg(not(feature = "fast-gate"))]
    use crate::surface::{
        expand_c_claim_source_by_label, verify_c_sources, without_implicit_solve,
    };

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: bounded cast expansion and strict replay matrix"]
    fn bounded_cast_identities_expand_as_explicit_range_proofs() {
        for (ty, lower, upper, identity) in [
            (
                "int32",
                "1 <= to_integer(x)",
                "to_integer(x) <= 100",
                "to_integer(x as uint32) == to_integer(x)",
            ),
            (
                "uint64",
                "1u64 <= x",
                "x <= 100u64",
                "to_integer(x) == to_integer(x as uint32)",
            ),
            (
                "int64",
                "-100 <= to_integer(x)",
                "to_integer(x) <= 100",
                "to_integer(x as int8) == to_integer(x)",
            ),
            (
                "uint32",
                "0 <= to_integer(x)",
                "to_integer(x) <= 4294967295",
                "to_integer(x as uint64) == to_integer(x)",
            ),
        ] {
            for tactic in [format!("deduce({lower}, {upper});"), "close();".into()] {
                let source = format!(
                    "theorem cast_identity(x: {ty}) {{ requires {lower}; requires {upper}; ensures {identity} by {{ {tactic} }} }}"
                );
                let expanded = expand_c_claim_source_by_label(
                    &source,
                    &[],
                    &crate::surface::claim_labels::claim(&source, &[], "ensures"),
                )
                .unwrap_or_else(|error| panic!("{}\n{source}", error.message()));
                assert!(expanded.contains("close()"), "{expanded}");
                assert!(!expanded.contains("normalize("), "{expanded}");
                assert!(!expanded.contains("solve("), "{expanded}");
                without_implicit_solve(|| verify_c_sources(&expanded, &[]))
                    .unwrap_or_else(|error| panic!("{}\n{expanded}", error.message()));
            }
        }

        for source in [
            "theorem omitted(x: int64) { requires 1 <= to_integer(x); requires to_integer(x) <= 100; ensures to_integer(x as uint32) == to_integer(x) by { deduce(to_integer(x) <= 100); } }",
            "theorem wraps(x: uint64) { requires 0u64 <= x; requires x <= 4294967296u64; ensures to_integer(x as uint32) == to_integer(x) by { deduce(0u64 <= x, x <= 4294967296u64); } }",
        ] {
            crate::surface::parse(source).expect("bounded cast refusal should parse");
            assert!(verify_c_sources(source, &[]).is_err(), "{source}");
        }
    }
}
