//! Explicit multiplication order from the stated order and factor sign.
use super::*;
use crate::kernel::IntegerComparisonOperator as Op;

impl<'a> crate::kernel::search::ProofSearch<Proof<'a>> {
    pub(in crate::surface::proof) fn try_multiply_order_using(
        input: &Proof<'a>,
        premises: &[crate::surface::proof::smart_closures::CitedPremise],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_multiply_order_using");
        use crate::kernel::{IntegerNode, KernelIntegerOperator as IntOp, SharedIntegerTerm};
        let is_product = |term: &SharedIntegerTerm| {
            matches!(term.node(), IntegerNode::Binary(IntOp::Multiply, ..))
        };
        let Some((Op::LessEqual | Op::GreaterEqual, [gl, gr], _)) = input
            .goal()
            .and_then(Proposition::written_integer_comparison)
        else {
            return Ok(None);
        };
        if !is_product(&gl) && !is_product(&gr) {
            return Ok(None);
        }
        let Some(surface) = input
            .surface_goal()
            .and_then(integer_composition::canonical_surface)
        else {
            return Ok(None);
        };
        let Some((_, ComparisonOperator::LessEqual, _)) = integer_surface_ordered_parts(&surface)
        else {
            return Ok(None);
        };
        let goal = input.lower_integer_surface_proposition(&surface, "multiplication order")?;
        let Some((crate::kernel::IntegerComparisonOperator::LessEqual, [left, right], true)) =
            &goal.written_integer_comparison()
        else {
            return Ok(None);
        };
        if !is_product(left) && !is_product(right) {
            return Ok(None);
        }
        let mut orders = Vec::new();
        for source in premises.iter().map(|premise| &premise.spelling) {
            let Some(canonical) = integer_composition::canonical_surface(source) else {
                continue;
            };
            let Some((a, ComparisonOperator::LessEqual, b)) =
                integer_surface_ordered_parts(&canonical)
            else {
                continue;
            };
            let kernel =
                input.lower_integer_surface_proposition(&canonical, "multiplication premise")?;
            let readings = if kernel.machine_comparison_kind().is_some() {
                crate::kernel::machine_integer::comparison::integer_readings_with_promotions(
                    &kernel,
                )
            } else {
                vec![kernel]
            };
            for kernel in readings {
                if let Some((Op::LessEqual, [x, y], true)) = kernel.written_integer_comparison() {
                    orders.push((source, a.clone(), b.clone(), x, y));
                }
            }
        }
        for (sign, sa, sb, x, y) in &orders {
            let (factor, written, negative) = if x.as_constant().is_some_and(Zero::is_zero) {
                (y, sb, false)
            } else if y.as_constant().is_some_and(Zero::is_zero) {
                (x, sa, true)
            } else {
                continue;
            };
            for (order, a, b, ka, kb) in &orders {
                check_verification_deadline()?;
                let (first, second) = if negative { (kb, ka) } else { (ka, kb) };
                let product = SharedIntegerTerm::multiply;
                let l = product(first, factor);
                let r = product(second, factor);
                if (left != &l && left != &product(factor, first))
                    || (right != &r && right != &product(factor, second))
                {
                    continue;
                }
                let mut proof = input.clone();
                for (source, actual, canonical) in [
                    (if negative { b } else { a }, left, &l),
                    (if negative { a } else { b }, right, &r),
                ] {
                    if actual == canonical {
                        continue;
                    }
                    let equality = SyntaxProposition::Comparison {
                        left: SyntaxTerm::Multiply(
                            Box::new(source.clone()),
                            Box::new(written.clone()),
                        ),
                        operator: ComparisonOperator::Equal,
                        right: SyntaxTerm::Multiply(
                            Box::new(written.clone()),
                            Box::new(source.clone()),
                        ),
                    };
                    let scope = proof.driver().open_have(equality)?;
                    let closed =
                        scope
                            .driver()
                            .apply_step_then_close(ProofStep::ApplyPlannedTheorem {
                                application: TheoremApplication {
                                    name: "click::integer::multiply_commutative".into(),
                                    arguments: vec![source.clone(), written.clone()],
                                },
                                premises: vec![],
                            })?;
                    proof = closed.join()?;
                }
                let proof = proof.driver().apply_step(ProofStep::ApplyPlannedTheorem {
                    application: TheoremApplication {
                        name: format!(
                            "click::integer::multiply_order_{}",
                            if negative {
                                "nonpositive"
                            } else {
                                "nonnegative"
                            }
                        ),
                        arguments: vec![a.clone(), b.clone(), written.clone()],
                    },
                    premises: vec![(*order).clone(), (*sign).clone()],
                })?;
                return Ok(Some(if proof.focused_discharged() {
                    proof
                } else {
                    proof.driver().apply_step(ProofStep::CloseByFact)?
                }));
            }
        }
        Ok(None)
    }
}
