//! Smart closure search and linear script interpretation.
mod address_words;
mod float_intervals;
mod integer_algebra;
mod integer_composition;
mod pointer_offsets;
mod quotient_shifts;
mod signed_intervals;
mod signed_order;
mod specialized;
use crate::kernel::binary_term;
use crate::kernel::constant_u32;
use crate::kernel::{MachineCastSpelling, StoredConditionTerm};
use crate::surface::planning::solve::{SolveEvidence, plan_solve_certificate};

use super::selected_arithmetic::RewriteClosers;
use super::*;
use crate::kernel::proof::arithmetic_special::signed_definedness_operands;
use crate::kernel::proof::integer_arithmetic::{
    IntegerAffineClaim, IntegerAffineRelation, IntegerArithmeticNode, IntegerArithmeticPlan,
    integer_affine_claim,
};
use crate::kernel::proof::signed_arithmetic::{
    SignedArithmeticClaim, SignedArithmeticComparison, SignedArithmeticNode,
    SignedArithmeticRelation,
};
use crate::kernel::proof::{
    PropositionIdentityKey, proposition_identity_key, propositions_are_alpha_equal,
};
use crate::kernel::{CompareRelation, OverflowOperation};
use crate::kernel::{MachineBinaryOp, MachineIntegerType};
use crate::surface::checking::{ArithmeticEngine, ArithmeticPlan, plan_arithmetic};
use crate::surface::checking::{IntegerRefutation, machine_observations, refute_integer_goal};
use num_bigint::BigInt;
use num_traits::{One, Signed, ToPrimitive, Zero};
use proof_object::{collect_surface_conjunct_leaves, frontier_premise_anchor};

const MAX_SOLVE_SOURCE_PREMISES: usize = 64;

/// Lowered declared bundle-member surfaces cached across one bundle closure
/// pass so binary conjunction descent does not re-lower every invariant at
/// every node.
pub(in crate::surface::proof) struct BundleWrittenForms {
    includes_ranking: bool,
    surfaces: Vec<SyntaxProposition>,
    lowered: Vec<WrittenBundleForm>,
}

struct WrittenBundleForm {
    index: usize,
    lowered: Proposition,
    guards: usize,
    key: Option<PropositionIdentityKey>,
}

impl BundleWrittenForms {
    pub(in crate::surface::proof) fn contains_implication_member(
        &self,
        goal: &Proposition,
    ) -> bool {
        let mut depth = 0usize;
        let mut current = goal;
        while let Proposition::Implies(_, body) = current {
            depth += 1;
            current = body;
        }
        if depth == 0 || !self.lowered.iter().any(|form| form.guards == depth) {
            return false;
        }
        let goal_key = proposition_identity_key(goal);
        self.lowered
            .iter()
            .filter(|form| form.guards == depth)
            .any(|form| match (&form.key, &goal_key) {
                (Some(form_key), Some(goal_key)) if form_key != goal_key => false,
                _ => propositions_are_alpha_equal(&form.lowered, goal),
            })
    }
}

/// Constant bounds on the goal's own variables, without relational bounds
/// such as earlier postconditions that also mention those variables.
fn indexed_constant_arithmetic_premises(
    assumptions: &PureFactContext,
    goal: &Proposition,
) -> Vec<Proposition> {
    let canonical = crate::kernel::canonical_condition_fact(goal);
    let mut selected = BTreeSet::new();
    for variable in crate::kernel::proposition_variables(&canonical) {
        let root = crate::kernel::KernelTerm::variable(
            crate::kernel::KernelType::Program(MachineIntegerType::Int32.program_type()),
            variable,
        );
        selected.extend(assumptions.signed_constant_bound_facts(
            crate::kernel::SignedDefinedWidth::Int32,
            crate::kernel::MachineOperandView::Shared(&root),
        ));
    }
    selected.into_iter().collect()
}

/// Equality of mathematical observations requires equality modulo the word
/// width, even if an operation wraps. This is only a search refusal hint;
/// it creates neither a kernel equality nor a definedness fact.
fn incompatible_machine_offsets(
    left: &crate::kernel::SharedIntegerTerm,
    right: &crate::kernel::SharedIntegerTerm,
) -> bool {
    use crate::kernel::{IntegerNode, IntegerTerm, KernelIntegerOperator as Op, SharedIntegerTerm};
    fn offset(term: &SharedIntegerTerm) -> Option<(MachineIntegerType, OldMachineTerm, BigInt)> {
        match term.node() {
            IntegerNode::Binary(op @ (Op::Add | Op::Subtract), base, delta)
                if delta.as_constant().is_some() =>
            {
                let (format, base, value) = offset(&base)?;
                let delta = delta.as_constant()?;
                Some((
                    format,
                    base,
                    if op == Op::Subtract {
                        value - delta
                    } else {
                        value + delta
                    },
                ))
            }
            IntegerNode::Binary(Op::Add, delta, base) if delta.as_constant().is_some() => {
                let (format, base, value) = offset(&base)?;
                Some((format, base, value + delta.as_constant()?))
            }
            IntegerNode::Machine(machine) => {
                let format = machine.ty();
                let mut base = machine.value();
                let mut delta = BigInt::zero();
                while let OldMachineTerm::RetainedBinary {
                    format: operation_format,
                    op,
                    left,
                    right,
                } = base
                {
                    if *operation_format != format
                        || !matches!(op, MachineBinaryOp::Add | MachineBinaryOp::Subtract)
                    {
                        break;
                    }
                    let Some(value) = IntegerTerm::from_machine(format, right.as_ref().clone())
                        .and_then(|term| term.as_const().cloned())
                    else {
                        break;
                    };
                    delta += if *op == MachineBinaryOp::Subtract {
                        -value
                    } else {
                        value
                    };
                    base = left;
                }
                Some((format, base.clone(), delta))
            }
            _ => None,
        }
    }
    let (Some((a_format, a_base, a_delta)), Some((b_format, b_base, b_delta))) =
        (offset(left), offset(right))
    else {
        return false;
    };
    a_format == b_format
        && a_base == b_base
        && !((a_delta - b_delta) % (BigInt::one() << a_format.format().bits())).is_zero()
}

fn is_reflexive_pointer_equality(mut proposition: &Proposition) -> bool {
    let mut positive = true;
    while let Proposition::Not(inner) = proposition {
        proposition = inner;
        positive = !positive;
    }
    matches!(proposition, Proposition::ConditionIs(condition, value)
        if *value == positive && condition.is_reflexive_pointer_equality())
}

fn collect_signed_surface_terms<'a>(expression: &'a SyntaxTerm, terms: &mut Vec<&'a SyntaxTerm>) {
    let mut pending = vec![expression];
    while let Some(expression) = pending.pop() {
        terms.push(expression);
        match expression {
            SyntaxTerm::IntegerContext(value) => pending.push(value),

            SyntaxTerm::Proposition(proposition) => {
                collect_signed_surface_proposition_terms(proposition, terms)
            }
            SyntaxTerm::Resource(_) => {}
            SyntaxTerm::Lambda { .. } => {}
            SyntaxTerm::Apply {
                function,
                arguments,
            } => {
                pending.push(function);
                pending.extend(arguments);
            }

            SyntaxTerm::CUnary { operand: inner, .. }
            | SyntaxTerm::MemoryLoad { pointer: inner, .. }
            | SyntaxTerm::Negate(inner)
            | SyntaxTerm::Old(inner)
            | SyntaxTerm::Exact(inner)
            | SyntaxTerm::At {
                expression: inner, ..
            }
            | SyntaxTerm::BitwiseNot(inner) => pending.push(inner),
            SyntaxTerm::Add(left, right)
            | SyntaxTerm::Subtract(left, right)
            | SyntaxTerm::Multiply(left, right)
            | SyntaxTerm::Divide(left, right)
            | SyntaxTerm::Remainder(left, right)
            | SyntaxTerm::ShiftLeft(left, right)
            | SyntaxTerm::RustShiftLeft(left, right)
            | SyntaxTerm::ShiftRight(left, right)
            | SyntaxTerm::RustShiftRight(left, right)
            | SyntaxTerm::BitwiseAnd(left, right)
            | SyntaxTerm::BitwiseOr(left, right)
            | SyntaxTerm::BitwiseXor(left, right)
            | SyntaxTerm::SequenceConcat(left, right)
            | SyntaxTerm::Index(left, right) => {
                pending.push(right);
                pending.push(left);
            }
            SyntaxTerm::AlgebraicConstructor { arguments, .. }
            | SyntaxTerm::Call { arguments, .. }
            | SyntaxTerm::SequenceLiteral(arguments) => {
                for argument in arguments {
                    pending.push(argument);
                }
            }
            SyntaxTerm::MethodCall {
                receiver,
                arguments,
                ..
            } => {
                pending.push(receiver);
                for argument in arguments {
                    pending.push(argument);
                }
            }
            SyntaxTerm::Field { base, .. } | SyntaxTerm::ArrayIndex { base, .. } => {
                pending.push(base)
            }
            SyntaxTerm::If {
                condition,
                then_branch,
                else_branch,
            } => {
                pending.push(then_branch);
                pending.push(else_branch);
                collect_signed_surface_proposition_terms(condition, terms);
            }
            SyntaxTerm::RangeFold {
                start,
                end,
                initial,
                body,
                ..
            } => {
                pending.push(body);
                pending.push(initial);
                pending.push(end);
                pending.push(start);
            }
            SyntaxTerm::Let { value, body, .. } => {
                pending.push(body);
                pending.push(value);
            }
            SyntaxTerm::AlgebraicMatch { scrutinee, arms } => {
                pending.push(scrutinee);
                for arm in arms {
                    pending.push(&arm.body);
                }
            }
            SyntaxTerm::QualifiedC { .. }
            | SyntaxTerm::ResourceField(_)
            | SyntaxTerm::AlgebraicVariable { .. }
            | SyntaxTerm::Binding(_)
            | SyntaxTerm::ProgramExpression(_)
            | SyntaxTerm::ProgramBinding(_)
            | SyntaxTerm::RegionResult(_)
            | SyntaxTerm::RegionAllocation(_)
            | SyntaxTerm::RegionParameter { .. }
            | SyntaxTerm::ResourceCount(_)
            | SyntaxTerm::ResourceWildcard
            | SyntaxTerm::IntegerLiteral(_) => {}
        }
    }
}

// Arithmetic combinations may mix states. Put each selector on its
// operands so generated comparisons keep those states when combined.
fn surface_comparison_with_anchored_operands(proposition: &SyntaxProposition) -> SyntaxProposition {
    let mut inner = proposition;
    let mut selectors = Vec::new();
    let mut negated = false;
    loop {
        match inner {
            SyntaxProposition::At {
                selector,
                proposition,
            } => {
                selectors.push(selector);
                inner = proposition;
            }
            SyntaxProposition::Not(proposition) => {
                negated = !negated;
                inner = proposition;
            }
            _ => break,
        }
    }
    let SyntaxProposition::Comparison {
        left,
        operator,
        right,
    } = inner
    else {
        return proposition.clone();
    };
    let operator = if negated {
        match operator {
            ComparisonOperator::LessEqual => ComparisonOperator::GreaterThan,
            ComparisonOperator::LessThan => ComparisonOperator::GreaterEqual,
            ComparisonOperator::GreaterEqual => ComparisonOperator::LessThan,
            ComparisonOperator::GreaterThan => ComparisonOperator::LessEqual,
            ComparisonOperator::Equal => ComparisonOperator::NotEqual,
            ComparisonOperator::NotEqual => ComparisonOperator::Equal,
            ComparisonOperator::In => return proposition.clone(),
        }
    } else {
        *operator
    };
    let anchor = |expression: &SyntaxTerm| {
        selectors
            .iter()
            .rev()
            .fold(expression.clone(), |expression, selector| SyntaxTerm::At {
                selector: (*selector).clone(),
                expression: Box::new(expression),
            })
    };
    SyntaxProposition::Comparison {
        left: anchor(left),
        operator,
        right: anchor(right),
    }
}

fn collect_signed_surface_proposition_terms<'a>(
    proposition: &'a SyntaxProposition,
    terms: &mut Vec<&'a SyntaxTerm>,
) {
    let mut pending = vec![proposition];
    while let Some(proposition) = pending.pop() {
        match proposition {
            SyntaxProposition::Value(expression) => collect_signed_surface_terms(expression, terms),
            SyntaxProposition::Comparison { left, right, .. } => {
                collect_signed_surface_terms(left, terms);
                collect_signed_surface_terms(right, terms);
            }
            SyntaxProposition::Defined { expression }
            | SyntaxProposition::IsA {
                pointer: expression,
                ..
            }
            | SyntaxProposition::FloatClassification { expression, .. } => {
                collect_signed_surface_terms(expression, terms)
            }
            SyntaxProposition::At { proposition, .. }
            | SyntaxProposition::Not(proposition)
            | SyntaxProposition::ForAll {
                body: proposition, ..
            }
            | SyntaxProposition::Exists {
                body: proposition, ..
            } => pending.push(proposition),
            SyntaxProposition::And(left, right)
            | SyntaxProposition::Or(left, right)
            | SyntaxProposition::Implies(left, right) => {
                pending.push(right);
                pending.push(left);
            }
            SyntaxProposition::RangeAll {
                start, end, body, ..
            }
            | SyntaxProposition::RangeAny {
                start, end, body, ..
            } => {
                collect_signed_surface_terms(start, terms);
                collect_signed_surface_terms(end, terms);
                pending.push(body);
            }
            SyntaxProposition::Separate { .. }
            | SyntaxProposition::ResourceViewable { .. }
            | SyntaxProposition::Contains { .. }
            | SyntaxProposition::Loadable { .. }
            | SyntaxProposition::PredicateCall { .. } => {}
        }
    }
}

/// The spelling of a certificate's `int32` atom by a source expression that
/// names it. An 8- or 16-bit value's atom is its `int32` widening, so an
/// expression of the narrow value is spelled with its explicit cast,
/// `(x as int32)`: arithmetic over the narrow expression itself would
/// re-lower at its own width, not as the certificate's `int32` arithmetic.
/// An expression that already is a cast to `int32` is kept.
fn int32_widening_spelling(
    term: &crate::kernel::OldMachineTerm,
    candidate: SyntaxTerm,
) -> SyntaxTerm {
    let widening = matches!(
        crate::kernel::MachineOperandView::from(term).cast(),
        Some((MachineCastSpelling::Generic, source, crate::kernel::MachineIntegerType::Int32, _))
            if source.format().bits() < 32
    );
    let already_cast = matches!(
        &candidate,
        SyntaxTerm::CUnary {
            op: CUnaryOp::Cast(CastShape {
                target_type: crate::kernel::ProgramType::Int32,
                ..
            }),
            ..
        }
    );
    if !widening || already_cast {
        return candidate;
    }
    SyntaxTerm::CUnary {
        operand: Box::new(candidate),
        op: CUnaryOp::Cast(CastShape::new(
            crate::kernel::ProgramType::Int32,
            crate::kernel::IntegerCastMode::CConversion,
        )),
    }
}

/// Whether a written operand is an exact observation, `to_integer(x)`, or
/// Integer arithmetic over one: its value is the Integer the observation
/// reads, not a machine value.
pub(in crate::surface::proof) fn observes_exact_value(operand: &SyntaxTerm) -> bool {
    match operand {
        SyntaxTerm::Call { name, .. } => name == "to_integer",
        SyntaxTerm::Add(left, right)
        | SyntaxTerm::Subtract(left, right)
        | SyntaxTerm::Multiply(left, right) => {
            observes_exact_value(left) || observes_exact_value(right)
        }
        SyntaxTerm::Negate(inner)
        | SyntaxTerm::Old(inner)
        | SyntaxTerm::At {
            expression: inner, ..
        } => observes_exact_value(inner),
        _ => false,
    }
}

/// The Integer spelling of a premise whose kernel form is a native
/// comparison: `a < b` as `to_integer(a) < to_integer(b)`. A comparison of
/// exact observations is that native comparison, so the spelling lowers to
/// the same fact, and the Integer nodes built from it combine Integer
/// operands rather than wrapping machine arithmetic. Any other premise keeps
/// its written spelling.
/// [`observed_native_surface_comparison`] for a step this proof prints: only
/// a comparison with arithmetic is respelled, since that is the one a reader
/// with Integer arithmetic would read differently. `x >= 0` reads the same
/// either way and keeps its spelling.
pub(super) fn observed_native_arithmetic(
    kernel: &Proposition,
    written: &SyntaxProposition,
) -> SyntaxProposition {
    fn arithmetic(expression: &SyntaxTerm) -> bool {
        match expression {
            SyntaxTerm::Add(..) | SyntaxTerm::Subtract(..) | SyntaxTerm::Multiply(..) => true,
            SyntaxTerm::Negate(inner) => !matches!(inner.as_ref(), SyntaxTerm::IntegerLiteral(_)),
            SyntaxTerm::Old(inner)
            | SyntaxTerm::At {
                expression: inner, ..
            } => arithmetic(inner),
            _ => false,
        }
    }
    let comparison = match written {
        SyntaxProposition::Not(inner) => inner.as_ref(),
        other => other,
    };
    match comparison {
        SyntaxProposition::Comparison { left, right, .. }
            if (arithmetic(left) || arithmetic(right))
                && !observes_exact_value(left)
                && !observes_exact_value(right) =>
        {
            observed_native_surface_comparison(kernel, written)
        }
        _ => written.clone(),
    }
}

pub(super) fn observed_native_surface_comparison(
    kernel: &Proposition,
    written: &SyntaxProposition,
) -> SyntaxProposition {
    // Expose a literal proposition lambda's comparison while retaining its
    // typed argument bindings on each operand. This is the same beta
    // reduction ordinary proposition lowering performs.
    fn comparison_value(expression: &SyntaxTerm) -> Option<SyntaxProposition> {
        let expression = lambdas::reduce_head_fully(expression).ok()?;
        match expression.as_ref() {
            SyntaxTerm::Proposition(proposition) => Some(proposition.as_ref().clone()),
            SyntaxTerm::Let {
                name,
                click_type,
                value,
                body,
            } => {
                let SyntaxProposition::Comparison {
                    left,
                    operator,
                    right,
                } = comparison_value(body)?
                else {
                    return None;
                };
                let bind = |body| SyntaxTerm::Let {
                    name: name.clone(),
                    click_type: click_type.clone(),
                    value: value.clone(),
                    body: Box::new(body),
                };
                Some(SyntaxProposition::Comparison {
                    left: bind(left),
                    operator,
                    right: bind(right),
                })
            }
            _ => None,
        }
    }
    let exposed;
    let written = if let SyntaxProposition::Value(expression) = written {
        exposed = comparison_value(expression);
        exposed.as_ref().unwrap_or(written)
    } else {
        written
    };
    let negated;
    let kernel = match kernel {
        Proposition::Not(inner) => match inner.as_ref() {
            Proposition::ConditionIs(condition, value) => {
                negated = Proposition::condition_is(condition.clone(), !value);
                &negated
            }
            _ => kernel,
        },
        _ => kernel,
    };
    // The kernel form is a native comparison with an Integer reading (a
    // promoted comparison of widenings among them), or that Integer reading
    // itself, spelled by the native fact it reads. A 128-bit comparison is
    // held in its Integer reading, so the native fact written `a < b` is
    // that reading too.
    if crate::kernel::machine_integer::comparison::integer_readings_with_promotions(kernel)
        .is_empty()
        && !matches!(kernel, Proposition::ConditionIs(condition, _)
            if crate::kernel::machine_integer::comparison::structural_boolean_comparison_view(condition.producer_view()).is_some())
        && !crate::kernel::machine_integer::comparison::reads_wide_integer_observations(kernel)
    {
        return written.clone();
    }
    // A native comparison promotes byte and short operands to int32.
    // Preserve that carrier when its sides become Integer observations;
    // observing the original narrow source instead changes the certificate.
    let native_int32 = matches!(kernel, Proposition::ConditionIs(condition, _)
        if crate::kernel::machine_integer::comparison::structural_boolean_comparison_view(condition.producer_view())
            .is_some_and(|view| view.format == MachineIntegerType::Int32));
    // An operand already written as an Integer (an unsuffixed literal, an
    // observation, or arithmetic over one) keeps its spelling.
    // A literal inside machine arithmetic, the `1` of `value + 1`, is typed
    // by that arithmetic; only an observation makes it Integer arithmetic.
    fn written_integer(operand: &SyntaxTerm) -> bool {
        match operand {
            SyntaxTerm::IntegerContext(_) => true,
            // An authored Integer let can supply the same sort context.
            // Observing it again would place an Integer inside a machine cast.
            SyntaxTerm::Let {
                name,
                click_type: Some(ClickType::Integer),
                body,
                ..
            } if matches!(body.as_ref(), SyntaxTerm::Binding(value) if value == name) => true,
            // A theorem's `let n: int32 = v + 1;` binds a machine value, but
            // a body written as an Integer, `to_integer(n)`, is the operand's
            // value. Observing the whole `let` again would place that Integer
            // inside a machine cast.
            SyntaxTerm::Let { body, .. } => written_integer(body),
            SyntaxTerm::IntegerLiteral(_) => true,
            SyntaxTerm::Negate(inner)
            | SyntaxTerm::Old(inner)
            | SyntaxTerm::At {
                expression: inner, ..
            } => written_integer(inner),
            _ => observes_exact_value(operand),
        }
    }
    // A read at a state is observed there, `at(s, to_integer(x))`, which
    // lowers to the same read as the fact; `to_integer(at(s, x))` reads `x`
    // anew.
    fn observe_operand(operand: &SyntaxTerm, native_int32: bool) -> SyntaxTerm {
        match operand {
            SyntaxTerm::At {
                selector,
                expression,
            } => SyntaxTerm::At {
                selector: selector.clone(),
                expression: Box::new(observe_operand(expression, native_int32)),
            },
            SyntaxTerm::Old(inner) => {
                SyntaxTerm::Old(Box::new(observe_operand(inner, native_int32)))
            }
            _ => SyntaxTerm::Call {
                name: "to_integer".to_string(),
                arguments: vec![if native_int32 {
                    native_int32_split_operand(operand.clone())
                } else {
                    written_literal_type(operand)
                }],
            },
        }
    }
    // A 64-bit equality is sign-agnostic: it files a literal operand at
    // `int64` and keeps the literal's written carrier, so the raised
    // comparison `x == 0u64` holds an `int64` value with a `uint64`
    // payload. As a native operand that filing lowers back to the fact; an
    // Integer observation reads the literal at the type it was written at.
    fn written_literal_type(operand: &SyntaxTerm) -> SyntaxTerm {
        if let SyntaxTerm::ProgramExpression(ProgramExpression::Value(value)) = operand
            && let Some(written) = value
                .root()
                .and_then(crate::kernel::KernelTerm::machine_literal_at_written_type)
        {
            return SyntaxTerm::ProgramExpression(ProgramExpression::value(
                crate::kernel::ExecutionValue::Shared(written),
            ));
        }
        operand.clone()
    }
    let observe = |operand: &SyntaxTerm| {
        if written_integer(operand) {
            operand.clone()
        } else {
            observe_operand(operand, native_int32)
        }
    };
    fn observed(
        written: &SyntaxProposition,
        observe: &dyn Fn(&SyntaxTerm) -> SyntaxTerm,
    ) -> SyntaxProposition {
        match written {
            SyntaxProposition::Comparison {
                left,
                operator,
                right,
            } => SyntaxProposition::Comparison {
                left: observe(left),
                operator: *operator,
                right: observe(right),
            },
            SyntaxProposition::Not(inner) => {
                SyntaxProposition::Not(Box::new(observed(inner, observe)))
            }
            SyntaxProposition::At {
                selector,
                proposition,
            } => SyntaxProposition::At {
                selector: selector.clone(),
                proposition: Box::new(observed(proposition, observe)),
            },
            other => other.clone(),
        }
    }
    observed(written, &observe)
}

/// The spelling `bounds` gives the node with this source, value, and
/// direction.
fn spelled_bound(
    bounds: &[SpelledBound],
    source: BoundSource,
    value: &crate::kernel::SharedIntegerTerm,
    upper: bool,
) -> Option<SyntaxProposition> {
    bounds
        .iter()
        .find(|(kind, observed, bound, _)| {
            *kind == source && observed.same_node(value) && *bound == upper
        })
        .map(|(.., surface)| surface.clone())
}

fn integer_surface_ordered_parts(
    proposition: &SyntaxProposition,
) -> Option<(SyntaxTerm, ComparisonOperator, SyntaxTerm)> {
    let SyntaxProposition::Comparison {
        left,
        operator,
        right,
    } = proposition
    else {
        return None;
    };
    match operator {
        ComparisonOperator::Equal | ComparisonOperator::LessEqual => {
            Some((left.clone(), *operator, right.clone()))
        }
        ComparisonOperator::GreaterEqual => {
            Some((right.clone(), ComparisonOperator::LessEqual, left.clone()))
        }
        ComparisonOperator::LessThan => Some((left.clone(), *operator, right.clone())),
        // `a > 0` is the ordered pair of `0 < a`, exactly as `a >= 0` is the
        // ordered pair of `0 <= a`.  Handing back the "greater" spelling's
        // sides unswapped paired the wrong sides of two addends, so the sum
        // of `a > 0` and `b >= 0` printed as `(a + 0) < (0 + b)` instead of
        // `(0 + 0) < (a + b)` and no longer lowered to the kernel's sum.
        ComparisonOperator::GreaterThan => {
            Some((right.clone(), ComparisonOperator::LessThan, left.clone()))
        }
        ComparisonOperator::NotEqual | ComparisonOperator::In => None,
    }
}

/// Over the integers `l < r` is `l + 1 <= r`, and the kernel's affine claim
/// for a strict bound already carries that `+ 1`. Spelling a scaled or
/// summed strict bound in that non-strict form keeps the written result
/// equal to the claim the kernel derives: `c * (l + 1) <= c * r`, not the
/// weaker `c * l < c * r`.
fn integer_surface_non_strict_parts(
    proposition: &SyntaxProposition,
) -> Option<(SyntaxTerm, ComparisonOperator, SyntaxTerm)> {
    let (left, operator, right) = integer_surface_ordered_parts(proposition)?;
    Some(if operator == ComparisonOperator::LessThan {
        (
            SyntaxTerm::Add(
                Box::new(left),
                Box::new(SyntaxTerm::IntegerLiteral("1".into())),
            ),
            ComparisonOperator::LessEqual,
            right,
        )
    } else {
        (left, operator, right)
    })
}

fn integer_plan_surface_scale(
    proposition: &SyntaxProposition,
    coefficient: &BigInt,
) -> Option<SyntaxProposition> {
    if coefficient.is_one() {
        return integer_surface_scale(proposition, coefficient);
    }
    let (left, operator, right) = integer_surface_non_strict_parts(proposition)?;
    integer_surface_scale(
        &SyntaxProposition::Comparison {
            left,
            operator,
            right,
        },
        coefficient,
    )
}

fn integer_plan_surface_add(
    left: &SyntaxProposition,
    right: &SyntaxProposition,
) -> Option<SyntaxProposition> {
    let strict = |proposition| {
        matches!(
            integer_surface_ordered_parts(proposition),
            Some((_, ComparisonOperator::LessThan, _))
        )
    };
    if !(strict(left) && strict(right)) {
        return integer_surface_add(left, right);
    }
    let non_strict = |proposition| {
        let (left, operator, right) = integer_surface_non_strict_parts(proposition)?;
        Some(SyntaxProposition::Comparison {
            left,
            operator,
            right,
        })
    };
    integer_surface_add(&non_strict(left)?, &non_strict(right)?)
}

fn integer_surface_scale(
    proposition: &SyntaxProposition,
    coefficient: &BigInt,
) -> Option<SyntaxProposition> {
    let (left, operator, right) = integer_surface_ordered_parts(proposition)?;
    if operator == ComparisonOperator::LessEqual && coefficient.is_negative() {
        return None;
    }
    let coefficient = surface_signed_integer_literal(coefficient);
    let multiply =
        |expression| SyntaxTerm::Multiply(Box::new(coefficient.clone()), Box::new(expression));
    Some(SyntaxProposition::Comparison {
        left: multiply(left),
        operator,
        right: multiply(right),
    })
}

/// Build a parseable source expression for a signed integer without relying
/// on a negative `IntegerLiteral` token.  In particular, `i32::MIN` must be
/// represented as `Negate(2147483648)`, since its magnitude is not an i32
/// literal even though the signed expression is valid.
fn surface_signed_integer_literal(value: &BigInt) -> SyntaxTerm {
    if value.is_negative() {
        SyntaxTerm::Negate(Box::new(SyntaxTerm::IntegerLiteral(
            value.abs().to_string(),
        )))
    } else {
        SyntaxTerm::IntegerLiteral(value.to_string())
    }
}

fn integer_surface_add(
    left: &SyntaxProposition,
    right: &SyntaxProposition,
) -> Option<SyntaxProposition> {
    // One strict addend carries the claim's `+ 1`, so `l1 + l2 < r1 + r2`
    // spells the sum. Two strict addends carry `+ 2`, which a single `<`
    // cannot spell; write both in their non-strict form instead.
    let (left_left, operator, left_right) = integer_surface_ordered_parts(left)?;
    let (right_left, right_operator, right_right) = integer_surface_ordered_parts(right)?;
    let operator = match (operator, right_operator) {
        (ComparisonOperator::LessEqual, ComparisonOperator::LessEqual) => {
            ComparisonOperator::LessEqual
        }
        // `integer_surface_ordered_parts` never hands back a "greater"
        // spelling, so a strict addend is always `LessThan` here.
        (ComparisonOperator::LessThan, _) | (_, ComparisonOperator::LessThan) => {
            ComparisonOperator::LessThan
        }
        _ if operator == right_operator => operator,
        _ => return None,
    };
    Some(SyntaxProposition::Comparison {
        left: SyntaxTerm::Add(Box::new(left_left), Box::new(right_left)),
        operator,
        right: SyntaxTerm::Add(Box::new(left_right), Box::new(right_right)),
    })
}

fn integer_surface_transitive(
    left: &SyntaxProposition,
    right: &SyntaxProposition,
) -> Option<SyntaxProposition> {
    let (left_start, left_operator, left_end) = integer_surface_ordered_parts(left)?;
    let (right_start, right_operator, right_end) = integer_surface_ordered_parts(right)?;
    let operator = if matches!(left_operator, ComparisonOperator::LessThan)
        || matches!(right_operator, ComparisonOperator::LessThan)
    {
        ComparisonOperator::LessThan
    } else if left_operator == ComparisonOperator::LessEqual
        && right_operator == ComparisonOperator::LessEqual
    {
        ComparisonOperator::LessEqual
    } else {
        return None;
    };
    let (start, end) = if left_end == right_start {
        (left_start, right_end)
    } else if right_end == left_start {
        (right_start, left_end)
    } else {
        return None;
    };
    Some(SyntaxProposition::Comparison {
        left: start,
        operator,
        right: end,
    })
}

/// Keep a normalized zero affine claim in a form that direct lowering does
/// not constant-fold to an equality.  `0 <= 0` is mathematically the same
/// claim, but some lowering paths canonicalize that literal proposition as
/// `0 == 0`, changing the signed relation carried by an Add node.  Reusing an
/// already lowered child expression gives `e <= e`, whose affine difference
/// is still exactly zero while preserving the non-strict relation.
///
/// The reused expression must not itself be a constant.  An addend such as
/// `parity >= 0` orders as `0 <= parity`, so taking its first operand printed
/// the very literal proposition this shape exists to avoid, and the Add node
/// the planner had already accepted failed to re-verify.  The two addends
/// cancel, so any one of their four operands names a value whose difference
/// with itself is zero; take the first that direct lowering will not fold.
fn integer_surface_zero_claim(
    left: &SyntaxProposition,
    right: &SyntaxProposition,
) -> Option<SyntaxProposition> {
    let (left_left, _, left_right) = integer_surface_ordered_parts(left)?;
    let (right_left, _, right_right) = integer_surface_ordered_parts(right)?;
    let witness = [left_left, left_right, right_left, right_right]
        .into_iter()
        .find(|expression| !surface_expression_is_constant(expression))?;
    Some(SyntaxProposition::Comparison {
        left: witness.clone(),
        operator: ComparisonOperator::LessEqual,
        right: witness,
    })
}

/// Whether direct lowering reads this expression as a literal constant.
///
/// A state does not change a literal's value, so `at(<point>, 0)` folds
/// exactly as a bare `0` does; look through one.  This is a syntactic test on
/// one already built expression, not a lowering.
fn surface_expression_is_constant(expression: &SyntaxTerm) -> bool {
    match expression {
        SyntaxTerm::IntegerLiteral(_) => true,
        SyntaxTerm::ProgramExpression(crate::kernel::ProgramExpression::Value(_)) => true,
        SyntaxTerm::Negate(inner) => surface_expression_is_constant(inner),
        SyntaxTerm::At { expression, .. } | SyntaxTerm::Old(expression) => {
            surface_expression_is_constant(expression)
        }
        _ => false,
    }
}

fn integer_surface_equality_to_less_equal(
    proposition: &SyntaxProposition,
    reverse: bool,
) -> Option<SyntaxProposition> {
    let (left, operator, right) = integer_surface_ordered_parts(proposition)?;
    if operator != ComparisonOperator::Equal {
        return None;
    }
    let (left, right) = if reverse {
        (right, left)
    } else {
        (left, right)
    };
    Some(SyntaxProposition::Comparison {
        left,
        operator: ComparisonOperator::LessEqual,
        right,
    })
}

fn integer_surface_equality_from_bounds(
    lower: &SyntaxProposition,
    upper: &SyntaxProposition,
) -> Option<SyntaxProposition> {
    let (lower_left, lower_operator, lower_right) = integer_surface_ordered_parts(lower)?;
    let (upper_left, upper_operator, upper_right) = integer_surface_ordered_parts(upper)?;
    if lower_operator != ComparisonOperator::LessEqual
        || upper_operator != ComparisonOperator::LessEqual
        || lower_left != upper_right
        || lower_right != upper_left
    {
        return None;
    }
    Some(SyntaxProposition::Comparison {
        left: lower_left,
        operator: ComparisonOperator::Equal,
        right: lower_right,
    })
}

/// `l <= r` sharpened by a disequality on the same two values is `l < r`.
///
/// The result is spelled from the bound's own sides. The disequality is not
/// compared syntactically: two spellings of one kernel term, such as a value
/// read at two states the body did not separate, are the same premise to
/// the checker, and the kernel node checks that the disequality names the
/// bound's affine form. Pairing the printed operands here discarded plans the
/// kernel had already accepted.
fn integer_surface_strict_from_disequal(bound: &SyntaxProposition) -> Option<SyntaxProposition> {
    let (left, operator, right) = integer_surface_ordered_parts(bound)?;
    if operator != ComparisonOperator::LessEqual {
        return None;
    }
    Some(SyntaxProposition::Comparison {
        left,
        operator: ComparisonOperator::LessThan,
        right,
    })
}

/// The connected facts an identity closure reads for operand spellings when
/// the goal and the cited facts spell none.
const MAX_SOLVER_SPELLING_FACTS: usize = 32;

/// The outcome of spelling a refutation for its source certificate.
/// Source spellings a selected-premise arithmetic closure resolved, by fact.
type SpellingCache = std::cell::RefCell<
    std::collections::BTreeMap<Proposition, Option<(Proposition, SyntaxProposition)>>,
>;

/// A premise cited by an arithmetic step: the checked fact the proof holds
/// and the spelling a certificate writes for it. A written `deduce(...)`
/// lowers its spelling once; a closer that holds the fact pairs it with its
/// spelling directly, and nothing lowers that spelling again.
#[derive(Clone, Debug)]
pub(in crate::surface::proof) struct CitedPremise {
    pub(in crate::surface::proof) kernel: Proposition,
    pub(in crate::surface::proof) spelling: SyntaxProposition,
}

/// A plan’s selected theorem premises: spellings, which the
/// application lowers where it is checked, or facts the caller already holds,
/// cited with their spellings and never lowered again.
#[derive(Clone, Copy)]
pub(in crate::surface::proof) enum SelectedTheoremPremises<'p> {
    Written(&'p [SyntaxProposition]),
    Cited(&'p [CitedPremise]),
}

impl<'a> Proof<'a> {
    /// Pair one premise spelling with the fact it lowers to here.
    pub(in crate::surface::proof) fn cite_premise(
        &self,
        spelling: SyntaxProposition,
        description: &str,
    ) -> Result<CitedPremise, ClickError> {
        Ok(CitedPremise {
            kernel: self.lower_cited_surface_proposition(&spelling, description)?,
            spelling,
        })
    }

    /// Pair written premises with the facts they lower to here.
    pub(in crate::surface::proof) fn cite_premises(
        &self,
        spellings: &[SyntaxProposition],
        description: &str,
    ) -> Result<Vec<CitedPremise>, ClickError> {
        spellings
            .iter()
            .map(|spelling| {
                Ok(CitedPremise {
                    kernel: self.lower_cited_surface_proposition(spelling, description)?,
                    spelling: spelling.clone(),
                })
            })
            .collect()
    }
}

impl CitedPremise {
    pub(in crate::surface::proof) fn pairs(
        kernels: Vec<Proposition>,
        spellings: Vec<SyntaxProposition>,
    ) -> Vec<Self> {
        kernels
            .into_iter()
            .zip(spellings)
            .map(|(kernel, spelling)| Self { kernel, spelling })
            .collect()
    }

    pub(in crate::surface::proof) fn spellings(premises: &[Self]) -> Vec<SyntaxProposition> {
        premises
            .iter()
            .map(|premise| premise.spelling.clone())
            .collect()
    }
}

/// A certificate node that cites no premise's spelling for its bound: a
/// machine value's type range, an operation's bound from its operand, or
/// the bound a cited disequality with a type endpoint gives.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in crate::surface::proof) enum BoundSource {
    TypeRange,
    Operation,
    Excluded(usize),
}

/// The written spelling of one such bound, for the node with this source,
/// value, and direction.
pub(in crate::surface::proof) type SpelledBound = (
    BoundSource,
    crate::kernel::SharedIntegerTerm,
    bool,
    SyntaxProposition,
);

enum Spelling {
    Spelled(Vec<(Proposition, SyntaxProposition)>, Vec<SpelledBound>),
    /// A native comparison read as an Integer one has no spelling.
    UnspelledReading(Proposition),
    /// A machine observation's type range has no spelling.
    UnspelledRange(crate::kernel::SharedIntegerTerm),
    /// An operation's or a disequality's bound has no spelling.
    UnspelledBound,
}

/// `written`, with `to_integer(a)` added for each written
/// `to_integer(a / b)`, `to_integer(a % b)`, and `to_integer(a >> b)`: the
/// operand an operation bound reads. One pass over `written`.
fn with_operation_operands(written: &[SyntaxTerm]) -> Vec<SyntaxTerm> {
    let mut extended = written.to_vec();
    for expression in written {
        let SyntaxTerm::Call { name, arguments } = expression else {
            continue;
        };
        let [argument] = arguments.as_slice() else {
            continue;
        };
        if name != "to_integer" {
            continue;
        }
        let operand = match argument {
            SyntaxTerm::Divide(operand, _)
            | SyntaxTerm::Remainder(operand, _)
            | SyntaxTerm::ShiftRight(operand, _)
            | SyntaxTerm::RustShiftRight(operand, _) => operand.as_ref().clone(),
            SyntaxTerm::ProgramExpression(
                ProgramExpression::Divide(operand, _)
                | ProgramExpression::Remainder(operand, _)
                | ProgramExpression::ShiftRight(operand, _)
                | ProgramExpression::RustShiftRight(operand, _),
            ) => SyntaxTerm::ProgramExpression(operand.as_ref().clone()),
            _ => continue,
        };
        let observed = SyntaxTerm::Call {
            name: "to_integer".into(),
            arguments: vec![operand],
        };
        if !extended.contains(&observed) {
            extended.push(observed);
        }
    }
    extended
}

/// The distinct `to_integer(...)` expressions written in `surfaces`.
fn written_integer_observations<'s>(
    surfaces: impl Iterator<Item = &'s SyntaxProposition>,
) -> Vec<SyntaxTerm> {
    written_integer_observations_with_entry(surfaces, true)
}

fn written_integer_observations_with_entry<'s>(
    surfaces: impl Iterator<Item = &'s SyntaxProposition>,
    include_entry: bool,
) -> Vec<SyntaxTerm> {
    let mut written: Vec<SyntaxTerm> = Vec::new();
    for surface in surfaces {
        // A native comparison such as `amount <= count(...)` spells the
        // Integer observations of its operands; one read at a state, as a
        // precondition `at(entry, 1u64 <= x)`, spells them at that state.
        let (selector, comparison) = match surface {
            SyntaxProposition::At {
                selector,
                proposition,
            } => (Some(selector), proposition.as_ref()),
            surface => (None, surface),
        };
        // A negated comparison names the same operands, including when
        // its retained kernel condition needs no separate native reading.
        let comparison = match comparison {
            SyntaxProposition::Not(inner)
                if matches!(inner.as_ref(), SyntaxProposition::Comparison { .. }) =>
            {
                inner.as_ref()
            }
            comparison => comparison,
        };
        if let SyntaxProposition::Comparison { left, right, .. } = comparison {
            for side in [left, right] {
                if matches!(side, SyntaxTerm::IntegerLiteral(_)) || observed_integer(side) {
                    continue;
                }
                let side = match selector {
                    Some(selector) => SyntaxTerm::At {
                        selector: selector.clone(),
                        expression: Box::new(side.clone()),
                    },
                    None => side.clone(),
                };
                // Preserve an observation's state selector. Observing an
                // already observed Integer again hides the native operand
                // from explicit definedness proofs.
                let observed = if integer_composition::observed_argument(&side).is_some() {
                    side
                } else if observes_exact_value(&side) {
                    continue;
                } else {
                    SyntaxTerm::Call {
                        name: "to_integer".into(),
                        arguments: vec![side],
                    }
                };
                if !written.contains(&observed) {
                    written.push(observed);
                }
            }
        }
        crate::surface::proof::fixed_state_proofs::conversion_conditions::walk_written_expressions_in_proposition(
            surface,
            &mut |expression| {
                if matches!(
                    expression,
                    SyntaxTerm::Call { name, arguments }
                        if name == "to_integer" && arguments.len() == 1
                ) && !written.contains(expression)
                {
                    written.push(expression.clone());
                }
            },
        );
    }
    // The observation of a written machine sum or difference spells its
    // operands too: `to_integer(n - k)` names `to_integer(n)` and
    // `to_integer(k)`, which an operation identity over it cites.
    fn operand_observations(expression: &SyntaxTerm, native: bool) -> Vec<SyntaxTerm> {
        match expression {
            SyntaxTerm::At {
                selector,
                expression,
            } => operand_observations(expression, native)
                .into_iter()
                .map(|expression| SyntaxTerm::At {
                    selector: selector.clone(),
                    expression: Box::new(expression),
                })
                .collect(),
            SyntaxTerm::Old(expression) => operand_observations(expression, native)
                .into_iter()
                .map(|expression| SyntaxTerm::Old(Box::new(expression)))
                .collect(),
            SyntaxTerm::Call { name, arguments }
                if !native && name == "to_integer" && arguments.len() == 1 =>
            {
                operand_observations(&arguments[0], true)
            }
            expression if native => {
                let operands = match expression {
                    SyntaxTerm::Add(left, right) | SyntaxTerm::Subtract(left, right) => {
                        vec![left.as_ref().clone(), right.as_ref().clone()]
                    }
                    SyntaxTerm::CUnary {
                        operand,
                        op: CUnaryOp::Cast(CastShape { .. }),
                    } => vec![operand.as_ref().clone()],
                    SyntaxTerm::ProgramExpression(ProgramExpression::Cast {
                        expression, ..
                    }) => vec![SyntaxTerm::ProgramExpression(expression.as_ref().clone())],
                    _ => Vec::new(),
                };
                operands
                    .into_iter()
                    .map(|operand| SyntaxTerm::Call {
                        name: "to_integer".into(),
                        arguments: vec![operand],
                    })
                    .collect()
            }
            _ => Vec::new(),
        }
    }
    let mut index = 0;
    while index < written.len() {
        // A scoped operation's operands are read at the same program point.
        for observed in operand_observations(&written[index], false) {
            if !written.contains(&observed) {
                written.push(observed);
            }
        }
        index += 1;
    }
    if !include_entry {
        return written;
    }
    // A value the proof has since replaced, such as a population count
    // before a consumption, is often spelled only at function entry.
    let entry: Vec<SyntaxTerm> = written
        .iter()
        .filter_map(|expression| {
            let SyntaxTerm::Call { arguments, .. } = expression else {
                return None;
            };
            let mut retained_state = false;
            crate::surface::proof::fixed_state_proofs::conversion_conditions::walk_written_expressions(
                &arguments[0],
                &mut |inner| {
                    retained_state |= matches!(
                        inner,
                        SyntaxTerm::Old(_) | SyntaxTerm::At { .. }
                    );
                },
            );
            (!retained_state).then(|| SyntaxTerm::Call {
                name: "to_integer".into(),
                arguments: vec![SyntaxTerm::Old(Box::new(arguments[0].clone()))],
            })
        })
        .collect();
    for expression in entry {
        if !written.contains(&expression) {
            written.push(expression);
        }
    }
    written
}

/// The Integer readings of a native fact: a native comparison read as an
/// Integer one (`1u32 <= x` as `1 <= to_integer(x)`), and a signed
/// definedness fact read as the two bounds of its exact result
/// (`defined(a + b)` as `to_integer(a) + to_integer(b) <= 2147483647` and
/// `>= -2147483648`).
fn integer_readings_of_native_fact(premise: &Proposition) -> Vec<Proposition> {
    let mut readings =
        crate::kernel::machine_integer::comparison::integer_observations_of_native_comparison(
            premise,
        );
    readings.extend(
        crate::kernel::machine_integer::definedness::integer_bounds_of_definedness(premise),
    );
    readings
}

/// Append each distinct Integer reading and retain the native premise that
/// supplied it, so spelling the certificate can cite that premise directly.
fn with_native_comparisons_as_integer(
    premises: &[Proposition],
) -> (Vec<Proposition>, BTreeMap<Proposition, Proposition>) {
    let mut extended = premises.to_vec();
    let mut sources = BTreeMap::new();
    for premise in premises {
        for lifted in integer_readings_of_native_fact(premise) {
            if !extended.contains(&lifted) {
                sources.insert(lifted.clone(), premise.clone());
                extended.push(lifted);
            }
        }
    }
    (extended, sources)
}

/// An observed machine `+`, `-` or `*`, integral cast or Integer-to-machine
/// conversion, its exact Integer value, and the identity equating them. A
/// cast's value is its operand's observation; a conversion `to_T(z)`'s is
/// `z`.
type OperationIdentity = (
    crate::kernel::SharedIntegerTerm,
    crate::kernel::SharedIntegerTerm,
    Proposition,
);

/// The identities `to_integer(a op b) == to_integer(a) op to_integer(b)` of
/// the machine `+`, `-` and `*` among `observations`, and `to_integer((T)x) ==
/// to_integer(x)` of their integral casts. An operand of an observed
/// operation may itself be one, as `available - amount` in `used +
/// (available - amount)`; each identity's operands are observed in turn,
/// once each, so the work follows the operations written, and an operand's
/// identity comes after its operation's. A cast whose operand has two
/// readings (a 64-to-32-bit word narrowing) takes the one observed.
fn operation_identities(
    observations: Vec<crate::kernel::SharedMachineIntegerTerm>,
) -> Vec<OperationIdentity> {
    use crate::kernel::machine_integer::conversion::{
        cast_operands, narrow_widening, widened_narrow_word,
    };
    use crate::kernel::machine_integer::identity::mathematical;
    let observations = observations
        .into_iter()
        .map(crate::kernel::IntegerTerm::Machine)
        .collect::<Vec<_>>();
    let observed_ids = observations
        .iter()
        .cloned()
        .collect::<std::collections::HashSet<_>>();
    // The narrow observations by word, so a wider observation of the same
    // word finds the value it widens by one lookup.
    let mut narrow_by_word =
        std::collections::HashMap::<crate::kernel::SharedMachineIntegerTerm, Vec<_>>::new();
    for observation in &observations {
        if let crate::kernel::IntegerTerm::Machine(machine) = observation
            && machine.ty().format().bits() < 32
        {
            narrow_by_word
                .entry(
                    machine
                        .operand_view()
                        .retain(crate::kernel::MachineIntegerType::Int32),
                )
                .or_default()
                .push(observation.clone());
        }
    }
    let mut identities = Vec::new();
    let mut pending = observations;
    let mut seen = std::collections::HashSet::new();
    while let Some(observed) = pending.pop() {
        if !seen.insert(observed.clone()) {
            continue;
        }
        let value = match mathematical(&observed) {
            // A product of two observations is planned too: its bounds come
            // from the facts or, when those miss, from `integer_product_bounds`
            // over its operands' type ranges (`prove_operation_identities`).
            Some((_, value)) => crate::kernel::SharedIntegerTerm::from(value),
            // `to_integer(to_T(z)) == z` in `T`'s range: its value is the
            // conversion's Integer operand, which has no machine operand to
            // observe in turn.
            None if let Some((value, _)) =
                crate::kernel::machine_integer::conversion::integer_conversion(&observed) =>
            {
                let observed = crate::kernel::SharedIntegerTerm::from(observed);
                let identity = Proposition::condition_is(
                    crate::kernel::IntegerComparisonOperator::Equal
                        .written(observed.clone(), value.clone()),
                    true,
                );
                identities.push((observed, value, identity));
                continue;
            }
            None => {
                let operands = cast_operands(&observed);
                let operand = operands
                    .iter()
                    .find(|operand| observed_ids.contains(*operand))
                    // A narrow value read at a containing format widens it
                    // directly, without the intermediate 32-bit reading a
                    // legacy 32-to-64-bit conversion also offers.
                    .or_else(|| {
                        widened_narrow_word(&observed)
                            .and_then(|word| {
                                narrow_by_word
                                    .get(&word.retain(crate::kernel::MachineIntegerType::Int32))
                            })
                            .and_then(|narrow| {
                                narrow
                                    .iter()
                                    .find(|original| narrow_widening(&observed, original))
                            })
                    })
                    .or_else(|| (operands.len() == 1).then(|| &operands[0]));
                let Some(operand) = operand else {
                    continue;
                };
                // A widening's value is its operand's (rule W), which the
                // Integer engines read with no identity to prove.
                if operand.value_read() == observed.value_read() {
                    continue;
                }
                crate::kernel::SharedIntegerTerm::from(operand.clone())
            }
        };
        let Some(operands) = identity_operands(&value) else {
            continue;
        };
        pending.extend(
            operands
                .iter()
                .filter_map(|operand| operand.machine().map(crate::kernel::IntegerTerm::Machine)),
        );
        let observed = crate::kernel::SharedIntegerTerm::from(observed);
        let identity = Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::Equal
                .written(observed.clone(), value.clone()),
            true,
        );
        identities.push((observed, value, identity));
    }
    // Initial observations may include both an operation and its operands.
    // Discovery order then need not be dependency order. Sort this selected
    // DAG once, so reversing the result always proves operands first.
    // Keyed by observation, as the native terms compared: two roots of one
    // observation are one dependency.
    let indexes = identities
        .iter()
        .enumerate()
        .filter_map(|(index, (observed, _, _))| Some((observed.machine()?, index)))
        .collect::<std::collections::HashMap<_, _>>();
    let mut visited = vec![false; identities.len()];
    let mut ordered = Vec::with_capacity(identities.len());
    for root in 0..identities.len() {
        let mut pending = vec![(root, false)];
        while let Some((index, finished)) = pending.pop() {
            if finished {
                ordered.push(identities[index].clone());
            } else if !visited[index] {
                visited[index] = true;
                pending.push((index, true));
                for operand in identity_operands(&identities[index].1)
                    .into_iter()
                    .flatten()
                {
                    if let Some(dependency) =
                        operand.machine().and_then(|operand| indexes.get(&operand))
                    {
                        pending.push((*dependency, false));
                    }
                }
            }
        }
    }
    ordered.reverse();
    ordered
}

/// The observations an identity's value is written over: the machine
/// operands of a `+`, `-` or `*`, or the value itself when it is a cast's
/// operand. Only observations are planned, so an operand that is not one
/// is left out.
fn identity_operands(
    value: &crate::kernel::SharedIntegerTerm,
) -> Option<Vec<crate::kernel::SharedIntegerTerm>> {
    use crate::kernel::{IntegerNode, KernelIntegerOperator as Op};
    match value.node() {
        IntegerNode::Binary(Op::Add | Op::Subtract | Op::Multiply, left, right) => Some(
            [left, right]
                .into_iter()
                .filter(|operand| operand.machine().is_some())
                .collect(),
        ),
        IntegerNode::Machine(_) => Some(vec![value.clone()]),
        _ => None,
    }
}

fn kernel_upper_bound_split_candidate(
    proposition: &Proposition,
) -> Option<(Variable, crate::kernel::SharedMachineIntegerTerm)> {
    kernel_upper_bound_split(proposition).map(|(variable, pivot, _)| (variable, pivot))
}

/// [`kernel_upper_bound_split_candidate`], with whether the bound is the
/// strict successor form `x < pivot + 1` rather than `x <= pivot`.
fn kernel_upper_bound_split(
    proposition: &Proposition,
) -> Option<(Variable, crate::kernel::SharedMachineIntegerTerm, bool)> {
    let Proposition::ConditionIs(condition, true) = proposition else {
        return None;
    };
    let comparison =
        crate::kernel::machine_integer::comparison::structural_boolean_comparison_view(
            condition.producer_view(),
        )?;
    if comparison.format != MachineIntegerType::Int32 || comparison.negated {
        return None;
    }
    let variable = *comparison.operands[0].operand_view().variable()?;
    let right = comparison.operands[1].operand_view();
    let successor = comparison.relation == CompareRelation::LessThan;
    let pivot = match comparison.relation {
        CompareRelation::LessEqual => right,
        CompareRelation::LessThan => {
            let (MachineIntegerType::Int32, crate::kernel::MachineBinaryOp::Add, [pivot, one]) =
                right.binary()?
            else {
                return None;
            };
            if one.word32_constant() != Some(1) {
                return None;
            }
            pivot
        }
        _ => return None,
    };
    // Candidate inspection retains the shared pivot. Rejected candidates
    // must not export arithmetic or depend on an earlier export's cache.
    Some((variable, pivot.retain(MachineIntegerType::Int32), successor))
}

/// An Integer observation, `to_integer(x)`, possibly under the `let`s of a
/// theorem statement, `let n: int32 = v + 1; to_integer(n)`, or read at a
/// state, `at(s, to_integer(x))`.
fn observed_integer(operand: &SyntaxTerm) -> bool {
    match operand {
        SyntaxTerm::Call { name, arguments } => name == "to_integer" && arguments.len() == 1,
        SyntaxTerm::Let { body, .. } => observed_integer(body),
        SyntaxTerm::At { expression, .. } | SyntaxTerm::Old(expression) => {
            observed_integer(expression)
        }
        _ => false,
    }
}

/// An exact observation's native operand is the value it
/// observes: `x as int32`, not `to_integer(x) as int32`. A
/// theorem `let` around an observation keeps its binding:
/// `let n: int32 = v + 1; to_integer(n)` is natively
/// `let n: int32 = v + 1; n as int32`.
fn native_observation(operand: SyntaxTerm) -> SyntaxTerm {
    match operand {
        SyntaxTerm::Let {
            name,
            click_type,
            value,
            body,
        } if observed_integer(&body) => SyntaxTerm::Let {
            name,
            click_type,
            value,
            body: Box::new(native_observation(*body)),
        },
        // An observation read at a state is native at that
        // state: `at(s, to_integer(x))` is `at(s, x as int32)`.
        SyntaxTerm::At {
            selector,
            expression,
        } if observed_integer(&expression) => SyntaxTerm::At {
            selector,
            expression: Box::new(native_observation(*expression)),
        },
        SyntaxTerm::Old(expression) if observed_integer(&expression) => {
            SyntaxTerm::Old(Box::new(native_observation(*expression)))
        }
        operand => SyntaxTerm::CUnary {
            operand: Box::new(match operand {
                SyntaxTerm::Call {
                    name,
                    mut arguments,
                } if name == "to_integer" && arguments.len() == 1 => arguments.remove(0),
                operand => operand,
            }),
            op: CUnaryOp::Cast(CastShape::new(
                crate::kernel::ProgramType::Int32,
                crate::kernel::IntegerCastMode::CConversion,
            )),
        },
    }
}

// These split conditions come from a native int32 bound. Shield their pivot
// arithmetic from Integer specification arithmetic when printed.
fn native_int32_split_operand(operand: SyntaxTerm) -> SyntaxTerm {
    native_machine_operand(operand, crate::kernel::ProgramType::Int32)
}

fn native_machine_operand(
    operand: SyntaxTerm,
    target_type: crate::kernel::ProgramType,
) -> SyntaxTerm {
    SyntaxTerm::CUnary {
        operand: Box::new(operand),
        op: CUnaryOp::Cast(CastShape::new(
            target_type,
            crate::kernel::IntegerCastMode::CConversion,
        )),
    }
}

/// [`native_int32_split_operand`] at `uint32`: the operand lowered as the
/// native `uint32` expression it spells.
fn native_uint32_split_operand(operand: SyntaxTerm) -> SyntaxTerm {
    native_machine_operand(operand, crate::kernel::ProgramType::UInt32)
}

/// The split condition `x < pivot` written from the spelling of an upper
/// bound on `x`. The spelling must have the kernel bound's own shape:
/// `x <= pivot`, or `x < pivot + 1` when `successor`. Another spelling
/// states the bound some other way, and gives no spelling of the split.
fn surface_upper_bound_split_condition(
    proposition: &SyntaxProposition,
    successor: bool,
) -> Option<SyntaxProposition> {
    match proposition {
        SyntaxProposition::At {
            selector,
            proposition,
        } => Some(SyntaxProposition::At {
            selector: selector.clone(),
            proposition: Box::new(surface_upper_bound_split_condition(proposition, successor)?),
        }),
        SyntaxProposition::Comparison {
            left,
            operator: ComparisonOperator::LessEqual,
            right,
        } if !successor => Some(SyntaxProposition::Comparison {
            left: left.clone(),
            operator: ComparisonOperator::LessThan,
            right: native_int32_split_operand(right.clone()),
        }),
        SyntaxProposition::Comparison {
            left,
            operator: ComparisonOperator::LessThan,
            right: SyntaxTerm::Add(pivot, one),
        } if successor
            && **one == SyntaxTerm::ProgramExpression(ProgramExpression::value(int32(1))) =>
        {
            Some(SyntaxProposition::Comparison {
                left: left.clone(),
                operator: ComparisonOperator::LessThan,
                right: native_int32_split_operand(pivot.as_ref().clone()),
            })
        }
        _ => None,
    }
}

fn surface_upper_bound_direct_condition(
    proposition: &SyntaxProposition,
) -> Option<SyntaxProposition> {
    match proposition {
        SyntaxProposition::At {
            selector,
            proposition,
        } => Some(SyntaxProposition::At {
            selector: selector.clone(),
            proposition: Box::new(surface_upper_bound_direct_condition(proposition)?),
        }),
        SyntaxProposition::Comparison {
            left,
            operator: ComparisonOperator::LessEqual,
            right,
        } => Some(SyntaxProposition::Comparison {
            left: left.clone(),
            operator: ComparisonOperator::LessEqual,
            right: native_int32_split_operand(right.clone()),
        }),
        SyntaxProposition::Comparison {
            left,
            operator: ComparisonOperator::LessThan,
            right,
        } => Some(SyntaxProposition::Comparison {
            left: left.clone(),
            operator: ComparisonOperator::LessThan,
            right: native_int32_split_operand(right.clone()),
        }),
        _ => None,
    }
}

fn surface_split_equality(proposition: &SyntaxProposition) -> Option<SyntaxProposition> {
    match proposition {
        SyntaxProposition::At {
            selector,
            proposition,
        } => Some(SyntaxProposition::At {
            selector: selector.clone(),
            proposition: Box::new(surface_split_equality(proposition)?),
        }),
        SyntaxProposition::Comparison {
            left,
            operator: ComparisonOperator::LessThan,
            right,
        } => Some(SyntaxProposition::Comparison {
            left: left.clone(),
            operator: ComparisonOperator::Equal,
            right: right.clone(),
        }),
        _ => None,
    }
}

fn surface_split_nonstrict_bound(proposition: &SyntaxProposition) -> Option<SyntaxProposition> {
    match proposition {
        SyntaxProposition::At {
            selector,
            proposition,
        } => Some(SyntaxProposition::At {
            selector: selector.clone(),
            proposition: Box::new(surface_split_nonstrict_bound(proposition)?),
        }),
        SyntaxProposition::Comparison {
            left,
            operator: ComparisonOperator::LessThan,
            right,
        } => Some(SyntaxProposition::Comparison {
            left: left.clone(),
            operator: ComparisonOperator::LessEqual,
            right: right.clone(),
        }),
        _ => None,
    }
}

fn surface_split_disequality(proposition: &SyntaxProposition) -> Option<SyntaxProposition> {
    match proposition {
        SyntaxProposition::At {
            selector,
            proposition,
        } => Some(SyntaxProposition::At {
            selector: selector.clone(),
            proposition: Box::new(surface_split_disequality(proposition)?),
        }),
        SyntaxProposition::Comparison {
            left,
            operator: ComparisonOperator::LessThan,
            right,
        } => Some(SyntaxProposition::Comparison {
            left: left.clone(),
            operator: ComparisonOperator::NotEqual,
            right: right.clone(),
        }),
        _ => None,
    }
}

/// Why a written linear proof script did not close its goal.
///
/// The script has not proved its goal. Source callers report this at the
/// written scope; a speculative planner may discard its candidate.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::surface::proof) enum LinearScriptDecline {
    /// The script's shape is outside what this driver checks, so no written
    /// step ran.
    Shape,
    /// The written tactic at this position declined.
    Step(usize),
    /// The tactic ran a proof search that could not close the goal.
    UnsuccessfulSearch(usize),
}

/// A branch continuation is checked in each selected arm. Borrow terminal
/// arms unchanged; copied source is proportional to the explicit branch proof
/// being checked and serialized, rather than to ambient semantic state.
/// One `cases` arm as the driver runs it: its assumption, its tactics
/// followed by the rest of the script, and the source sites of those tactics.
struct CaseArmScript<'s> {
    assumption: &'s SyntaxProposition,
    tactics: std::borrow::Cow<'s, [ProofTactic]>,
    sites: Vec<ProofStepSite>,
}

fn script_finish_position(arm: &[ProofTactic]) -> Option<usize> {
    arm.iter()
        .position(|tactic| matches!(tactic, ProofTactic::Finish))
}

fn script_arm_with_continuation<'a>(
    arm: &'a [ProofTactic],
    continuation: &[ProofTactic],
) -> std::borrow::Cow<'a, [ProofTactic]> {
    if let Some(finish) = script_finish_position(arm) {
        std::borrow::Cow::Owned(
            arm[..finish]
                .iter()
                .chain(&arm[finish + 1..])
                .cloned()
                .collect(),
        )
    } else if continuation.is_empty() {
        std::borrow::Cow::Borrowed(arm)
    } else {
        std::borrow::Cow::Owned(arm.iter().chain(continuation).cloned().collect())
    }
}

impl<'a> Proof<'a> {
    fn signed_surface_term(
        &self,
        term: &crate::kernel::OldMachineTerm,
        candidates: &[&SyntaxTerm],
    ) -> Option<SyntaxTerm> {
        if let Some(value) = term.as_const() {
            // Generated interval nodes can introduce a small machine
            // constant (for example the `+ 1` in a bump function) that has no
            // separate source occurrence. Retain its int32 type and bits;
            // a negative decimal IntegerLiteral is not a native expression.
            if crate::kernel::MachineOperandView::from(term)
                .written_word32()
                .is_some()
            {
                return Some(SyntaxTerm::ProgramExpression(ProgramExpression::value(
                    int32(OldMachineTerm::constant(value)),
                )));
            }
        }
        // Prefer the most local/int32 source occurrence.  A uint32 cast of
        // the same variable may lower to the same raw bitvector term, but is
        // not a valid typed witness for an int32 interval node.
        for candidate in candidates.iter().rev() {
            if let Some(value) = &term.written_word32_bits()
                && let SyntaxTerm::IntegerLiteral(literal) = *candidate
                && literal.parse::<u32>().ok() == Some(constant_u32(*value))
            {
                return Some((*candidate).clone());
            }
            let probe = SyntaxProposition::Comparison {
                left: (*candidate).clone(),
                operator: ComparisonOperator::Equal,
                right: SyntaxTerm::IntegerLiteral("0".into()),
            };
            let Ok(lowered) =
                self.lower_surface_proposition_direct(&probe, "signed arithmetic step term")
            else {
                continue;
            };
            let Proposition::ConditionIs(condition, true) = lowered else {
                continue;
            };
            let Some(view) =
                crate::kernel::machine_integer::comparison::structural_boolean_comparison_view(
                    condition.producer_view(),
                )
            else {
                continue;
            };
            if !matches!(
                view.format,
                MachineIntegerType::Int32 | MachineIntegerType::UInt32
            ) || view.relation != crate::kernel::CompareRelation::Equal
                || view.negated
            {
                continue;
            }
            let [left, right] = view
                .operands
                .each_ref()
                .map(|operand| operand.operand_view());
            let equal = |operand| {
                use crate::kernel::proof::signed_arithmetic::SignedArithmeticAtom as Atom;
                Atom::from_canonical_operand(operand)
                    .zip(Atom::from_canonical_operand(
                        crate::kernel::MachineOperandView::Old(term),
                    ))
                    .is_some_and(|(left, right)| left == right)
            };
            let names_term = (right.word32_constant() == Some(0) && equal(left))
                || (left.word32_constant() == Some(0) && equal(right));
            if names_term && self.signed_surface_term_is_int32(candidate, term) {
                return Some(int32_widening_spelling(term, (*candidate).clone()));
            }
        }
        None
    }

    /// Whether `candidate` reads `term` as an `int32`, so a certificate node
    /// that names the signed atom re-lowers to that atom. Equality cannot
    /// tell: `n as uint32 == 0` lowers to the same raw bitvector equality as
    /// `n == 0`, while `n as uint32 <= 2147483647` is an unsigned comparison of
    /// another typed value. A signed order does tell, since only an `int32`
    /// operand lowers `candidate < 0` to a signed comparison of that term.
    fn signed_surface_term_is_int32(
        &self,
        candidate: &SyntaxTerm,
        term: &crate::kernel::OldMachineTerm,
    ) -> bool {
        let probe = SyntaxProposition::Comparison {
            left: candidate.clone(),
            operator: ComparisonOperator::LessThan,
            right: SyntaxTerm::IntegerLiteral("0".into()),
        };
        let Ok(Proposition::ConditionIs(condition, true)) =
            self.lower_surface_proposition_direct(&probe, "signed arithmetic step term")
        else {
            return false;
        };
        let Some(view) =
            crate::kernel::machine_integer::comparison::structural_boolean_comparison_view(
                condition.producer_view(),
            )
        else {
            return false;
        };
        if view.format != MachineIntegerType::Int32
            || view.relation != crate::kernel::CompareRelation::LessThan
            || view.negated
        {
            return false;
        }
        use crate::kernel::proof::signed_arithmetic::SignedArithmeticAtom as Atom;
        view.operands[1].operand_view().word32_constant() == Some(0)
            && Atom::from_canonical_operand(view.operands[0].operand_view())
                .zip(Atom::from_canonical_operand(
                    crate::kernel::MachineOperandView::Old(term),
                ))
                .is_some_and(|(left, right)| left == right)
    }

    pub(super) fn signed_plan_to_surface(
        &self,
        plan: &crate::kernel::proof::signed_arithmetic::SignedArithmeticPlan,
        premise_pairs: &[(Proposition, SyntaxProposition)],
        surface_goal: &SyntaxProposition,
    ) -> Option<SignedIntervalPlan> {
        let weakening_source = match plan.nodes.get(plan.conclusion) {
            Some(SignedArithmeticNode::Add { left, right, .. })
                if matches!(
                    plan.nodes.get(*left),
                    Some(SignedArithmeticNode::Add { .. })
                ) && matches!(plan.nodes.get(*right), Some(SignedArithmeticNode::Trivial { result })
                        if result.relation == SignedArithmeticRelation::LessEqual
                            && result.terms.is_empty()
                            && result.constant == BigInt::from(-1)) =>
            {
                Some(*left)
            }
            _ => None,
        };
        let mut used = BTreeSet::new();
        for node in &plan.nodes {
            match node {
                SignedArithmeticNode::Premise { index, .. }
                | SignedArithmeticNode::DefinedPremise { index, .. } => {
                    used.insert(*index);
                }
                _ => {}
            }
        }
        // Preserve native typing at the output boundary. Keep the planning
        // surfaces unchanged so transitive chains still match their endpoints.
        let native_result = |value: SyntaxProposition, claim: &SignedArithmeticClaim| match value {
            SyntaxProposition::Comparison {
                left,
                operator,
                right,
            } if !claim.terms.is_empty() => SyntaxProposition::Comparison {
                left: native_observation(left),
                operator,
                right: native_observation(right),
            },
            value => value,
        };
        let native_conclusion = |value, proposition| {
            match crate::kernel::proof::signed_arithmetic::signed_arithmetic_claim(proposition) {
                Some(claim) => native_result(value, &claim),
                None => value,
            }
        };
        let mut source_indices = BTreeMap::new();
        let mut generated = Vec::new();
        for original in used {
            let local = source_indices.len();
            source_indices.insert(original, local);
            if plan.nodes.iter().any(|node| {
                matches!(node, SignedArithmeticNode::Premise { index, .. } if *index == original)
            }) {
                let (kernel, surface) = premise_pairs.get(original)?;
                let surface = native_conclusion(
                    surface_comparison_with_anchored_operands(surface), kernel,
                );
                generated.push(SignedArithmeticStep::Premise {
                    index: local,
                    proposition: surface.clone(),
                    result: surface,
                });
            }
        }
        let mut mapped = Vec::with_capacity(plan.nodes.len());
        let operation_offset = generated.len();
        let mut operation_count = 0;
        for node in &plan.nodes {
            if let SignedArithmeticNode::Premise { index, .. } = node {
                mapped.push(*source_indices.get(index)?);
            } else {
                mapped.push(operation_offset + operation_count);
                operation_count += 1;
            }
        }
        let rendered_premises: Vec<_> = premise_pairs
            .iter()
            .map(|(_, surface)| surface_comparison_with_anchored_operands(surface))
            .collect();
        let mut terms: Vec<&SyntaxTerm> = Vec::new();
        collect_signed_surface_proposition_terms(surface_goal, &mut terms);
        for surface in &rendered_premises {
            collect_signed_surface_proposition_terms(surface, &mut terms);
        }
        let term = |term: &crate::kernel::OldMachineTerm| self.signed_surface_term(term, &terms);
        let generated_goal;
        let surface_goal = if integer_surface_ordered_parts(
            &surface_comparison_with_anchored_operands(surface_goal),
        )
        .is_none()
        {
            let Proposition::ConditionIs(condition, true) = self.goal()? else {
                return None;
            };
            let view =
                crate::kernel::machine_integer::comparison::structural_boolean_comparison_view(
                    condition.producer_view(),
                )?;
            if view.negated || view.relation != crate::kernel::CompareRelation::LessEqual {
                return None;
            }
            // An implicit resource span has no written comparison. Its two
            // operands are still explicit source terms of this plan.
            let native = |operand| SyntaxTerm::CUnary {
                operand: Box::new(operand),
                op: CUnaryOp::Cast(CastShape::new(
                    view.format.program_type(),
                    crate::kernel::IntegerCastMode::CConversion,
                )),
            };
            let operands = view
                .operands
                .each_ref()
                .map(|operand| operand.operand_view().retain(view.format));
            generated_goal = Some(SyntaxProposition::Comparison {
                left: native(term(operands[0].value())?),
                operator: ComparisonOperator::LessEqual,
                right: native(term(operands[1].value())?),
            });
            generated_goal.as_ref()?
        } else {
            generated_goal = None;
            surface_goal
        };
        let interval =
            |value: crate::kernel::proof::signed_arithmetic::SignedArithmeticInterval| {
                SignedInt32Interval {
                    lower: value.lower,
                    upper: value.upper,
                }
            };
        let comparison = |value: SignedArithmeticComparison| match value {
            SignedArithmeticComparison::LessThan => SignedInt32Comparison::LessThan,
            SignedArithmeticComparison::LessEqual => SignedInt32Comparison::LessEqual,
            SignedArithmeticComparison::Equal => SignedInt32Comparison::Equal,
            SignedArithmeticComparison::Disequal => SignedInt32Comparison::Disequal,
            SignedArithmeticComparison::UnsignedLessThan => SignedInt32Comparison::UnsignedLessThan,
            SignedArithmeticComparison::UnsignedLessEqual => {
                SignedInt32Comparison::UnsignedLessEqual
            }
        };
        // The additions of a chain of three or more inequalities: an `Add`
        // with an `Add` of two inequalities as one input, and that input,
        // whichever side the chain nests on. Each is spelled as the
        // comparison of the chain's ends, because the sum of the source
        // operands grows by one term per premise and no longer reads back as
        // the claim it denotes.
        let mut chain_additions = BTreeSet::new();
        for (index, node) in plan.nodes.iter().enumerate() {
            if let SignedArithmeticNode::Add { left, right, .. } = node {
                let is_add = |input: usize| {
                    matches!(
                        plan.nodes.get(input),
                        Some(SignedArithmeticNode::Add { .. })
                    )
                };
                let is_trivial = |input: usize| {
                    matches!(
                        plan.nodes.get(input),
                        Some(SignedArithmeticNode::Trivial { .. })
                    )
                };
                for (inner, other) in [(*left, *right), (*right, *left)] {
                    if is_add(inner) && !is_trivial(other) {
                        chain_additions.insert(index);
                        chain_additions.insert(inner);
                    }
                }
            }
        }
        let has_affine_premise = plan
            .nodes
            .iter()
            .any(|node| matches!(node, SignedArithmeticNode::AffinePremise { .. }));
        let observe_operand = |operand: SyntaxTerm| {
            if observed_integer(&operand) {
                operand
            } else {
                SyntaxTerm::Call {
                    name: "to_integer".into(),
                    // Observe the promoted operand used by the signed certificate.
                    arguments: vec![native_int32_split_operand(operand)],
                }
            }
        };
        let observe_comparison = |surface: SyntaxProposition| match surface {
            SyntaxProposition::Comparison {
                left,
                operator,
                right,
            } => SyntaxProposition::Comparison {
                left: observe_operand(left),
                operator,
                right: observe_operand(right),
            },
            surface => surface,
        };
        let mut surfaces: Vec<Option<SyntaxProposition>> = Vec::with_capacity(plan.nodes.len());
        let claim_surface = |claim: &SignedArithmeticClaim| {
            let value = claim.constant.to_i32()?;
            let left = surface_signed_integer_literal(&BigInt::from(value));
            (claim.terms.is_empty()).then_some(SyntaxProposition::Comparison {
                left,
                operator: match claim.relation {
                    SignedArithmeticRelation::LessEqual => ComparisonOperator::LessEqual,
                    SignedArithmeticRelation::Equal => ComparisonOperator::Equal,
                    SignedArithmeticRelation::Disequal => ComparisonOperator::NotEqual,
                },
                right: SyntaxTerm::IntegerLiteral("0".into()),
            })
        };
        for node in &plan.nodes {
            let value = match node {
                SignedArithmeticNode::Premise { index, .. } => {
                    Some(observe_comparison(rendered_premises.get(*index)?.clone()))
                }
                SignedArithmeticNode::AffinePremise { source, .. } => {
                    surfaces.get(*source)?.clone()
                }
                SignedArithmeticNode::Scale {
                    source,
                    coefficient,
                    result,
                } => integer_plan_surface_scale(surfaces.get(*source)?.as_ref()?, coefficient)
                    .or_else(|| claim_surface(result)),
                SignedArithmeticNode::Add {
                    left,
                    right,
                    result,
                } => {
                    // Preserve the planner's normalized affine claim
                    // whenever it has no atoms. Reconstructing it by adding
                    // the source propositions can leave an equivalent but
                    // differently grouped expression (for example
                    // `i < i + 1` for the cancellation claim `0 <= 0`).
                    let left_surface = surfaces.get(*left)?.as_ref()?;
                    let right_surface = surfaces.get(*right)?.as_ref()?;
                    if has_affine_premise && surfaces.len() == plan.conclusion {
                        // The checked premise conversion gives the sum a
                        // different affine spelling than its opaque source.
                        // The kernel independently checks this exact goal.
                        Some(surface_goal.clone())
                    } else if result.terms.is_empty()
                        && result.constant == BigInt::from(0)
                        && result.relation == SignedArithmeticRelation::LessEqual
                    {
                        integer_surface_zero_claim(left_surface, right_surface)
                    } else if chain_additions.contains(&surfaces.len())
                        && let Some(chained) =
                            integer_surface_transitive(left_surface, right_surface)
                    {
                        Some(chained)
                    } else {
                        claim_surface(result).or_else(|| {
                            if weakening_source == Some(surfaces.len()) {
                                integer_surface_transitive(left_surface, right_surface)
                            } else {
                                integer_plan_surface_add(left_surface, right_surface)
                            }
                        })
                    }
                }
                SignedArithmeticNode::EqualityToLessEqual {
                    source,
                    reverse,
                    result,
                } => integer_surface_equality_to_less_equal(
                    surfaces.get(*source)?.as_ref()?,
                    *reverse,
                )
                .or_else(|| claim_surface(result)),
                SignedArithmeticNode::EqualityFromBounds {
                    lower,
                    upper,
                    result,
                } => integer_surface_equality_from_bounds(
                    surfaces.get(*lower)?.as_ref()?,
                    surfaces.get(*upper)?.as_ref()?,
                )
                .or_else(|| claim_surface(result))
                // Affine bounds may have different source groupings after
                // equality substitution. The final goal supplies their
                // equality spelling; the checker still validates both
                // opposite claims and the stated result independently.
                .or_else(|| (surfaces.len() == plan.conclusion).then(|| surface_goal.clone())),
                SignedArithmeticNode::StrictFromDisequal { bound, result, .. } => {
                    integer_surface_strict_from_disequal(surfaces.get(*bound)?.as_ref()?)
                        .or_else(|| claim_surface(result))
                }
                SignedArithmeticNode::Trivial { result } => claim_surface(result),
                SignedArithmeticNode::Int32Range { result } => {
                    let (atom, coefficient) = result.terms.iter().next()?;
                    let atom = term(&crate::kernel::OldMachineTerm::var(atom.as_variable()?))?;
                    Some(observe_comparison(if coefficient.is_positive() {
                        SyntaxProposition::Comparison {
                            left: atom,
                            operator: ComparisonOperator::LessEqual,
                            right: surface_signed_integer_literal(&BigInt::from(i32::MAX)),
                        }
                    } else {
                        SyntaxProposition::Comparison {
                            left: surface_signed_integer_literal(&BigInt::from(i32::MIN)),
                            operator: ComparisonOperator::LessEqual,
                            right: atom,
                        }
                    }))
                }
                SignedArithmeticNode::IntervalCompare { .. }
                | SignedArithmeticNode::AffineConclusion { .. }
                | SignedArithmeticNode::AffineConclusionWithEvidence { .. } => {
                    Some(surface_goal.clone())
                }
                _ => None,
            };
            surfaces.push(value);
        }
        if let Some(goal) = &generated_goal {
            surfaces[plan.conclusion] = Some(goal.clone());
        }
        for (node_index, node) in plan.nodes.iter().enumerate() {
            let r = |index: usize| mapped[index];
            let result = || surfaces.get(node_index)?.as_ref().cloned();
            let surface_node = match node {
                SignedArithmeticNode::Premise { .. } => continue,
                SignedArithmeticNode::Scale {
                    source,
                    coefficient,
                    result: _,
                } => SignedArithmeticStep::Scale {
                    source: r(*source),
                    coefficient: surface_signed_integer_literal(coefficient),
                    result: result()?,
                },
                SignedArithmeticNode::Add {
                    left,
                    right,
                    result: _,
                } => SignedArithmeticStep::Add {
                    left: r(*left),
                    right: r(*right),
                    // The final sum is already checked against the goal's
                    // affine claim. Reuse that source spelling instead of
                    // printing another composite expression whose machine
                    // additions may lower to different atoms.
                    result: if node_index == plan.conclusion && weakening_source.is_some() {
                        surface_goal.clone()
                    } else {
                        result()?
                    },
                },
                SignedArithmeticNode::EqualityToLessEqual {
                    source, reverse, ..
                } => SignedArithmeticStep::EqualityToLessEqual {
                    source: r(*source),
                    reverse: *reverse,
                    result: result()?,
                },
                SignedArithmeticNode::EqualityFromBounds { lower, upper, .. } => {
                    SignedArithmeticStep::EqualityFromBounds {
                        lower: r(*lower),
                        upper: r(*upper),
                        result: result()?,
                    }
                }
                SignedArithmeticNode::StrictFromDisequal {
                    bound, disequal, ..
                } => SignedArithmeticStep::StrictFromDisequal {
                    bound: r(*bound),
                    disequal: r(*disequal),
                    result: result()?,
                },
                SignedArithmeticNode::Trivial { .. } => {
                    SignedArithmeticStep::Trivial { result: result()? }
                }
                SignedArithmeticNode::Int32Range { .. } => {
                    SignedArithmeticStep::Int32Range { result: result()? }
                }
                SignedArithmeticNode::IntervalFromAffine {
                    source,
                    term: machine_term,
                    lower,
                    upper,
                } => SignedArithmeticStep::IntervalFromAffine {
                    source: r(*source),
                    term: term(machine_term)?,
                    lower: *lower,
                    upper: *upper,
                },
                SignedArithmeticNode::IntervalFromAffineDirect {
                    source,
                    term: machine_term,
                    lower,
                    upper,
                } => SignedArithmeticStep::IntervalFromAffineDirect {
                    source: r(*source),
                    term: term(machine_term)?,
                    lower: *lower,
                    upper: *upper,
                },
                SignedArithmeticNode::IntervalIntersect {
                    left,
                    right,
                    result,
                } => SignedArithmeticStep::IntervalIntersect {
                    left: r(*left),
                    right: r(*right),
                    result: interval(result.clone()),
                },
                SignedArithmeticNode::IntervalAtom {
                    term: machine_term,
                    lower,
                    upper,
                    ..
                } => SignedArithmeticStep::IntervalAtom {
                    term: term(machine_term)?,
                    lower: *lower,
                    upper: *upper,
                },
                SignedArithmeticNode::DefinedPremise {
                    index,
                    term: machine_term,
                    ..
                } => {
                    // The selected premise can be written as ordinary range
                    // bounds. The generated `defined(term)` is independently
                    // lowered and matched to that complete premise by the checker.
                    premise_pairs.get(*index)?;
                    SignedArithmeticStep::DefinedPremise {
                        index: *source_indices.get(index)?,
                        term: term(machine_term)?,
                    }
                }
                SignedArithmeticNode::IntervalAdd {
                    left,
                    right,
                    defined,
                    result,
                } => SignedArithmeticStep::IntervalAdd {
                    left: r(*left),
                    right: r(*right),
                    defined: r(*defined),
                    result: interval(result.clone()),
                },
                SignedArithmeticNode::IntervalAddBounded {
                    left,
                    right,
                    result,
                } => SignedArithmeticStep::IntervalAddBounded {
                    left: r(*left),
                    right: r(*right),
                    result: interval(result.clone()),
                },
                SignedArithmeticNode::IntervalSubtract {
                    left,
                    right,
                    defined,
                    result,
                } => SignedArithmeticStep::IntervalSubtract {
                    left: r(*left),
                    right: r(*right),
                    defined: r(*defined),
                    result: interval(result.clone()),
                },
                SignedArithmeticNode::IntervalMultiply {
                    left,
                    right,
                    defined,
                    result,
                } => SignedArithmeticStep::IntervalMultiply {
                    left: r(*left),
                    right: r(*right),
                    defined: r(*defined),
                    result: interval(result.clone()),
                },
                SignedArithmeticNode::IntervalRemainderAdd {
                    operand,
                    remainder,
                    addend,
                    divisor,
                    result,
                } => SignedArithmeticStep::IntervalRemainderAdd {
                    operand: r(*operand),
                    remainder: r(*remainder),
                    addend: *addend,
                    divisor: *divisor,
                    result: interval(result.clone()),
                },
                SignedArithmeticNode::IntervalRemainder {
                    operand,
                    divisor,
                    defined,
                    result,
                } => SignedArithmeticStep::IntervalRemainder {
                    operand: r(*operand),
                    divisor: *divisor,
                    defined: r(*defined),
                    result: interval(result.clone()),
                },
                SignedArithmeticNode::IntervalShiftLeft {
                    operand,
                    shift,
                    defined,
                    result,
                } => SignedArithmeticStep::IntervalShiftLeft {
                    operand: r(*operand),
                    shift: *shift,
                    defined: r(*defined),
                    result: interval(result.clone()),
                },
                SignedArithmeticNode::IntervalArithmeticShiftRight {
                    operand,
                    shift,
                    result,
                } => SignedArithmeticStep::IntervalArithmeticShiftRight {
                    operand: r(*operand),
                    shift: *shift,
                    result: interval(result.clone()),
                },
                SignedArithmeticNode::IntervalBitwiseAnd {
                    operand,
                    mask,
                    result,
                } => SignedArithmeticStep::IntervalBitwiseAnd {
                    operand: r(*operand),
                    mask: *mask,
                    result: interval(result.clone()),
                },
                SignedArithmeticNode::IntervalNarrowedCast {
                    operand,
                    source,
                    destination,
                    result,
                } => SignedArithmeticStep::IntervalNarrowedCast {
                    operand: r(*operand),
                    source: *source,
                    destination: *destination,
                    result: interval(result.clone()),
                },
                SignedArithmeticNode::IntervalCompare {
                    left,
                    right,
                    comparison: comparison_kind,
                    ..
                } => SignedArithmeticStep::IntervalCompare {
                    left: r(*left),
                    right: r(*right),
                    comparison: comparison(*comparison_kind),
                    result: surface_goal.clone(),
                },
                SignedArithmeticNode::AffinePremise {
                    source,
                    left_evidence,
                    right_evidence,
                    ..
                } => SignedArithmeticStep::AffinePremise {
                    source: r(*source),
                    left_evidence: r(*left_evidence),
                    right_evidence: r(*right_evidence),
                    result: result()?,
                },
                SignedArithmeticNode::AffineConclusion {
                    source,
                    evidence,
                    result: claim,
                } => SignedArithmeticStep::AffineConclusion {
                    source: r(*source),
                    evidence: r(*evidence),
                    result: native_conclusion(surface_goal.clone(), claim),
                },
                SignedArithmeticNode::AffineConclusionWithEvidence {
                    source,
                    left_evidence,
                    right_evidence,
                    result: claim,
                } => SignedArithmeticStep::AffineConclusionWithEvidence {
                    source: r(*source),
                    left_evidence: r(*left_evidence),
                    right_evidence: r(*right_evidence),
                    result: native_conclusion(surface_goal.clone(), claim),
                },
            };
            generated.push(surface_node);
        }
        Some(SignedIntervalPlan {
            nodes: generated,
            conclusion: *mapped.get(plan.conclusion)?,
        })
    }

    /// Name the leaves of a wide logical conjunction before closing it.
    /// Sequential checked `have` steps and `close()` keep the certificate
    /// shallow without changing the kernel goal or its grouping. Reification
    /// is presentation only: every leaf must lower back to the exact goal.
    pub(in crate::surface::proof) fn wide_conjunction_surfaces(
        &self,
    ) -> Option<Vec<SyntaxProposition>> {
        self.conjunction_leaf_surfaces(9)
    }

    pub(in crate::surface::proof) fn bundle_written_forms(
        &self,
        need_ranking: bool,
    ) -> BundleWrittenForms {
        let surfaces = self
            .written_bundle_member_surfaces(need_ranking)
            .unwrap_or_default();
        let lowered = surfaces
            .iter()
            .enumerate()
            .filter_map(|(index, surface)| {
                let lowered = self
                    .lower_surface_goal(surface, "loop invariant bundle member")
                    .ok()?;
                let mut depth = 0usize;
                let mut current = &lowered;
                while let Proposition::Implies(_, body) = current {
                    depth += 1;
                    current = body;
                }
                Some(WrittenBundleForm {
                    index,
                    guards: depth,
                    key: crate::kernel::proof::proposition_identity_key(&lowered),
                    lowered,
                })
            })
            .collect();
        BundleWrittenForms {
            includes_ranking: need_ranking,
            surfaces,
            lowered,
        }
    }

    /// The spelling of each leaf of the focused conjunction, when it has at
    /// least `min_leaves` leaves and every leaf is spelled so that it lowers
    /// back to that leaf. A loop's invariant bundle is closed member by
    /// member through these at any width, as a function's `ensures` are.
    pub(in crate::surface::proof) fn conjunction_leaf_surfaces(
        &self,
        min_leaves: usize,
    ) -> Option<Vec<SyntaxProposition>> {
        self.conjunction_leaf_surfaces_with_written(min_leaves, &mut None)
    }

    pub(in crate::surface::proof) fn conjunction_leaf_surfaces_with_written(
        &self,
        min_leaves: usize,
        cached_written: &mut Option<BundleWrittenForms>,
    ) -> Option<Vec<SyntaxProposition>> {
        let mut pending = vec![self.goal()?];
        let mut leaves = Vec::new();
        while let Some(goal) = pending.pop() {
            if let Proposition::And(left, right) = goal {
                pending.push(right);
                pending.push(left);
            } else {
                leaves.push(goal);
            }
        }
        // Binary certificates below this width fit comfortably inside the
        // parser's existing structural limit, including enclosing scopes.
        if leaves.len() < min_leaves {
            return None;
        }
        // Leaves are checked last first. A loop-invariant bundle guards each
        // member by every earlier declaration, so its last members are the
        // largest and the ones that exceed the synthesis bounds. Checking
        // them first makes a refusal one bounded attempt; checking in order
        // reified every earlier member first, and the binary descent that
        // follows a refusal repeated that at each level. The result does not
        // depend on the order.
        // A member is spelled as its loop head writes it, the way an
        // `ensures` is: each invariant guarded by the ones declared before
        // it, one pass on where it reads `iterations`, then the `decreases`
        // members. A written form is kept only when it lowers back to its
        // leaf. A leaf no written form matches, such as a guard lowering
        // adds, takes the goal's own spelling when the goal has one, and is
        // otherwise synthesized from the kernel goal; either is likewise
        // kept only when it lowers back. Written text comes first because it
        // prints as it was read, which a synthesized form need not.
        let goal_surfaces = self.surface_goal().and_then(|surface| {
            let mut pending = vec![surface];
            let mut surfaces = Vec::new();
            while let Some(surface) = pending.pop() {
                if let SyntaxProposition::And(left, right) = surface {
                    pending.push(right);
                    pending.push(left);
                } else {
                    surfaces.push(surface.clone());
                }
            }
            (surfaces.len() == leaves.len()).then_some(surfaces)
        });
        if self.surface_goal().is_some() && goal_surfaces.is_none() {
            return None;
        }
        // A goal that carries its own spelling keeps it for the ranking
        // members, which are compared with the iteration's entry value.
        let need_ranking = goal_surfaces.is_none();
        fn guards(proposition: &Proposition) -> usize {
            let mut depth = 0;
            let mut current = proposition;
            while let Proposition::Implies(_, body) = current {
                depth += 1;
                current = body;
            }
            depth
        }
        fn written_form<'g>(
            proof: &Proof<'_>,
            goal: &'g Proposition,
            need_ranking: bool,
            cached_written: &mut Option<BundleWrittenForms>,
            matched: &mut BTreeMap<&'g Proposition, Option<SyntaxProposition>>,
        ) -> Option<SyntaxProposition> {
            if let Some(known) = matched.get(goal) {
                return known.clone();
            }
            let needs_init = match cached_written.as_ref() {
                Some(existing) => need_ranking && !existing.includes_ranking,
                None => true,
            };
            if needs_init {
                *cached_written = Some(proof.bundle_written_forms(need_ranking));
            }
            // A form can only be a goal with as many guards as it has, so a
            // member's chain of guards is not keyed at every suffix.
            let depth = guards(goal);
            let mut goal_key = None;
            let direct = {
                let written = cached_written.as_ref().expect("initialized above");
                written
                    .lowered
                    .iter()
                    .filter(|form| form.guards == depth)
                    .find(|form| {
                        let goal_key = goal_key.get_or_insert_with(|| {
                            crate::kernel::proof::proposition_identity_key(goal)
                        });
                        match (&form.key, &*goal_key) {
                            (Some(form_key), Some(goal_key)) if form_key != goal_key => false,
                            _ => crate::kernel::proof::propositions_are_alpha_equal(
                                &form.lowered,
                                goal,
                            ),
                        }
                    })
                    .map(|form| written.surfaces[form.index].clone())
            };
            let form = match (direct, goal) {
                (Some(surface), _) => Some(surface),
                (None, Proposition::Implies(guard, body)) => {
                    match (
                        written_form(proof, guard, need_ranking, cached_written, matched),
                        written_form(proof, body, need_ranking, cached_written, matched),
                    ) {
                        (Some(guard), Some(body)) => {
                            Some(SyntaxProposition::Implies(Box::new(guard), Box::new(body)))
                        }
                        _ => None,
                    }
                }
                (None, _) => None,
            };
            matched.insert(goal, form.clone());
            form
        }
        let mut matched = BTreeMap::new();
        let mut surfaces = vec![None; leaves.len()];
        for (position, goal) in leaves.iter().enumerate().rev() {
            let member = written_form(self, goal, need_ranking, cached_written, &mut matched);
            surfaces[position] = Some(match (member, &goal_surfaces) {
                (Some(surface), _) => surface,
                (None, Some(goal_surfaces)) => {
                    let surface = &goal_surfaces[position];
                    let lowered = self
                        .lower_surface_goal(surface, "conjunction certificate leaf")
                        .ok()?;
                    if !crate::kernel::proof::propositions_are_alpha_equal(&lowered, goal) {
                        return None;
                    }
                    surface.clone()
                }
                (None, None) => self.synthesized_bundle_member_surface(goal)?,
            });
        }
        let surfaces = surfaces.into_iter().collect::<Option<Vec<_>>>()?;
        Some(surfaces)
    }

    /// Spell a refutation's cited premises and type ranges. A cited fact
    /// uses `spelled` or its resolved source spelling; a native comparison
    /// read as an Integer one, and a type range, are spelled from the goal's
    /// and cited facts' written observations.
    fn spell_refutation(
        &self,
        certificate: &IntegerArithmeticPlan,
        premises: &[Proposition],
        candidates: &[Proposition],
        lifted_sources: &BTreeMap<Proposition, Proposition>,
        spelled: &[(Proposition, SyntaxProposition)],
        surface_goal: &SyntaxProposition,
        spellings: &SpellingCache,
    ) -> Spelling {
        // The source spelling of a fact, resolved once per closure:
        // a retried plan cites mostly the same facts.
        let resolve = |fact: &Proposition| -> Option<(Proposition, SyntaxProposition)> {
            if let Some(known) = spellings.borrow().get(fact) {
                return known.clone();
            }
            let resolved = crate::kernel::search::ProofSearch::resolve_solve_premises(
                self,
                std::slice::from_ref(fact),
                &[],
            )
            .and_then(|mut spelled| spelled.pop());
            spellings
                .borrow_mut()
                .insert(fact.clone(), resolved.clone());
            resolved
        };
        // A certificate cites its premises by their source spelling; one
        // that needs a fact with none (a conjunct of a written invariant,
        // for one) is not closed by selected-premise arithmetic.
        let mut pairs: Vec<Option<(Proposition, SyntaxProposition)>> =
            Vec::with_capacity(premises.len());
        for premise in premises {
            if !candidates.contains(premise) {
                // Keep the actual native fact as the composition input. The
                // emitter states its observed and ordered forms with explicit
                // normalization; a synthesized reversed reading is not itself
                // an exact available premise.
                pairs.push(lifted_sources.get(premise).and_then(resolve));
                continue;
            }
            if let Some(pair) = spelled.iter().find(|(fact, _)| fact == premise) {
                pairs.push(Some(pair.clone()));
                continue;
            }
            // An Integer reading the context filed beside a native fact is
            // spelled by that fact, observed: `1u32 <= x` spells
            // `1 <= to_integer(x)`.
            let Some(pair) = resolve(premise).or_else(|| {
                let native =
                    crate::kernel::assumptions::native_reading_of_integer_observation_fact(
                        premise,
                    )?;
                let (_, written) = resolve(&native)?;
                Some((
                    premise.clone(),
                    observed_native_surface_comparison(premise, &written),
                ))
            }) else {
                // A candidate with no spelling is dropped and the plan retried.
                return Spelling::UnspelledReading(premise.clone());
            };
            pairs.push(Some(pair));
        }
        let mut written = written_integer_observations(
            std::iter::once(surface_goal).chain(pairs.iter().flatten().map(|(_, surface)| surface)),
        );
        // A native comparison read as an Integer one is also spelled by the
        // native fact's own written operands: `old(*pool) >= 1` spells
        // `to_integer(old(*pool))`.
        for (premise, pair) in premises.iter().zip(&pairs) {
            if candidates.contains(premise) {
                continue;
            }
            let Some((_, source)) = pair.clone() else {
                continue;
            };
            // `defined(a + b)` spells by its operation's operands, and a
            // fact spelled at a state keeps that state on each.
            let (selector, source) = match source {
                SyntaxProposition::At {
                    selector,
                    proposition,
                } => (Some(selector), *proposition),
                source => (None, source),
            };
            // A negated comparison, such as the else arm of a proof `if`,
            // `not ((b >> 32) != 0u64)`, names the same operands.
            let source = match source {
                SyntaxProposition::Not(inner)
                    if matches!(inner.as_ref(), SyntaxProposition::Comparison { .. }) =>
                {
                    *inner
                }
                source => source,
            };
            let (left, right) = match source {
                SyntaxProposition::Comparison { left, right, .. } => (left, right),
                SyntaxProposition::Defined {
                    expression:
                        SyntaxTerm::Add(left, right)
                        | SyntaxTerm::Subtract(left, right)
                        | SyntaxTerm::Multiply(left, right),
                } => (*left, *right),
                _ => continue,
            };
            let at = |side: SyntaxTerm| match &selector {
                Some(selector) => SyntaxTerm::At {
                    selector: selector.clone(),
                    expression: Box::new(side),
                },
                None => side,
            };
            let (left, right) = (at(left), at(right));
            for side in [left, right] {
                if matches!(side, SyntaxTerm::IntegerLiteral(_)) {
                    continue;
                }
                let observed = SyntaxTerm::Call {
                    name: "to_integer".into(),
                    arguments: vec![side],
                };
                if !written.contains(&observed) {
                    written.push(observed);
                }
            }
        }
        for (premise, pair) in premises.iter().zip(pairs.iter_mut()) {
            if pair.is_none() {
                let Some(surface) = self.spell_integer_comparison(premise, &written) else {
                    return Spelling::UnspelledReading(premise.clone());
                };
                *pair = Some((premise.clone(), surface));
            }
        }
        let pairs: Vec<(Proposition, SyntaxProposition)> = pairs.into_iter().flatten().collect();
        let mut ranges = match self.spell_type_ranges(certificate, &written) {
            Ok(ranges) => ranges,
            Err(value) => return Spelling::UnspelledRange(value),
        };
        match self.spell_derived_bounds(certificate, premises, &written) {
            Some(bounds) => ranges.extend(bounds),
            None => return Spelling::UnspelledBound,
        }
        Spelling::Spelled(pairs, ranges)
    }

    /// Spell an Integer comparison of two observations from `written`.
    fn spell_integer_comparison(
        &self,
        proposition: &Proposition,
        written: &[SyntaxTerm],
    ) -> Option<SyntaxProposition> {
        use crate::kernel::IntegerComparisonOperator as Op;
        let (operator, [left, right], truth) = proposition.written_integer_comparison()?;
        let operator = match (operator, truth) {
            (Op::Equal, false) => ComparisonOperator::NotEqual,
            (Op::NotEqual, _) | (_, false) => return None,
            (operator, true) => operator.into(),
        };
        Some(SyntaxProposition::Comparison {
            left: self.spell_integer_observation(&left, written)?,
            operator,
            right: self.spell_integer_observation(&right, written)?,
        })
    }

    /// The written expression of `term` among `written`, its literal when
    /// it is a constant, or, for `+`, `-`, `*` and negation, the same
    /// operation over its spelled operands. The checked step that cites the
    /// spelling lowers it again, so a spelling that names another term is
    /// refused there.
    fn spell_integer_observation(
        &self,
        term: &crate::kernel::SharedIntegerTerm,
        written: &[SyntaxTerm],
    ) -> Option<SyntaxTerm> {
        use crate::kernel::{IntegerNode, KernelIntegerOperator as Op};
        if let Some(value) = term.as_constant() {
            return Some(surface_signed_integer_literal(value));
        }
        if let Some(spelled) = self.spell_written_integer_observation(term, written) {
            return Some(spelled);
        }
        // An observation nothing written names, such as a population's
        // count at entry, is spelled from its value at the proof's state.
        if let Some(machine) = term.machine()
            && matches!(
                machine.ty(),
                crate::kernel::MachineIntegerType::Int32
                    | crate::kernel::MachineIntegerType::UInt32
            )
            && let Some(view) = self.premise_fixed_state_view()
        {
            // An operation under a stored narrowing refers to the counter's
            // previous value. Its introduction already has a recorded name;
            // keep that naming index in scope while spelling the operation.
            let _recorded =
                crate::surface::proof::surface_synthesis::SynthesisRecordedPointsScope::enter(
                    view.fixed_state.recorded_states,
                );
            let unsigned = machine.ty() == crate::kernel::MachineIntegerType::UInt32;
            let value = if unsigned {
                ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
                    machine.value().clone(),
                ))
            } else {
                crate::kernel::int32(machine.value().clone())
            };
            if let Some(value) = crate::surface::proof::surface_synthesis::synthesize_surface_value(
                &value,
                view.parameter_binding,
                view.fixed_state.state,
            ) {
                return Some(SyntaxTerm::Call {
                    name: "to_integer".into(),
                    arguments: vec![if unsigned {
                        native_uint32_split_operand(value)
                    } else {
                        native_int32_split_operand(value)
                    }],
                });
            }
        }
        let operand = |inner: &crate::kernel::SharedIntegerTerm| {
            self.spell_integer_observation(inner, written).map(Box::new)
        };
        match term.node() {
            IntegerNode::Binary(Op::Add, left, right) => {
                Some(SyntaxTerm::Add(operand(&left)?, operand(&right)?))
            }
            IntegerNode::Binary(Op::Subtract, left, right) => {
                Some(SyntaxTerm::Subtract(operand(&left)?, operand(&right)?))
            }
            IntegerNode::Binary(Op::Multiply, left, right) => {
                Some(SyntaxTerm::Multiply(operand(&left)?, operand(&right)?))
            }
            IntegerNode::Negate(inner) => Some(SyntaxTerm::Negate(operand(&inner)?)),
            _ => None,
        }
    }

    /// The written expression among `written` that lowers to `term`, else,
    /// for the observation of a narrow value's widening, one that lowers to
    /// the narrow value's observation, the same value (rule W): the planner
    /// reads a native narrow comparison through its `int32` widenings
    /// (rule K8), whose observations are the narrow ones written. Each
    /// written expression is lowered at most once.
    fn spell_written_integer_observation(
        &self,
        term: &crate::kernel::SharedIntegerTerm,
        written: &[SyntaxTerm],
    ) -> Option<SyntaxTerm> {
        let mut observed = Vec::with_capacity(written.len());
        for expression in written {
            let probe = SyntaxProposition::Comparison {
                left: expression.clone(),
                operator: ComparisonOperator::LessEqual,
                right: SyntaxTerm::IntegerLiteral("0".into()),
            };
            // The probe of an exact observation lowers to its native
            // comparison, which is read back as the Integer one. Zero is the
            // probe's upper side because `0 <= v` of an unsigned `v` folds to
            // true.
            let Ok(lowered) = self.lower_integer_surface_proposition(&probe, "integer observation")
            else {
                continue;
            };
            let lowered =
                crate::kernel::machine_integer::comparison::integer_observations_of_native_comparison(&lowered)
                    .into_iter()
                    .next()
                    .unwrap_or(lowered);
            let Some((crate::kernel::IntegerComparisonOperator::LessEqual, [value, _], true)) =
                lowered.written_integer_comparison()
            else {
                continue;
            };
            if value.same_node(term) {
                return Some(expression.clone());
            }
            observed.push((expression, value));
        }
        // Only on a miss, and only a widening of a narrow value, is read
        // through: the observation the planner reads a native narrow
        // comparison by.
        let read = term.observation_value_reading()?;
        if !read
            .machine()
            .is_some_and(|narrow| narrow.ty().format().bits() < 32)
        {
            return None;
        }
        observed
            .into_iter()
            .find(|(_, value)| value.value_reading_or_self().same_node(&read))
            .map(|(expression, _)| expression.clone())
    }

    /// Spell the type range of each machine observation a `TypeRange` node
    /// of `certificate` cites, as `MIN <= to_integer(v)` or
    /// `to_integer(v) <= MAX`. The observation is spelled by a written
    /// `to_integer(...)` in the goal or a cited premise that lowers to it;
    /// `None` when one has no such spelling.
    fn spell_type_ranges(
        &self,
        certificate: &IntegerArithmeticPlan,
        written: &[SyntaxTerm],
    ) -> Result<Vec<SpelledBound>, crate::kernel::SharedIntegerTerm> {
        let wanted: Vec<(&crate::kernel::SharedIntegerTerm, bool)> = certificate
            .nodes
            .iter()
            .filter_map(|node| match node {
                IntegerArithmeticNode::TypeRange { value, upper, .. } => Some((value, *upper)),
                _ => None,
            })
            .collect();
        let mut spelled: Vec<(crate::kernel::SharedIntegerTerm, SyntaxTerm)> = Vec::new();
        let mut ranges = Vec::with_capacity(wanted.len());
        let mut operands = None;
        for (value, upper) in wanted {
            let Some(machine) = value.machine() else {
                return Err(value.clone());
            };
            let spelling = match spelled
                .iter()
                .find(|(observed, _)| observed.same_node(value))
            {
                Some((_, spelling)) => spelling.clone(),
                None => {
                    let Some(spelling) =
                        self.spell_integer_observation(value, written).or_else(|| {
                            self.spell_integer_observation(
                                value,
                                operands.get_or_insert_with(|| with_operation_operands(written)),
                            )
                        })
                    else {
                        return Err(value.clone());
                    };
                    spelled.push((value.clone(), spelling.clone()));
                    spelling
                }
            };
            let (min, max) = crate::kernel::machine_integer::range::observation_range(&machine);
            let bound = if upper {
                SyntaxProposition::Comparison {
                    left: spelling,
                    operator: ComparisonOperator::LessEqual,
                    right: surface_signed_integer_literal(&max),
                }
            } else {
                SyntaxProposition::Comparison {
                    left: surface_signed_integer_literal(&min),
                    operator: ComparisonOperator::LessEqual,
                    right: spelling,
                }
            };
            ranges.push((BoundSource::TypeRange, value.clone(), upper, bound));
        }
        Ok(ranges)
    }

    /// The spellings of the certificate's operation bounds and excluded
    /// type bounds, each spelled side by side from `written`, or `None` when
    /// one has no spelling. An operation's operand is spelled from the
    /// operation's own written spelling: `to_integer(a >> 32)` gives
    /// `to_integer(a)`. Work is one spelling per bound node.
    fn spell_derived_bounds(
        &self,
        certificate: &IntegerArithmeticPlan,
        premises: &[Proposition],
        written: &[SyntaxTerm],
    ) -> Option<Vec<SpelledBound>> {
        let mut bounds = Vec::new();
        let mut operands: Option<Vec<SyntaxTerm>> = None;
        for node in &certificate.nodes {
            let (source, value, upper, bound) = match node {
                IntegerArithmeticNode::OperationBound { value, upper, .. } => {
                    let machine = value.machine()?;
                    (
                        BoundSource::Operation,
                        value.clone(),
                        *upper,
                        crate::kernel::machine_integer::bounds::operation_bound(&machine, *upper)?,
                    )
                }
                IntegerArithmeticNode::ExcludedTypeBound { index, .. } => {
                    let bound = crate::kernel::proof::integer_arithmetic::excluded_type_bound(
                        premises.get(*index)?,
                    )?;
                    (
                        BoundSource::Excluded(*index),
                        crate::kernel::IntegerTerm::constant(BigInt::zero()).into(),
                        false,
                        bound,
                    )
                }
                _ => continue,
            };
            let Some((crate::kernel::IntegerComparisonOperator::LessEqual, [left, right], true)) =
                bound.written_integer_comparison()
            else {
                return None;
            };
            let operands = operands.get_or_insert_with(|| with_operation_operands(written));
            let left = self.spell_integer_observation(&left, operands)?;
            let right = self.spell_integer_observation(&right, operands)?;
            bounds.push((
                source,
                value,
                upper,
                SyntaxProposition::Comparison {
                    left,
                    operator: ComparisonOperator::LessEqual,
                    right,
                },
            ));
        }
        Some(bounds)
    }

    /// The premise raiser's spelling of a goal a search states, as
    /// `Proof::spelled_goal` spells a refined one, without its exemption for
    /// a smart tactic: the search writes a `have` of it.
    fn spelled_goal_for_search(&self, goal: &Proposition) -> Option<SyntaxProposition> {
        let recorded = (self).premise_surface_facts()?;
        crate::kernel::search::ProofSearch::available_surface_fact(self, recorded, goal).or_else(
            || {
                crate::kernel::search::ProofSearch::available_surface_fact(
                    self,
                    self.local_surface_facts(),
                    goal,
                )
            },
        )
    }

    /// Resolves one exact retained fact to a surface form that will lower
    /// back to that same kernel proposition when the selected proof step is
    /// checked. Historical locals are anchored before ordinary forms are
    /// considered, so a same-written newer state cannot be substituted.
    /// The fixed-state view against which a premise lookup is spelled: the
    /// focused branch's outcome data, the frontier's current state for a
    /// judgment stated mid-execution, or a fixed-state proof's own state.
    /// The last is a loop's `initialize` phase, a proof at the loop entry: it
    /// spells the contract's entry-state facts against function entry exactly
    /// as the same judgment stated in the function body does. A fixed-state
    /// proof whose state is its entry state (the same object) needs no such
    /// anchoring, and keeps its plain spellings.
    /// The fixed state premises are spelled against. Every proof state has
    /// one: an outcome, a proposition judged mid-execution, the execution
    /// frontier itself, or a fixed-state proof
    /// (`docs/internals/raise-lower-principle.md`).
    pub(super) fn premise_fixed_state_view(&self) -> Option<FixedStateOperationView<'_>> {
        self.outcome_fixed_state_view()
            .or_else(|| self.execution_proposition_fixed_state_view())
            .or_else(|| self.execution_frontier_fixed_state_view())
            .or_else(|| match self.context.as_ref() {
                ProofContext::FixedState(context)
                    if context.observation_environment.is_some()
                        || !std::ptr::eq(
                            context.fixed_state.pre_state,
                            context.fixed_state.state,
                        ) =>
                {
                    Some(self.fixed_state_operation_view(context))
                }
                _ => None,
            })
    }

    /// Searches the structured predecessor proof already expressible through
    /// the checked API. The goal itself fixes the value and upper bound, so
    /// this visits only selected equalities connected to that value and one
    /// exact upper-bound premise; it never tries every partially synthesizable
    /// context fact as a candidate step.
    /// The surface spelling of an exact fact, looked up as `close()` resolves
    /// the premises of a derivation it selected.
    fn unsigned_surface_fact(&self, kernel: &Proposition) -> Option<SyntaxProposition> {
        // A reconstructible spelling is not evidence that the fact is held.
        // In particular, a positive difference may need to be derived from
        // the unsigned guard before the predecessor lemma can use it.
        if !self.facts().contains(kernel) {
            return None;
        }
        match self.context.as_ref() {
            ProofContext::Pure(context) => {
                crate::kernel::search::ProofSearch::available_surface_fact(
                    self,
                    &context.theorem_context.surface_requirements,
                    kernel,
                )
            }
            ProofContext::FixedState(context) => {
                crate::kernel::search::ProofSearch::available_surface_fact(
                    self,
                    context.surface_propositions,
                    kernel,
                )
            }
            ProofContext::Execution(_) => {
                if let Some(data) = self.focused_outcome_data() {
                    crate::kernel::search::ProofSearch::available_surface_fact(
                        self,
                        &data.surface_propositions,
                        kernel,
                    )
                } else {
                    let execution = self.execution()?;
                    crate::kernel::search::ProofSearch::available_surface_fact(
                        self,
                        &execution.presentation.surface_propositions,
                        kernel,
                    )
                }
            }
        }
    }

    pub(super) fn solve_failure(&self) -> ClickError {
        // A range-loadability goal has a reason a reader can act on, in the
        // spelling they wrote it with. The lowered rendering below would show
        // them a byte span over an internal pointer name instead.
        if let Some(reason) = self.unproved_loadable_range_goal_reason() {
            return self
                .step_error(format!(
                    "`close()` failed for `{}`: {reason}",
                    self.claim_label()
                ))
                .with_proof_refusal(crate::surface::ProofRefusal::UnsuccessfulSearch);
        }
        // Name the goal as the user wrote it. Only a goal with no source
        // spelling falls back to the kind of check it makes, and that kind is
        // what was asked for, never a value it was found to have.
        let goal = self
            .surface_goal()
            .map(crate::surface::printing::authored_click_proposition)
            .filter(|source| !source.contains("__click_"))
            .map(|source| format!("`{source}`"))
            .or_else(|| {
                self.goal().map(|goal| match goal {
                    Proposition::And(_, _)
                    | Proposition::Or(_, _)
                    | Proposition::Implies(_, _)
                    | Proposition::ForAll { .. }
                    | Proposition::Exists { .. } => {
                        "a compound goal with no Click spelling".to_string()
                    }
                    Proposition::ConditionIs(condition, true) => format!(
                        "an internal {} goal with no Click spelling",
                        condition_kind(condition.producer_view())
                    ),
                    Proposition::ConditionIs(condition, false) => format!(
                        "the negation of an internal {} goal with no Click spelling",
                        condition_kind(condition.producer_view())
                    ),
                    _ => format!(
                        "the goal {}",
                        describe_pure_fact(goal, ParameterBinding::default())
                    ),
                })
            })
            .unwrap_or_else(|| "a goal that is not a proposition".into());
        self.step_error(format!(
            "`close()` failed for `{}`: could not establish {goal}{}",
            self.claim_label(),
            self.describe_goal_version_mismatch()
                .or_else(|| self.describe_goal_decided_false())
                .map(|mismatch| format!("\n  {mismatch}"))
                .unwrap_or_default(),
        ))
        .with_proof_refusal(crate::surface::ProofRefusal::UnsuccessfulSearch)
    }

    /// A goal whose reads all resolved to values, and that is false with
    /// them whatever else holds, is not merely unproved: it is refuted at
    /// this point. Saying so sends the reader to what was read, not to look
    /// for a missing fact. The one way such a goal still holds is a
    /// contradiction among the available facts, so the note names that
    /// route rather than claiming no fact can prove it.
    fn describe_goal_decided_false(&self) -> Option<String> {
        let Proposition::ConditionIs(condition, expected) = self.goal()? else {
            return None;
        };
        (crate::surface::checking::normalize_condition_without_assumptions(condition)
            == Some(!*expected))
        .then(|| {
            "it is false at this point: the values its reads resolve to here refute it, so it \
             holds only if the available facts contradict each other. If this path is \
             impossible, prove `false` from the facts that conflict, such as \
             `have false by { deduce(a, b); }`."
                .to_string()
        })
    }

    /// The one explanation for "the goal and an available fact spell alike
    /// and read different versions", which is what a `close()` over a term that
    /// reads memory most often fails on.
    pub(super) fn describe_goal_version_mismatch(&self) -> Option<String> {
        let goal = self.goal()?;
        let names = self
            .outcome_fixed_state_view()
            .or_else(|| self.execution_fixed_state_view());
        let (parameters, arguments) = names
            .as_ref()
            .map(|view| {
                (
                    view.parameter_binding.parameters,
                    view.parameter_binding.arguments,
                )
            })
            .unwrap_or((&[], &[]));
        if !crate::kernel::resource_tracker::reads_any_resource(goal) {
            return None;
        }
        let premises = self.facts().propositions().collect::<Vec<_>>();
        let binding = ParameterBinding::new(parameters, arguments);
        let Some((mut message, explanation)) =
            crate::surface::diagnostics::describe_proposition_version_mismatch_explained(
                goal,
                &premises,
                "the available fact was stated",
                binding,
                &self.scope_names(),
            )
        else {
            // No fact compares versions, but the goal may read a cell a
            // store on this path dropped because the store search missed.
            return self
                .store_separation_miss_for_goal(goal)
                .map(|(miss, _)| describe_recorded_store_separation_miss(&miss, self.facts()));
        };
        if let Some(miss) = self.store_separation_miss(&explanation) {
            message.push_str("\n  ");
            message.push_str(&describe_recorded_store_separation_miss(
                &miss,
                self.facts(),
            ));
        }
        Some(message)
    }

    /// The store-search miss this path retained for the store that stopped
    /// `explanation`'s walk at the cell it reads: the same written cell and
    /// the same dropped cell. It reads the path's bounded record only.
    pub(in crate::surface::proof) fn store_separation_miss(
        &self,
        explanation: &crate::kernel::resource_tracker::Explanation,
    ) -> Option<crate::surface::proof::proof_object::StoreSeparationMiss> {
        let (_, stop) = explanation.outcome.blocking_step()?;
        let crate::kernel::resource_tracker::Change::Store { pointer: written } = &stop.change
        else {
            return None;
        };
        let crate::kernel::resource_tracker::OwnedResource::Cell { pointer: read, .. } =
            &explanation.resource
        else {
            return None;
        };
        let execution = self.execution()?;
        execution
            .presentation
            .store_separation_misses
            .recent(MAX_RECORDED_STORE_SEPARATION_MISSES)
            .into_iter()
            .find(|miss| &miss.cell == read && &miss.store == written)
            .cloned()
    }

    /// The store-search miss for a cell `goal` reads, with the history
    /// explanation that ties the read to that miss's store: the read's last
    /// stretch of agreement ends at the store that dropped the cell. Only
    /// the reads of `goal` whose cell this path recorded a miss for are
    /// explained, each by one bounded history walk; diagnostics only.
    pub(in crate::surface::proof) fn store_separation_miss_for_goal(
        &self,
        goal: &Proposition,
    ) -> Option<(
        crate::surface::proof::proof_object::StoreSeparationMiss,
        crate::kernel::resource_tracker::Explanation,
    )> {
        use crate::kernel::resource_tracker::{Change, OwnedResource};
        let misses = self
            .execution()?
            .presentation
            .store_separation_misses
            .recent(MAX_RECORDED_STORE_SEPARATION_MISSES);
        if misses.is_empty() {
            return None;
        }
        crate::kernel::resource_tracker::reads_of_proposition(goal)
            .into_iter()
            .take(MAX_EXPLAINED_STORE_SEPARATION_READS)
            .find_map(|read| {
                let OwnedResource::Cell { pointer, .. } = &read.resource else {
                    return None;
                };
                let miss = misses.iter().find(|miss| &miss.cell == pointer)?;
                let explanation = crate::kernel::resource_tracker::explain_last_same(
                    read.resource.as_resource(),
                    &read.point,
                );
                let (_, stop) = explanation.outcome.blocking_step()?;
                matches!(&stop.change, Change::Store { pointer } if *pointer == miss.store)
                    .then(|| ((*miss).clone(), explanation))
            })
    }

    /// The disequality a store's index check reads for `forgotten`, spelled
    /// at this frontier from the two index words the store search compared
    /// (`surface_synthesis::synthesize_store_index_disequality`).
    pub(in crate::surface::proof) fn store_index_disequality_surface(
        &self,
        forgotten: &crate::kernel::search::store_separation::ForgottenStoreCell,
    ) -> Option<SyntaxProposition> {
        self.index_disequality_surface(
            &forgotten.store_index,
            &forgotten.cell_index,
            forgotten.format,
        )
    }

    /// `left != right` for two element index words compared in `format`,
    /// spelled at this frontier by
    /// `surface_synthesis::synthesize_store_index_disequality`: in a pure
    /// proof over its source names, at an execution frontier over its state
    /// with the frontier's recorded points and qualified sources in scope, as
    /// a requirement's spelling has them. Other contexts have none.
    pub(in crate::surface::proof) fn index_disequality_surface(
        &self,
        left: &crate::kernel::SharedMachineIntegerTerm,
        right: &crate::kernel::SharedMachineIntegerTerm,
        format: crate::kernel::MachineIntegerType,
    ) -> Option<SyntaxProposition> {
        match self.context.as_ref() {
            ProofContext::Pure(context) => {
                super::surface_synthesis::synthesize_store_index_disequality(
                    left.operand_view(),
                    right.operand_view(),
                    format,
                    ParameterBinding::new(&[], &[]),
                    &context.source_state,
                    &context.source_names,
                )
            }
            ProofContext::Execution(context) => {
                let execution = self.execution()?;
                let execution_view = execution.view();
                let _recorded_points =
                    super::surface_synthesis::SynthesisRecordedPointsScope::enter(
                        execution_view.recorded_states,
                    );
                let _qualified_sources = super::surface_synthesis::QualifiedSynthesisScope::enter(
                    execution_view.surface_propositions,
                );
                super::surface_synthesis::synthesize_store_index_disequality(
                    left.operand_view(),
                    right.operand_view(),
                    format,
                    context.parameter_binding(),
                    &execution.core.state,
                    &BTreeMap::new(),
                )
            }
            ProofContext::FixedState(_) => None,
        }
    }

    /// Continues one checked smart statement after its initial checked attempt
    /// has reported an unresolved requirement.  Keeping the refused result as
    /// an input makes the retry core directly testable without changing the
    /// production checked-step dispatch.
    /// A Surface spelling of `requirement` at this frontier that lowers back
    /// to it, chosen as the smart retry chooses one: the source-backed call
    /// clause first, with the caller's own predicate requirement unfolded when
    /// the call passes it through, then a synthesized spelling. `None` when
    /// neither lowers to the requirement.
    pub(in crate::surface::proof) fn requirement_surface(
        &self,
        requirement: &UnresolvedRequirement,
        step: &ProofStep,
    ) -> Result<Option<RequirementSpelling>, ClickError> {
        // A tactic that spelled its requirement where it created it is
        // stated that way, at any frontier.
        if let Some(surface) = &requirement.surface {
            return Ok(self
                .lower_surface_goal(surface, "tactic requirement")
                .is_ok_and(|lowered| lowered_covers_recorded_requirement(&lowered, requirement))
                .then(|| RequirementSpelling {
                    surface: surface.clone(),
                }));
        }
        // Reuse an exact recorded source by its proposition key. This keeps
        // proof-local binders and opaque function calls that structural
        // synthesis cannot reconstruct from C locals. A stale recorded source
        // is a spelling defect, not a reason to search other spellings.
        // Calls have their own authoritative source at this frontier. A
        // context fact's source may instead be relative to function entry.
        // Generated borrow separation already names its caller-side ranges.
        // Its call site restricts proof to entry, but supplies no source clause.
        let generated_separation = requirement.call_site.as_ref().is_some_and(|site| {
            if site.source_requirement_ordinal.is_some() {
                return false;
            }
            let mut condition = &requirement.proposition;
            while let Proposition::Implies(_, consequent) = condition {
                condition = consequent;
            }
            matches!(condition, Proposition::ResourceSeparate { .. })
        });
        let recorded = if requirement.call_site.is_none() || generated_separation {
            self.local_surface_facts()
                .recorded_requirement_surface(&requirement.proposition)
                .or_else(|| {
                    self.context_surface_propositions()?
                        .recorded_requirement_surface(&requirement.proposition)
                })
        } else {
            None
        };
        if let Some(surface) = recorded {
            let surface = self.anchor_shadowed_entry_slice_ranges(surface.clone(), requirement);
            let lowered = self
                .lower_surface_goal(&surface, "recorded tactic requirement")
                .map_err(|error| error.with_kind(crate::surface::ClickErrorKind::Internal))?;
            if !lowered_covers_recorded_requirement(&lowered, requirement) {
                return Err(self.step_error(format!(
                    "a recorded tactic requirement does not round-trip (report this as a bug)\nSurface form `{}`",
                    crate::surface::printing::source_click_proposition(&surface),
                )).with_kind(crate::surface::ClickErrorKind::Internal));
            }
            return Ok(Some(RequirementSpelling { surface }));
        }
        if requirement.call_site.is_none()
            && let Some(spelling) = literal_requirement_spelling(requirement)
        {
            return Ok(Some(spelling));
        }
        // Fixed-state and focused-outcome requirements can refer to reads
        // retained from an intermediate statement. Give their raiser the
        // same indexed historical names as ordinary facts and goals.
        let _binder_names = self.requirement_binder_name_scope();
        let spelling_view = self.premise_fixed_state_view();
        let _requirement_points = spelling_view.as_ref().map(|view| {
            super::surface_synthesis::SynthesisRecordedPointsScope::enter(
                view.fixed_state.recorded_states,
            )
        });
        let non_execution_surface = match self.context.as_ref() {
            ProofContext::Pure(context) => Some(
                super::surface_synthesis::synthesize_surface_proposition_with_bound_variable_names(
                    &requirement.proposition,
                    ParameterBinding::new(&[], &[]),
                    &context.source_state,
                    &context.source_names,
                ),
            ),
            ProofContext::FixedState(context) => Some(
                super::surface_synthesis::synthesize_surface_proposition_at_entry_and_post(
                    &requirement.proposition,
                    context.parameter_binding,
                    context.fixed_state.pre_state,
                    context.fixed_state.state,
                ),
            ),
            ProofContext::Execution(_) => self.outcome_fixed_state_view().map(|view| {
                let post = view.fixed_state.result.map_or_else(
                    || view.fixed_state.state.clone(),
                    |result| {
                        view.fixed_state.state.clone().with_retained_local(
                            crate::kernel::CONTRACT_RESULT,
                            result.to_stored().into_value(),
                        )
                    },
                );
                super::surface_synthesis::synthesize_surface_proposition_at_entry_and_post(
                    &requirement.proposition,
                    view.parameter_binding,
                    view.fixed_state.pre_state,
                    &post,
                )
            }),
        };
        if let Some(surface) = non_execution_surface {
            let surface = surface.ok_or_else(|| {
                self.step_error(
                    "a generated prerequisite has no Surface form (report this as a bug)",
                )
                .with_unresolved_requirement(&ProofObligation::verification_condition(
                    requirement.proposition.clone(),
                ))
                .with_kind(crate::surface::ClickErrorKind::Internal)
            })?;
            let lowered = self.lower_surface_goal(&surface, "proof definedness requirement")?;
            if !lowered_states_requirement(&lowered, requirement) {
                return Err(self.step_error(format!(
                    "a proof definedness requirement does not round-trip (report this as a bug)\nSurface form `{}`",
                    crate::surface::printing::source_click_proposition(&surface),
                )).with_kind(crate::surface::ClickErrorKind::Internal));
            }
            return Ok(Some(RequirementSpelling { surface }));
        }
        let ProofContext::Execution(context) = self.context.as_ref() else {
            return Ok(None);
        };
        let Some(execution) = self.execution() else {
            return Ok(None);
        };
        let execution_view = execution.view();
        let _recorded_points = super::surface_synthesis::SynthesisRecordedPointsScope::enter(
            execution_view.recorded_states,
        );
        let _qualified_sources = super::surface_synthesis::QualifiedSynthesisScope::enter(
            execution_view.surface_propositions,
        );
        let admit = |candidate: SyntaxProposition| {
            let candidate = self.anchor_shadowed_entry_slice_ranges(candidate, requirement);
            let lowered = self.lower_surface_goal(&candidate, "step obligation");
            match lowered {
                Ok(lowered) if lowered_states_requirement(&lowered, requirement) => Some(candidate),
                _ => None,
            }
        };
        // An `assert`'s false-path truthiness obligation (`0 == 1`) holds only
        // where that path is unreachable; at the pre-state, the requirement it
        // stands for is the asserted condition, which is what a proof shows.
        // Proving it there lets the step decide the assertion and prune the
        // false path; the step's own checking then confirms that it did.
        if let Some(condition) = &requirement.assertion_condition {
            let surface = self.asserted_condition_given_context(condition);
            return Ok(self
                .lower_surface_goal(&surface, "asserted condition")
                .is_ok()
                .then_some(RequirementSpelling { surface }));
        }
        if requirement.call_site.is_some() && !generated_separation {
            // A call requirement must retain its authoritative call source.
            // Synthesis may restate an admitted source, never replace missing
            // or mismatching call metadata.
            let Some(registry_surface) =
                source_backed_call_requirement_surface(requirement, step, execution, context)
            else {
                return Ok(literal_requirement_spelling(requirement));
            };
            let direct_caller =
                source_backed_direct_caller_requirement(requirement, step, execution, context);
            let candidate = match &direct_caller {
                Some((predicate_name, _)) => {
                    let unfolded = vec![predicate_name.clone()];
                    unfold_surface_predicates(
                        context.spec_definitions.predicates,
                        &registry_surface.proposition,
                        &unfolded,
                    )
                    .map_err(|message| self.step_error(message))?
                }
                None => registry_surface.proposition,
            };

            if let Some(surface) = admit(candidate) {
                return Ok(Some(RequirementSpelling { surface }));
            }
        }
        check_verification_deadline()?;
        // A requirement introduced in this execution names the function's
        // entry as goals and premises here do (`old(x.model)`): raise it with
        // the entry state the step's fixed-state view gives them.
        let entry = spelling_view
            .as_ref()
            .map(|view| view.fixed_state.pre_state);
        let synthesized = match entry {
            Some(entry) => {
                super::surface_synthesis::synthesize_surface_proposition_at_entry_and_post(
                    &requirement.proposition,
                    context.parameter_binding(),
                    entry,
                    &execution.core.state,
                )
            }
            None => synthesize_surface_proposition(
                &requirement.proposition,
                context.parameter_binding(),
                &execution.core.state,
            ),
        };
        Ok(synthesized
            .and_then(|surface| {
                // Synthesis spells a conjunction conjunct by conjunct, but one
                // conjunct's spelling can already state the whole requirement:
                // `defined(owner->len + 1)` over a read through a resource lowers
                // to the sum's overflow condition and the read's definedness, so
                // spelling the read's definedness again changes the lowering.
                let conjuncts = match &surface {
                    SyntaxProposition::And(left, right) => {
                        vec![left.as_ref().clone(), right.as_ref().clone()]
                    }
                    _ => Vec::new(),
                };
                admit(surface).or_else(|| conjuncts.into_iter().find_map(admit))
            })
            .map(|surface| RequirementSpelling { surface }))
    }

    /// Keep an incoming slice descriptor at function entry when a local
    /// shadows its name. Both the base and bounds belong to that scope.
    fn anchor_shadowed_entry_slice_ranges(
        &self,
        mut surface: SyntaxProposition,
        requirement: &UnresolvedRequirement,
    ) -> SyntaxProposition {
        let (
            SyntaxProposition::Separate { left, right },
            Proposition::ResourceSeparate {
                left: required_left,
                right: required_right,
            },
            Some(execution),
        ) = (&mut surface, &requirement.proposition, self.execution())
        else {
            return surface;
        };
        let Some((_, entry)) = &execution
            .presentation
            .recorded_states
            .entry_separation_sources
        else {
            return surface;
        };
        let source_at_entry = |resource: &Resource| {
            let Resource::Memory(range) = resource else {
                return None;
            };
            let segment = entry.ranges.get(range)?;
            // A slice parameter's range `bytes[0..bytes.len()]`, once a
            // local hides `bytes`, is the parameter's at entry.
            let ContractSegmentSurface::Range {
                end: SyntaxTerm::ProgramExpression(ProgramExpression::SliceLength(slice)),
                ..
            } = &segment.surface
            else {
                return None;
            };
            let ProgramExpression::Variable(name @ crate::kernel::BindingName::Named(_)) =
                slice.as_ref()
            else {
                return None;
            };
            execution
                .core
                .state
                .locals()
                .visible_local_declaration(name.source_name())
                .is_some()
                .then(|| ResourceSubject::At {
                    selector: ProgramPointSelector::ProgramPoint(ProgramPointRef {
                        region: CodeRegionRef::Function,
                        kind: ProgramPointKind::Entry,
                    }),
                    resource: Box::new(ResourceSubject::Memory(segment.clone())),
                })
        };
        if let Some(source) = source_at_entry(required_left) {
            *left = source;
        }
        if let Some(source) = source_at_entry(required_right) {
            *right = source;
        }
        surface
    }
}

/// How many resources `close()` opens for one C statement before it reports
/// the statement's refusal. A statement touches a bounded number of places,
/// and each opening must hold one of them.
const MAX_AUTO_OPENINGS_PER_STATEMENT: usize = 4;

/// How many forgotten cells the implicit tail tries to keep across one C
/// statement's stores. Each costs one `close()` of an index disequality.
const MAX_STORE_SEPARATIONS_PER_STATEMENT: usize = 4;

/// How many reads of one failed goal are compared with the path's
/// store-search misses.
const MAX_EXPLAINED_STORE_SEPARATION_READS: usize = 8;

/// How many store-search misses one execution path retains for its reports.
/// Recording stops at the cap; a report names only a miss it retained.
pub(in crate::surface::proof) const MAX_RECORDED_STORE_SEPARATION_MISSES: usize = 32;

/// How many available disequalities `close()` tries, in turn, as the fact an
/// assumed equality of its disequality goal contradicts.
const MAX_REFUTED_EQUALITY_PREMISES: usize = 4;

/// How many variables solve's bound selection visits from a goal's own
/// variables before it stops following bounds to further variables.
const MAX_BOUND_VARIABLES: usize = 8;

thread_local! {
    static ACTIVE_SOLVE_FALLBACKS: std::cell::Cell<u16> = const { std::cell::Cell::new(0) };
}

#[derive(Clone, Copy)]
enum SolveFallback {
    FunctionUnfold = 2,
    ConnectedFacts = 4,
    ArithmeticSubgoal = 8,
    StoredValue = 16,
    MatchArithmetic = 32,
    RefutedEquality = 64,
    ElementAddress = 128,
    GroundRecursion = 256,
}

/// A candidate can try the other fallback and descend through logical
/// structure, but cannot restart a fallback already evaluating that candidate.
/// The outer rewrite search still owns its equality chain and closing probes.
struct SolveFallbackScope(SolveFallback);

impl SolveFallbackScope {
    fn active(fallback: SolveFallback) -> bool {
        ACTIVE_SOLVE_FALLBACKS.with(|active| active.get() & fallback as u16 != 0)
    }

    fn enter(fallback: SolveFallback) -> Option<Self> {
        ACTIVE_SOLVE_FALLBACKS.with(|active| {
            let bit = fallback as u16;
            if active.get() & bit != 0 {
                return None;
            }
            active.set(active.get() | bit);
            Some(Self(fallback))
        })
    }
}

impl Drop for SolveFallbackScope {
    fn drop(&mut self) {
        ACTIVE_SOLVE_FALLBACKS.with(|active| active.set(active.get() & !(self.0 as u16)));
    }
}

/// The checked unfold and rewrite steps one constructor evaluation takes.
const CONSTRUCTOR_EVALUATION_FUEL: usize = 8;

/// The most levels one ground recursion evaluation takes.
const MAX_GROUND_RECURSION_LEVELS: usize = 1024;

/// The connected facts one constructor evaluation reads for constructor
/// equations once it is stuck.
const CONSTRUCTOR_EVALUATION_FACTS: usize = 16;

/// How deeply one upper-bound split may nest inside another's arms.
const MAX_UPPER_BOUND_SPLIT_DEPTH: usize = 2;

thread_local! {
    static UPPER_BOUND_SPLIT_DEPTH: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

struct UpperBoundSplitScope;

impl UpperBoundSplitScope {
    fn enter() -> Option<Self> {
        UPPER_BOUND_SPLIT_DEPTH.with(|depth| {
            (depth.get() < MAX_UPPER_BOUND_SPLIT_DEPTH).then(|| {
                depth.set(depth.get() + 1);
                UpperBoundSplitScope
            })
        })
    }
}

impl Drop for UpperBoundSplitScope {
    fn drop(&mut self) {
        UPPER_BOUND_SPLIT_DEPTH.with(|depth| depth.set(depth.get().saturating_sub(1)));
    }
}

/// How many recently recorded program points solve offers, beside function
/// entry, as the source of a transport of its goal.
const MAX_TRANSPORT_SOURCE_POINTS: usize = 8;

/// How many available upper bounds on a split pivot an upper-bound split
/// offers, in turn, as the headroom premise that keeps `pivot + 1` from
/// wrapping.
const MAX_INCREMENT_HEADROOM_PREMISES: usize = 4;

/// The direct logical closing steps, in their fixed order, whose kernel rule
/// can match the goal's outer connective. `close()` closes a conjunction
/// or disjunction from facts as well as a goal that is itself a fact, and
/// `enumerate` closes only a universal; on any other goal it is refused
/// before it reads a fact, so omitting it changes no outcome and saves
/// rendering the goal into a refusal once per candidate at every `intro`
/// level.
/// Whether context-free normalization proves a condition false: its other
/// polarity normalizes to true, the check `contradiction` makes.
fn normalization_refutes(proposition: &Proposition) -> bool {
    let Proposition::ConditionIs(condition, value) = proposition else {
        return false;
    };
    crate::kernel::proof::fact_reasoning::normalizes_context_free_leaf(&Proposition::condition_is(
        condition.clone(),
        !value,
    ))
}

fn direct_logical_candidates(goal: Option<&Proposition>) -> Vec<ProofStep> {
    let mut steps = vec![ProofStep::CloseByFact];
    // Without a proposition goal, keep both candidate refusals in the trace.
    if matches!(goal, Some(Proposition::ForAll { .. }) | None) {
        steps.push(ProofStep::Enumerate);
    }
    steps
}

/// Whether the goal is one or more implications or universals over a
/// conjunction, which the direct logical closer introduces but cannot split.
fn conjunction_under_binders(goal: Option<&Proposition>) -> bool {
    let mut current = match goal {
        Some(Proposition::Implies(_, body) | Proposition::ForAll { body, .. }) => body.as_ref(),
        _ => return false,
    };
    loop {
        match current {
            Proposition::And(_, _) => return true,
            Proposition::Implies(_, body) | Proposition::ForAll { body, .. } => {
                current = body.as_ref()
            }
            _ => return false,
        }
    }
}

/// The existential witness closer is reserved for the source-backed range
/// slice.  In particular, a generated overflow guard (as in `string::readable`)
/// remains on the dynamic state-transport route.  The worklist is bounded
/// because this predicate is part of smart closure dispatch.
fn quantified_external_range_goal(goal: &Proposition) -> bool {
    const MAX_NODES: usize = 4096;
    let mut work = vec![goal];
    let mut visited = 0usize;
    let mut saw_range = false;
    while let Some(current) = work.pop() {
        visited = visited.saturating_add(1);
        crate::instrumentation::record_deterministic_work(1);
        if check_verification_deadline().is_err() {
            return false;
        }
        if visited > MAX_NODES {
            return false;
        }
        match current {
            Proposition::MemoryLoadable { base, .. }
                if matches!(base.base, crate::kernel::AddressBase::ExternalArgument) =>
            {
                saw_range = true;
            }
            Proposition::ConditionIs(field, _)
                if matches!(
                    field.producer_view().overflow(),
                    Some((MachineIntegerType::Int32, OverflowOperation::Add, _))
                ) =>
            {
                return false;
            }
            Proposition::And(left, right)
            | Proposition::Or(left, right)
            | Proposition::Implies(left, right) => {
                work.push(right);
                work.push(left);
            }
            Proposition::Not(body)
            | Proposition::ForAll { body, .. }
            | Proposition::Exists { body, .. } => work.push(body),
            Proposition::MemoryLoadable { .. } => return false,
            Proposition::ConditionIs(_, _) => {}
            _ => return false,
        }
    }
    saw_range
}

/// Compare retained-have round-trip forms while applying the kernel's load
/// naming law to condition leaves. The lockstep worklist keeps this path
/// iterative and bounded and never clones an entire proposition tree.
/// Whether a lowered proposition states `requirement`: exactly, up to
/// canonical condition loads, or as the consequent left under the guards
/// lowering put in front of it (generated arithmetic guards and path-fact
/// guards, which no Surface connective spells). Proving that consequent is
/// enough for the retried step, whose kernel check still sees the guard.
impl<'a> Proof<'a> {
    /// An asserted condition as the pre-state proof states it: a disjunct
    /// whose negation the context states exactly is dropped, so `rhs == 0 or
    /// x <= MAX / rhs` under `rhs != 0` is `x <= MAX / rhs`. The step's false
    /// path then carries the negation of what was proved, and is pruned by
    /// the exact conflict check. Each disjunct is one exact lookup.
    fn asserted_condition_given_context(&self, condition: &ProgramExpression) -> SyntaxProposition {
        let surface = asserted_condition_proposition(condition);
        let mut disjuncts = Vec::new();
        let mut pending = vec![surface.clone()];
        while let Some(next) = pending.pop() {
            match next {
                SyntaxProposition::Or(left, right) => {
                    pending.push(*right);
                    pending.push(*left);
                }
                other => disjuncts.push(other),
            }
        }
        if disjuncts.len() < 2 {
            return surface;
        }
        let assumptions = self.facts().assumptions();
        let refuted = |disjunct: &SyntaxProposition| {
            self.lower_surface_goal(disjunct, "asserted condition disjunct")
                .ok()
                .is_some_and(|lowered| {
                    let negated = match lowered {
                        Proposition::ConditionIs(condition, value) => {
                            Proposition::condition_is(condition, !value)
                        }
                        other => Proposition::Not(Box::new(other)),
                    };
                    assumptions.states_required_goal(&negated)
                })
        };
        let kept = disjuncts
            .into_iter()
            .filter(|disjunct| !refuted(disjunct))
            .collect::<Vec<_>>();
        kept.into_iter()
            .reduce(|left, right| SyntaxProposition::Or(Box::new(left), Box::new(right)))
            .unwrap_or(surface)
    }

    /// Whether `lowered`, a written proposition, states `requirement`. An
    /// `assert`'s truthiness obligation is stated by the asserted condition,
    /// as written or as [`Self::asserted_condition_given_context`] narrows
    /// it, which is how `requirement_surface` spells it.
    pub(in crate::surface::proof) fn written_states_requirement(
        &self,
        lowered: &Proposition,
        requirement: &UnresolvedRequirement,
    ) -> bool {
        let Some(condition) = &requirement.assertion_condition else {
            return lowered_states_requirement(lowered, requirement);
        };
        [
            asserted_condition_proposition(condition),
            self.asserted_condition_given_context(condition),
        ]
        .iter()
        .any(|surface| {
            self.lower_surface_goal(surface, "asserted condition")
                .is_ok_and(|spelled| propositions_match_after_canonical_loads(&spelled, lowered))
        })
    }
}

/// The Surface proposition that a C condition is true: its comparisons and
/// logical connectives as written, and any other operand as `e != 0`.
fn asserted_condition_proposition(condition: &ProgramExpression) -> SyntaxProposition {
    let comparison = |left: &ProgramExpression, operator, right: &ProgramExpression| {
        SyntaxProposition::Comparison {
            left: SyntaxTerm::ProgramExpression(left.clone()),
            operator,
            right: SyntaxTerm::ProgramExpression(right.clone()),
        }
    };
    match condition {
        ProgramExpression::Cast {
            expression,
            integer_mode: crate::kernel::IntegerCastMode::BoolValue,
            ..
        } => asserted_condition_proposition(expression),
        ProgramExpression::And(left, right) => SyntaxProposition::And(
            Box::new(asserted_condition_proposition(left)),
            Box::new(asserted_condition_proposition(right)),
        ),
        ProgramExpression::Or(left, right) => SyntaxProposition::Or(
            Box::new(asserted_condition_proposition(left)),
            Box::new(asserted_condition_proposition(right)),
        ),
        ProgramExpression::Not(inner) => {
            SyntaxProposition::Not(Box::new(asserted_condition_proposition(inner)))
        }
        ProgramExpression::Equal(left, right) => comparison(left, ComparisonOperator::Equal, right),
        ProgramExpression::NotEqual(left, right) => {
            comparison(left, ComparisonOperator::NotEqual, right)
        }
        ProgramExpression::LessThan(left, right) => {
            comparison(left, ComparisonOperator::LessThan, right)
        }
        ProgramExpression::LessEqual(left, right) => {
            comparison(left, ComparisonOperator::LessEqual, right)
        }
        ProgramExpression::GreaterThan(left, right) => {
            comparison(left, ComparisonOperator::GreaterThan, right)
        }
        ProgramExpression::GreaterEqual(left, right) => {
            comparison(left, ComparisonOperator::GreaterEqual, right)
        }
        other => comparison(
            other,
            ComparisonOperator::NotEqual,
            &ProgramExpression::value(int32(0)),
        ),
    }
}

/// A completely evaluated obligation still goes through an ordinary proof.
/// Prefer its authoritative source when one exists; this literal is the
/// complete source for an evaluated inlined call without an outer source clause.
fn literal_requirement_spelling(
    requirement: &UnresolvedRequirement,
) -> Option<RequirementSpelling> {
    let (value, polarity) = requirement.proposition.literal_condition()?;
    if requirement.assertion_condition.is_some() {
        return None;
    }
    // The `bool` literal lowers to exactly this constant condition; a closed
    // comparison such as `0 == 1` is retained by lowering instead.
    let literal = SyntaxProposition::Value(crate::surface::bool_literal(value));
    Some(RequirementSpelling {
        surface: if polarity {
            literal
        } else {
            SyntaxProposition::Not(Box::new(literal))
        },
    })
}

// A recorded source was already selected by its exact proposition key. It
// may state evaluation guards together with that proposition. This is not
// the matcher that chooses among a tactic's written `requires` clauses:
// proving a trivial goal cannot identify which clause the author selected.
fn lowered_covers_recorded_requirement(
    lowered: &Proposition,
    requirement: &UnresolvedRequirement,
) -> bool {
    lowered_states_requirement(lowered, requirement)
        || crate::kernel::listed_premise_holds(&requirement.proposition, |part| {
            crate::kernel::proof::fact_reasoning::exact_fact_contains_conjunct(lowered, part)
        })
}

pub(super) fn lowered_states_requirement(
    lowered: &Proposition,
    requirement: &UnresolvedRequirement,
) -> bool {
    if propositions_match_after_canonical_loads(lowered, &requirement.proposition)
        // A resource spelling includes its formation prerequisites. Proving
        // that complete conjunction proves the selected exact requirement;
        // never discard the extra goals or consult ambient facts here.
        || (matches!(requirement.proposition, Proposition::ResourceSeparate { .. } | Proposition::ResourceContains { .. })
            && crate::kernel::proof::fact_reasoning::exact_fact_contains_conjunct(
                lowered,
                &requirement.proposition,
            ))
        || (requirement
            .call_site
            .as_ref()
            .is_some_and(|site| {
                site.source_requirement_ordinal.is_some() || site.initialization_clause.is_some()
            })
            && quantified_read_definedness_covers(lowered, &requirement.proposition))
    {
        return true;
    }
    let mut target = &requirement.proposition;
    for introduction in &requirement.introductions {
        if !matches!(
            introduction,
            crate::kernel::LoweringIntroduction::ObligationGuard
                | crate::kernel::LoweringIntroduction::PathFactGuard
        ) {
            break;
        }
        let Proposition::Implies(_, consequent) = target else {
            break;
        };
        target = consequent;
        if propositions_match_after_canonical_loads(lowered, target) {
            return true;
        }
    }
    false
}

/// A callee's pointer parameter is already a value. Substituting a caller
/// argument that loads a pointer into `defined(p[k])` also checks those
/// argument loads. Proving all the checks proves the callee's read check
/// under the very same quantifier and guard.
fn quantified_read_definedness_covers(written: &Proposition, required: &Proposition) -> bool {
    let Proposition::ForAll { body, .. } = required else {
        return false;
    };
    if !matches!(body.as_ref(), Proposition::Implies(_, read)
        if matches!(read.as_ref(), Proposition::MemoryReadDefined { .. }))
    {
        return false;
    }
    let Proposition::ForAll {
        name,
        var,
        sort,
        body,
    } = written
    else {
        return false;
    };
    let Proposition::Implies(guard, checks) = body.as_ref() else {
        return false;
    };
    let mut read = checks.as_ref();
    while let Proposition::And(argument_load, rest) = read {
        crate::instrumentation::record_deterministic_work(1);
        if !matches!(
            argument_load.as_ref(),
            Proposition::MemoryReadDefined { .. }
        ) {
            return false;
        }
        read = rest;
    }
    matches!(read, Proposition::MemoryReadDefined { .. })
        && propositions_are_alpha_equal(
            &Proposition::ForAll {
                name: name.clone(),
                var: *var,
                sort: sort.clone(),
                body: Box::new(Proposition::Implies(guard.clone(), Box::new(read.clone()))),
            },
            required,
        )
}

// The selected source and requirement can use native or retained comparisons.
// Compare their normalized direction and canonical read operands, without
// exporting a retained arithmetic tree or consulting the proof context.
fn same_canonical_word_comparison(left: &Proposition, right: &Proposition) -> bool {
    use crate::kernel::machine_integer::{Relation, comparison::comparison_field_view};
    use crate::kernel::proof::signed_arithmetic::SignedArithmeticAtom as Atom;
    let (Proposition::ConditionIs(a, av), Proposition::ConditionIs(b, bv)) = (left, right) else {
        return false;
    };
    let (Some(a), Some(b)) = (
        comparison_field_view(a.producer_view(), *av),
        comparison_field_view(b.producer_view(), *bv),
    ) else {
        return false;
    };
    if a.format.format().bits() != 32 || b.format.format().bits() != 32 || a.relation != b.relation
    {
        return false;
    }
    let equality = matches!(a.relation, Relation::Equal | Relation::NotEqual);
    if !equality && a.format != b.format {
        return false;
    }
    let atoms = |view: &crate::kernel::machine_integer::comparison::NativeComparisonView<'_>| {
        view.operands
            .each_ref()
            .map(|v| Atom::from_canonical_operand(v.operand_view()))
    };
    let ([Some(al), Some(ar)], [Some(bl), Some(br)]) = (atoms(&a), atoms(&b)) else {
        return false;
    };
    al == bl && ar == br || equality && al == br && ar == bl
}

// Null comparisons may lower with the null operand on the other side.
// Both operands must name the same canonical addresses at the same polarity.
fn same_reversed_address_comparison(left: &Proposition, right: &Proposition) -> bool {
    let (Proposition::ConditionIs(a, av), Proposition::ConditionIs(b, bv)) = (left, right) else {
        return false;
    };
    av == bv
        && matches!(
            (a.producer_view().pointer_addresses(), b.producer_view().pointer_addresses()),
            (Some([a1, a2]), Some([b1, b2])) if a1.syntax_equal(&b2) && a2.syntax_equal(&b1)
        )
}

pub(super) fn propositions_match_after_canonical_loads(
    left: &Proposition,
    right: &Proposition,
) -> bool {
    const MAX_NODES: usize = 4096;
    let mut work = vec![(left, right)];
    let mut visited = 0usize;
    while let Some((left, right)) = work.pop() {
        visited = visited.saturating_add(1);
        if visited > MAX_NODES {
            return false;
        }
        match (left, right) {
            (Proposition::And(left, right), Proposition::And(other_left, other_right))
            | (Proposition::Or(left, right), Proposition::Or(other_left, other_right))
            | (Proposition::Implies(left, right), Proposition::Implies(other_left, other_right)) => {
                work.push((right, other_right));
                work.push((left, other_left));
            }
            (Proposition::Not(body), Proposition::Not(other_body)) => {
                work.push((body, other_body));
            }
            // A constant condition and a closed literal comparison, which
            // lowering retains as written, match by the truth they state.
            (Proposition::ConditionIs(left, expected), Proposition::ConditionIs(right, other))
                if let (Some(left_value), Some(right_value)) = (
                    closed_condition_value(left.operand_view()),
                    closed_condition_value(right.operand_view()),
                ) =>
            {
                if (left_value == *expected) != (right_value == *other) {
                    return false;
                }
            }
            (Proposition::ConditionIs(_, _), Proposition::ConditionIs(_, _)) => {
                let left = crate::kernel::canonical_condition_fact(left);
                let right = crate::kernel::canonical_condition_fact(right);
                if !propositions_are_alpha_equal(&left, &right)
                    && !same_canonical_word_comparison(&left, &right)
                    && !same_reversed_address_comparison(&left, &right)
                {
                    return false;
                }
            }
            (
                Proposition::MemoryLoadable {
                    memory: lm,
                    base: lb,
                    bytes: ln,
                    wide: lw,
                    ..
                },
                Proposition::MemoryLoadable {
                    memory: rm,
                    base: rb,
                    bytes: rn,
                    wide: rw,
                    ..
                },
            ) => {
                let left = crate::kernel::pointer_read_over_immediate_store(lb);
                let right = crate::kernel::pointer_read_over_immediate_store(rb);
                if lm != rm
                    || ln != rn
                    || lw != rw
                    || left.as_ref().unwrap_or(lb) != right.as_ref().unwrap_or(rb)
                {
                    return false;
                }
            }
            _ => {
                if !propositions_are_alpha_equal(left, right) {
                    return false;
                }
            }
        }
    }
    true
}

use crate::kernel::machine_integer::comparison::closed_condition_value;

#[test]
fn literal_requirement_matching_respects_both_truth_and_polarity() {
    for value in [false, true] {
        for polarity in [false, true] {
            let requirement = Proposition::condition_is(
                crate::kernel::StoredConditionTerm::constant(value),
                polarity,
            );
            for written in [false, true] {
                let spelling = Proposition::condition_is(
                    crate::kernel::StoredConditionTerm::constant(written),
                    true,
                );
                assert_eq!(
                    propositions_match_after_canonical_loads(&spelling, &requirement),
                    written == (value == polarity),
                );
            }
        }
    }
}

fn source_backed_refusal(
    error: &ClickError,
    current_memory: &crate::kernel::SymbolicMemory,
) -> Result<bool, ClickError> {
    let Some(requirement) = error.unresolved_requirement() else {
        return Ok(false);
    };
    let Some(site) = requirement.call_site.as_ref() else {
        return Ok(false);
    };
    if crate::kernel::MemoryStateIdentity::of(current_memory) != site.source_memory_state {
        return Ok(false);
    }
    source_backed_requirement_is_supported(
        &requirement.proposition,
        site.source_requirement_ordinal,
        site.source_requirement_is_state_independent,
        site.source_load_state,
    )
}

/// Recover the written source clause that produced one unresolved call
/// requirement.  This is deliberately a narrow, fail-closed lookup: the
/// carrier's callee, interface, source ordinal, argument expressions, and
/// frontier memory identity all have to agree before a source form is
/// admitted to the retained-have retry.
struct SourceBackedCallSurface {
    arguments: Vec<ProgramExpression>,
    source_proposition: SyntaxProposition,
    proposition: SyntaxProposition,
}

/// Validate the carrier against the current concrete call before any source
/// declaration is consulted.  The returned owned call is deliberately small:
/// the statement splitter does not expose borrowed argument storage.
/// The Surface form of a call's argument: a program's constructor of a
/// `spec enum`, such as the `List<VarArg>` a variadic call passes, is that
/// constructor, each field the source argument it holds.
fn source_call_argument_surface(
    argument: &ProgramExpression,
    function: &crate::languages::interface::ImportedFunction,
) -> SyntaxTerm {
    if let ProgramExpression::EnumConstruct {
        enum_type,
        variant,
        fields,
    } = argument
        && let Some(algebraic_type) =
            crate::surface::AlgebraicTypeApplication::of_enum_interface_type(
                InterfaceType::Parameter(*enum_type),
            )
    {
        return SyntaxTerm::AlgebraicConstructor {
            algebraic_type,
            variant: variant.clone(),
            arguments: fields
                .iter()
                .map(|field| source_call_argument_surface(field, function))
                .collect(),
        };
    }
    // A call can pass a local record by reference using a scalar pointer
    // cast of its storage, repeated by Rust reborrows. Restore the declared
    // record type so a field in the requirement still names the same subobject
    // after parsing.
    if let ProgramExpression::Cast {
        expression,
        target_type: crate::kernel::ProgramType::Int32Pointer,
        integer_mode: crate::kernel::IntegerCastMode::Standard,
        pointee_struct: None,
        pointee_struct_size: _,
        pointee_volatile: false,
        pointee_constant: false,
        explicit_qualification: false,
    } = without_repeated_cast(argument)
        && let ProgramExpression::Variable(binding) = expression.as_ref()
        && let Some(record) = function.local_struct_values().get(binding)
    {
        return SyntaxTerm::ProgramExpression(
            crate::kernel::program_expression::cast_with_pointee_qualifiers_and_struct(
                super::surface_synthesis::source_c_argument(expression),
                crate::kernel::ProgramType::Int32Pointer,
                false,
                false,
                Some(record.clone()),
            ),
        );
    }
    SyntaxTerm::ProgramExpression(super::surface_synthesis::source_c_argument(argument))
}

fn source_backed_call_requirement_surface(
    requirement: &UnresolvedRequirement,
    step: &ProofStep,
    execution: &ExecutionProofState,
    context: &ExecutionProofContext<'_>,
) -> Option<SourceBackedCallSurface> {
    let source = requirement.call_site.as_ref()?;
    let source_ordinal = source.source_requirement_ordinal;
    if source_ordinal.is_none() && source.initialization_clause.is_none() {
        return None;
    }
    let site = source.site.as_ref();

    if crate::kernel::MemoryStateIdentity::of(execution.core.state.memory())
        != site.source_memory_state
    {
        return None;
    }

    let source_registry = context.function_source_registry();
    let ordinary_source = match &site.reference_binding {
        Some(binding) => source_registry.reference_binding(binding),
        None => source_registry.ordinary_function(site.callee.as_ref()),
    };
    if let ProofStep::UserTactic(application) = step {
        if application.callee() != site.callee
            || application.arguments().len() != site.source_arguments.len()
        {
            return None;
        }
    } else {
        // Confirm that the refused operation is still the exact source call that
        // generated this carrier. This protects retries after a caller has been
        // moved to a different frontier, and keeps source arguments authoritative
        // rather than reconstructing them from a reduced state.
        let (_, _, statement, _) = next_top_level_statement_from_frontier_position(
            execution.view(),
            &execution.core.state,
            context.function,
            context.arguments,
            context.claim_label.printed(),
            context.tactic_index,
            "smart retained-have call source",
        )
        .ok()?;
        // A call made while a C++ local with a destructor lives carries that
        // destructor for its exceptional exit; the call is its body.
        let mut statement = &statement;
        while let ProgramStatement::UnwindCleanup { body, .. } = statement {
            statement = body;
        }
        let (callee, arguments) = match statement {
            ProgramStatement::Call {
                reference_binding: Some(binding),
                arguments,
                ..
            } if site.reference_binding.as_ref() == Some(&binding.contract) => {
                (&site.callee, arguments)
            }
            ProgramStatement::Call {
                reference_binding: Some(_),
                ..
            } => return None,
            ProgramStatement::Call {
                function_name,
                arguments,
                ..
            }
            | ProgramStatement::CallConstruct {
                function_name,
                arguments,
                ..
            }
            | ProgramStatement::CallResult {
                function_name,
                arguments,
                ..
            } => (function_name, arguments),
            _ => return None,
        };
        // Named callback application records the selected contract name as both
        // callee and interface, while the C statement names the callback
        // expression.  This is the one authorized alias for an indirect call;
        // every other carrier must name the exact current C callee.
        let named_interface_alias =
            site.callee.as_str() == site.interface.as_ref() && ordinary_source.is_none();
        let source_callee = site.source_callee.as_deref().unwrap_or(&site.callee);
        match step {
            ProofStep::StepContract(_) => {
                // A named callback interface still belongs to the exact C call
                // that produced the refusal.  The selected named-contract alias
                // above is the only indirect representation that may differ.
                if callee != source_callee && !named_interface_alias {
                    return None;
                }
            }
            ProofStep::StepCall(transport) if transport.is_named_contract() => {
                if callee != source_callee && !named_interface_alias {
                    return None;
                }
            }
            ProofStep::StepCall(_) => {
                // StepCall is the concrete-call operation: both the C symbol and
                // the selected interface must be the carrier's concrete callee.
                if callee != source_callee || site.interface.as_ref() != site.callee {
                    return None;
                }
            }
            ProofStep::Step | ProofStep::StepBind(_) => {
                // Even an indirect callback must retain the exact function-pointer
                // expression named by the carrier before routing through its
                // selected interface, except for the named-contract alias above.
                if callee != source_callee && !named_interface_alias {
                    return None;
                }
            }
            _ => return None,
        }
        if arguments.as_slice()
            != site
                .source_invocation_arguments
                .as_ref()
                .unwrap_or(&site.source_arguments)
                .as_slice()
        {
            return None;
        }
    }
    let arguments = site.source_arguments.as_ref().clone();
    let expected_interface = match step {
        ProofStep::UserTactic(application) => application.callee(),
        ProofStep::StepContract(application) => application.name.as_str(),
        ProofStep::StepCall(transport) if transport.is_named_contract() => transport.callee(),
        ProofStep::Step | ProofStep::StepBind(_) | ProofStep::StepCall(_) => {
            site.interface.as_ref()
        }
        _ => return None,
    };
    if site.interface.as_ref() != expected_interface {
        return None;
    }

    let use_named_interface = matches!(step, ProofStep::StepContract(_))
        || matches!(step, ProofStep::StepCall(transport) if transport.is_named_contract())
        || site.interface.as_ref() != site.callee.as_str()
        || (ordinary_source.is_none() && source.initialization_clause.is_none());

    // Ordinary C calls use the file-scoped registry keyed by the carrier's
    // callee. Named callback and StepContract interfaces instead resolve by
    // their interface name. Both paths index directly by the checked source
    // ordinal; resources, generated clauses, and out-of-range entries fail
    // closed without consulting ambient/project facts.
    // The by-value aggregate parameters of an ordinary callee: the caller
    // copies each argument into a parameter object before the call, and its
    // contract reads that object, which `R.parameter(name)` names.
    let mut aggregate_parameters = BTreeSet::new();
    let (source_parameter_names, source_parameter_types, source_proposition) =
        if use_named_interface {
            let definition = context
                .spec_definitions
                .predicates
                .contract_definition(source.interface.as_ref());
            let definition = definition?;
            let requirement = definition
                .function_block()
                .requires()
                .get(source_ordinal?)?;
            let parameters = definition.function_block().signature().parameters();
            (
                parameters
                    .iter()
                    .map(|parameter| {
                        crate::surface::surface_parameter_binding(&parameter.binding_name())
                    })
                    .collect::<Vec<_>>(),
                parameters
                    .iter()
                    .map(|parameter| {
                        parameter
                            .click_type()
                            .interface_type()
                            .map(InterfaceType::to_kernel_type)
                    })
                    .collect::<Vec<_>>(),
                requirement.proposition()?.clone(),
            )
        } else {
            let function = match &site.reference_binding {
                Some(binding) => context
                    .function_environment
                    .get_reference_binding_function(binding),
                None => context
                    .function_environment
                    .get_function(site.callee.as_ref()),
            }?;
            let proposition = if let Some(index) = source.initialization_clause {
                let segment = function
                    .resource_requires()
                    .get(index)?
                    .term()
                    .memory_segment()?;
                let byte_result = initialized_byte_call_result(
                    segment,
                    function,
                    &site.source_arguments,
                    execution,
                    context,
                );
                initialized_byte_range_surface(segment, byte_result)
            } else {
                match ordinary_source?.get(source_ordinal?)? {
                    FunctionRequirementSource::Proposition(proposition) => proposition.clone(),
                    FunctionRequirementSource::LoadableSegment(segment) => {
                        SyntaxProposition::Loadable {
                            segment: segment.clone(),
                        }
                    }
                }
            };
            aggregate_parameters.extend(
                function
                    .parameters()
                    .iter()
                    .filter(|parameter| parameter.aggregate_layout().is_some())
                    .map(|parameter| parameter.name().to_string()),
            );
            (
                function
                    .parameters()
                    .iter()
                    .map(|parameter| {
                        crate::surface::surface_parameter_binding(parameter.binding_name())
                    })
                    .collect::<Vec<_>>(),
                function
                    .parameters()
                    .iter()
                    .map(|parameter| Some(parameter.program_type()))
                    .collect::<Vec<_>>(),
                proposition,
            )
        };

    let value_parameter_count = if use_named_interface {
        site.value_arguments.len()
    } else {
        0
    };
    if source_parameter_names.len() != site.source_arguments.len() + value_parameter_count {
        return None;
    }
    let mut substitutions = source_parameter_names
        .iter()
        .zip(&source_parameter_types)
        .zip(site.source_arguments.iter())
        .enumerate()
        .map(|(index, ((parameter, parameter_type), argument))| {
            // An identity cast of a caller parameter is that parameter: the
            // surface names it as the caller's own requirement does, with the
            // C-string bridge elaborated as its explicit byte view.
            let argument = if let ProofStep::UserTactic(application) = step {
                let argument = application.arguments()[index].clone();
                // The call supplies a machine type to its argument arithmetic.
                // In a printed comparison that arithmetic defaults to Integer.
                if let Some(ty) = *parameter_type
                    && MachineIntegerType::from_program_type(ty).is_some()
                    && crate::surface::parser::has_arithmetic_spine(&argument)
                {
                    native_machine_operand(argument, ty)
                } else {
                    argument
                }
            } else if source.initialization_clause.is_some()
                && let ProgramExpression::StepResult { step, .. } = argument
                && let Some(region) = context.constants.source_layout.step_region(*step)
            {
                SyntaxTerm::RegionResult(CodeRegionRef::Region(region))
            } else {
                match caller_parameter_through_identity_cast(
                    argument,
                    context.parsed_function.parameters(),
                    &execution.core.state,
                ) {
                    Some(slot) => caller_parameter_as_argument(
                        &context.parsed_function.parameters()[slot],
                        *parameter_type,
                    ),
                    None => caller_embedded_record_argument(argument, context.parsed_function)
                        .unwrap_or_else(|| {
                            source_call_argument_surface(argument, context.parsed_function)
                        }),
                }
            };
            (parameter.clone(), argument)
        })
        .collect::<BTreeMap<_, _>>();
    if !aggregate_parameters.is_empty() {
        // A by-value aggregate parameter the caller copied into a prepared
        // object is that object, `R.parameter(name)` at the call's region.
        // One the call receives as it is, such as a moved Rust local, keeps
        // the argument's own spelling.
        for (parameter, argument) in source_parameter_names
            .iter()
            .zip(site.source_arguments.iter())
        {
            let name = parameter.to_string();
            if !aggregate_parameters.contains(&name) {
                continue;
            }
            let Some((region, prepared, _)) = prepared_argument_binding(argument)
                .and_then(|object| context.constants.source_layout.prepared_parameter(object))
            else {
                continue;
            };
            if prepared != name {
                return None;
            }
            substitutions.insert(
                parameter.clone(),
                SyntaxTerm::RegionParameter { region, name },
            );
        }
    }
    let written_values = match step {
        ProofStep::StepCall(transport) => transport
            .value_arguments()
            .iter()
            .map(|(name, value)| (name.as_str(), value))
            .collect::<BTreeMap<_, _>>(),
        _ => BTreeMap::new(),
    };
    // Value parameters belong to the selected contract application, not the
    // C argument list. Use the exact held-term index (one selected name),
    // or the value's literal; do not enumerate aliases or ambient facts.
    for (name, value) in site.value_arguments.iter() {
        let expression = if let Some(written) = written_values.get(name.as_str()) {
            (*written).clone()
        } else if value
            .value()
            .written_machine()
            .is_some_and(|(format, word)| super::resources::is_requirement_literal(format, word))
        {
            SyntaxTerm::ProgramExpression(ProgramExpression::value(value.clone()))
        } else {
            let (format, term) = value.value().written_machine()?;
            if !matches!(
                format,
                MachineIntegerType::Int32
                    | MachineIntegerType::UInt32
                    | MachineIntegerType::Int64
                    | MachineIntegerType::UInt64
            ) {
                return None;
            }
            let locals = execution.core.state.locals();
            let same_carrier = |name: &&crate::kernel::BindingName| {
                locals
                    .get((*name).clone())
                    .is_some_and(|local| local.program_type() == format.program_type())
            };
            let local = match term {
                crate::kernel::MachineOperandView::Shared(root) => {
                    locals.names_holding_kernel_integer(root).find(same_carrier)
                }
                crate::kernel::MachineOperandView::Old(word) => {
                    locals.names_holding_integer(word).find(same_carrier)
                }
            };
            match local {
                Some(local) => SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                    crate::kernel::program_local_source_name(local).to_owned(),
                )),
                None => {
                    let (parameter, _) = context
                        .parsed_function
                        .parameters()
                        .iter()
                        .zip(context.arguments.iter())
                        .find(|(_, argument)| {
                            matches!(argument, ProgramExpression::Value(held)
                                if held.retained().numeric_value().value().written_machine().is_some_and(|(ty,word)| ty==format && term.same_predicate_operand(word)))
                        })?;
                    SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                        parameter.name().to_owned().into(),
                    ))
                }
            }
        };
        substitutions.insert(name.clone().into(), expression);
    }
    // Match contract lowering: adapt a signed character argument to the
    // predicate's byte parameter before substituting the call arguments.
    // Keep the original source clause for source-ID and parameter selection.
    let elaborated = crate::surface::lowering::elaborate_character_byte_views(
        &source_proposition,
        context.spec_definitions.predicates,
        &|name| {
            let slot = source_parameter_names
                .iter()
                .position(|parameter| parameter.source_name() == name)?;
            match source_parameter_types[slot]? {
                crate::kernel::ProgramType::Int8Pointer => Some(InterfaceType::Int8Pointer),
                crate::kernel::ProgramType::Int8Array(size) => Some(InterfaceType::Int8Array(size)),
                _ => None,
            }
        },
    );
    // A call step's binder map names the caller instance each callee binder
    // is: the callee's field reads become reads of that caller instance.
    let mut referenced_instances = BTreeSet::new();
    crate::surface::proof::fixed_state_proofs::conversion_conditions::walk_written_expressions_in_proposition(
        &source_proposition,
        &mut |expression| {
            if let SyntaxTerm::ResourceField(access) = expression {
                referenced_instances.insert(access.identity);
            }
        },
    );
    let instance_renames = match step {
        ProofStep::StepCall(transport) | ProofStep::UserTactic(transport) => transport
            .binders()
            .iter()
            // Only instance binders are renamed; a mutex authority has no
            // instance reads.
            .filter_map(|binding| {
                Some((
                    binding.binder().to_string(),
                    crate::surface::lowering::InstanceRename {
                        name: binding.instance().to_string(),
                        identity: binding.binder_identity().instance()?.into(),
                        target_identity: Some(
                            binding
                                .resolve_identity(&execution.core.state)?
                                .instance()?,
                        ),
                    },
                ))
            })
            .collect::<BTreeMap<_, _>>(),
        _ => site
            .resource_arguments
            .iter()
            // Only instance binders these reads reference are renamed.
            .filter_map(|(binder, identity, actual)| match (identity, actual) {
                (
                    crate::kernel::ResourceBinder::Instance(identity),
                    crate::kernel::ResourceBinder::Instance(actual),
                ) => Some((binder, *identity, *actual)),
                _ => None,
            })
            .filter(|(_, identity, _)| {
                referenced_instances.contains(&crate::kernel::InstanceRef::Instance(*identity))
            })
            .map(|(binder, identity, actual)| {
                let name = execution
                    .presentation
                    .recorded_states
                    .scope_names()
                    .name_of(actual)?;
                Some((
                    binder.clone(),
                    crate::surface::lowering::InstanceRename {
                        name: name.to_string(),
                        identity: identity.into(),
                        target_identity: Some(actual),
                    },
                ))
            })
            .collect::<Option<BTreeMap<_, _>>>()?,
    };

    let proposition = crate::surface::lowering::substitute_click_proposition_in(
        elaborated.as_ref().unwrap_or(&source_proposition),
        &crate::surface::lowering::ContractSubstitutions::with_instance_renames(
            &substitutions,
            &instance_renames,
        ),
    )
    .ok()?;
    Some(SourceBackedCallSurface {
        arguments,
        source_proposition,
        proposition,
    })
}

/// State the byte-read check using the selected contract range, before
/// substituting the caller's written arguments.
fn initialized_byte_range_surface(
    segment: &crate::kernel::MemorySegment,
    byte_result: Option<SyntaxTerm>,
) -> SyntaxProposition {
    let (base, start, end) = segment.source_expressions();
    let name = SurfaceBinder::fresh();
    let index = ProgramExpression::Variable(name.kernel_name());
    let comparison = |left, operator, right| SyntaxProposition::Comparison {
        left: SyntaxTerm::ProgramExpression(left),
        operator,
        right: SyntaxTerm::ProgramExpression(right),
    };
    let guard = SyntaxProposition::And(
        Box::new(comparison(
            start.clone(),
            ComparisonOperator::LessEqual,
            index.clone(),
        )),
        Box::new(comparison(
            index.clone(),
            ComparisonOperator::LessThan,
            end.clone(),
        )),
    );
    let expression = match byte_result {
        Some(result) => SyntaxTerm::MemoryLoad {
            pointer: Box::new(SyntaxTerm::Add(
                Box::new(result),
                Box::new(SyntaxTerm::ProgramExpression(index)),
            )),
            value_type: crate::kernel::ProgramType::UInt8,
            volatile: false,
            pointee_constant: false,
        },
        None => SyntaxTerm::ProgramExpression(ProgramExpression::Index(
            Box::new(base.clone()),
            Box::new(index),
        )),
    };
    let read = SyntaxProposition::Defined { expression };
    SyntaxProposition::ForAll {
        click_type: ClickType::Program(InterfaceType::UInt64(crate::surface::LongRank::Long)),
        name,
        written_name: None,
        body: Box::new(SyntaxProposition::Implies(Box::new(guard), Box::new(read))),
    }
}

/// A byte pointer returned by an earlier call already names the same read
/// as erasing it to void and restoring its byte view. Name the retained
/// result directly so the proof need not cast a historical expression.
fn initialized_byte_call_result(
    segment: &crate::kernel::MemorySegment,
    function: &crate::kernel::ProgramFunction,
    arguments: &[ProgramExpression],
    execution: &ExecutionProofState,
    context: &ExecutionProofContext<'_>,
) -> Option<SyntaxTerm> {
    use crate::kernel::{IntegerCastMode, ProgramType};
    let (base, _, _) = segment.source_expressions();
    let ProgramExpression::Cast {
        expression,
        target_type: ProgramType::UInt8Pointer,
        integer_mode: IntegerCastMode::PointerCoercion,
        pointee_volatile: false,
        ..
    } = base
    else {
        return None;
    };
    let ProgramExpression::Variable(binding) = expression.as_ref() else {
        return None;
    };
    let slot = function
        .parameters()
        .iter()
        .position(|p| p.binding_name() == binding)?;
    let ProgramExpression::Cast {
        expression,
        target_type: ProgramType::VoidPointer,
        integer_mode: IntegerCastMode::PointerCoercion,
        pointee_volatile: false,
        ..
    } = arguments.get(slot)?
    else {
        return None;
    };
    let ProgramExpression::StepResult { step, .. } = expression.as_ref() else {
        return None;
    };
    let value = execution.core.state.step_result(*step)?;
    let pointer = value.pointer()?;
    if pointer.program_type() != ProgramType::UInt8Pointer {
        return None;
    }
    let region = context.constants.source_layout.step_region(*step)?;
    Some(SyntaxTerm::RegionResult(CodeRegionRef::Region(region)))
}

pub(in crate::surface::proof) fn source_backed_direct_caller_requirement(
    requirement: &UnresolvedRequirement,
    step: &ProofStep,
    execution: &ExecutionProofState,
    context: &ExecutionProofContext<'_>,
) -> Option<(String, CallerRequirementSelection)> {
    let source = requirement.call_site.as_ref()?;
    if !matches!(
        step,
        ProofStep::Step | ProofStep::StepBind(_) | ProofStep::StepCall(_)
    ) || source.interface.as_ref() != source.callee.as_str()
    {
        return None;
    }
    let resolved = source_backed_call_requirement_surface(requirement, step, execution, context)?;
    let SyntaxProposition::PredicateCall { arguments, .. } = &resolved.source_proposition else {
        return None;
    };
    let callee = context
        .function_environment
        .get_function(source.callee.as_ref())?;
    if callee.parameters().len() != resolved.arguments.len() {
        return None;
    }
    let selected = arguments
        .iter()
        .enumerate()
        .filter_map(|(predicate_argument_slot, argument)| {
            let SyntaxTerm::ProgramExpression(ProgramExpression::Variable(callee_name)) = argument
            else {
                return None;
            };
            let callee_slot = callee.parameters().iter().position(|parameter| {
                parameter.binding_name() == callee_name || callee_name.is_named(parameter.name())
            })?;
            let caller_slot = caller_parameter_through_identity_cast(
                &resolved.arguments[callee_slot],
                context.parsed_function.parameters(),
                &execution.core.state,
            )?;
            Some((predicate_argument_slot, caller_slot))
        })
        .collect::<Vec<_>>();
    let [(predicate_argument_slot, caller_parameter_slot)] = selected.as_slice() else {
        return None;
    };
    let SyntaxProposition::PredicateCall {
        name: predicate_name,
        arguments: mut substituted_arguments,
    } = resolved.proposition
    else {
        return None;
    };
    // The caller's requirement names its parameter; an identity cast of it
    // is the same pointer, so the registry is consulted with the bare name,
    // or with its byte view where the predicate reads `uint8` bytes of a
    // signed plain `char` pointer (the elaborated C-string bridge).
    let caller_parameter = &context.parsed_function.parameters()[*caller_parameter_slot];
    let predicate_parameter_type = context
        .spec_definitions
        .predicates
        .get(&predicate_name)?
        .parameters()
        .get(*predicate_argument_slot)
        .and_then(|parameter| parameter.click_type().interface_type())
        .map(InterfaceType::to_kernel_type);
    *substituted_arguments.get_mut(*predicate_argument_slot)? =
        caller_parameter_as_argument(caller_parameter, predicate_parameter_type);
    let entry_state = context.constants.function_entry_state.as_ref()?;
    let entry_memory_state = crate::kernel::MemoryStateIdentity::of(entry_state.memory());
    // Phase 1 projects entry requirements only across an effect-free prefix.
    // Local declarations change the current state without adding an
    // effect, while stores and havoc do add one. Crossing a recorded memory
    // effect requires the later generated-load transport identity.
    if !execution.core.effect_facts.is_empty() {
        return None;
    }
    let owner = context.constants.caller_source_owner.as_ref()?;
    let selection = context
        .constants
        .caller_requirement_index
        .lookup_unique_caller_requirement(
            owner,
            &predicate_name,
            *predicate_argument_slot,
            *caller_parameter_slot,
            &substituted_arguments,
            entry_memory_state,
        )?;
    Some((predicate_name, selection))
}

/// Resolve a nominal embedded-reference cast through its declared offset/type
/// index. A zero-offset child retains its own field path and receiver type.
fn caller_embedded_record_argument(
    argument: &ProgramExpression,
    function: &crate::languages::interface::ImportedFunction,
) -> Option<SyntaxTerm> {
    let mut root = argument;
    let mut projections = Vec::new();
    while let ProgramExpression::Cast {
        expression,
        pointee_struct: Some(target),
        ..
    } = root
    {
        crate::instrumentation::record_deterministic_work(1);
        let (parent, offset) = match expression.as_ref() {
            ProgramExpression::PointerOffsetBytes { pointer, bytes } => {
                (pointer.as_ref(), bytes.bytes()?)
            }
            parent => (parent, 0),
        };
        projections.push((offset, target.as_str()));
        root = parent;
    }
    if projections.is_empty() {
        return None;
    }
    let ProgramExpression::Variable(binding) = root else {
        return None;
    };
    let parameter = function
        .parameters()
        .iter()
        .find(|parameter| parameter.matches_binding(binding));
    let nominal = parameter
        .and_then(|parameter| parameter.struct_name())
        .or_else(|| {
            function
                .local_struct_pointers()
                .get(binding)
                .map(String::as_str)
        })
        .or_else(|| {
            function
                .local_struct_values()
                .get(binding)
                .map(String::as_str)
        })?;
    let mut layout = function.record_layout(nominal)?;
    let mut result = match parameter {
        Some(parameter) => caller_parameter_as_argument(parameter, None),
        None => SyntaxTerm::ProgramExpression(super::surface_synthesis::source_c_argument(root)),
    };
    let source_root = crate::surface::lowering::contract_expression_as_program_expression(&result)
        .expect("declared object source is a program expression");
    let mut accumulated_offset = 0;
    for (offset, target) in projections.into_iter().rev() {
        crate::instrumentation::record_deterministic_work(1);
        let name = layout.embedded_struct_field(offset, target)?;
        let field = layout.field(name).expect("indexed embedded field");
        let nominal = field.struct_name().expect("indexed embedded record");
        accumulated_offset += field.offset_bytes();
        result = SyntaxTerm::Field {
            base: Box::new(result),
            field: name.to_owned(),
            field_type: None,
            pointee_struct: None,
            lowered: crate::kernel::program_expression::pointer_offset_bytes(
                source_root.clone(),
                accumulated_offset,
            ),
            offset_bytes: field.offset_bytes().into(),
        };
        layout = function
            .record_layout(nominal)
            .expect("indexed record layout");
    }
    Some(result)
}

/// A caller parameter, with its explicit byte view when the expected type
/// reads unsigned bytes through a signed character pointer.
fn caller_parameter_as_argument(
    parameter: &crate::languages::interface::ImportedParameter,
    expected: Option<crate::kernel::ProgramType>,
) -> SyntaxTerm {
    match expected {
        Some(expected)
            if crate::surface::lowering::needs_character_byte_view(
                parameter.interface_type(),
                expected,
            ) =>
        {
            crate::surface::lowering::character_byte_view(
                crate::surface::surface_parameter_binding(parameter.binding_name()),
            )
        }
        _ => SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
            crate::surface::surface_parameter_binding(parameter.binding_name()),
        )),
    }
}

/// The caller parameter a call argument names, directly or through a cast
/// that leaves the pointer unchanged: the same kernel type, such as `char *`
/// or `unsigned char *` for a `uint8 *` parameter, adding no `volatile`.
/// Constness is a property of the access path, not of the pointer, and a
/// read predicate grants no write permission, so a `const` cast is identity
/// here too.
fn caller_parameter_through_identity_cast(
    argument: &ProgramExpression,
    parameters: &[crate::languages::interface::ImportedParameter],
    state: &crate::kernel::ExecutionState,
) -> Option<usize> {
    let argument = without_repeated_cast(argument);
    let (name, cast_type, cast_struct) = match argument {
        ProgramExpression::Variable(name) => (name, None, None),
        ProgramExpression::Cast {
            expression,
            target_type,
            pointee_struct,
            pointee_volatile: false,
            ..
        } => match expression.as_ref() {
            ProgramExpression::Variable(name) => {
                (name, Some(*target_type), pointee_struct.as_deref())
            }
            _ => return None,
        },
        _ => return None,
    };
    // A local holding a parameter's own pointer value, as `p = bytes;`
    // leaves it, names the same storage; the caller has already required
    // that no effect separates entry from this call.
    let slot = parameters
        .iter()
        .position(|parameter| parameter.matches_binding(name))
        .or_else(|| {
            let held = state.scalar_local_value(name)?;
            let mut matching = parameters.iter().enumerate().filter(|(_, parameter)| {
                state.scalar_local_value(parameter.binding_name()).as_ref() == Some(&held)
            });
            match (matching.next(), matching.next()) {
                (Some((slot, _)), None) => Some(slot),
                _ => None,
            }
        })?;
    // Equal numeric addresses do not erase a projected object's record type.
    // Its fields may differ from the enclosing parameter's, even at offset zero.
    if cast_struct.is_some_and(|name| parameters[slot].struct_name() != Some(name)) {
        return None;
    }
    // A cast between character pointer types also names the same storage:
    // one byte has one value, read through either signedness.
    match cast_type {
        Some(target_type)
            if target_type != parameters[slot].interface_type().to_kernel_type()
                && !(target_type.is_character_pointer()
                    && parameters[slot]
                        .interface_type()
                        .to_kernel_type()
                        .is_character_pointer()) =>
        {
            None
        }
        _ => Some(slot),
    }
}

/// `argument` without the inner casts a cast to the same pointer type
/// repeats: a Rust reborrow, `&mut *self`, views its operand's cast again,
/// and `(p as T) as T` is `p as T`.
fn without_repeated_cast(argument: &ProgramExpression) -> &ProgramExpression {
    let mut current = argument;
    while let ProgramExpression::Cast {
        expression,
        target_type,
        pointee_struct,
        pointee_volatile,
        pointee_constant,
        ..
    } = current
        && let ProgramExpression::Cast {
            target_type: inner_type,
            pointee_struct: inner_struct,
            pointee_volatile: inner_volatile,
            pointee_constant: inner_constant,
            ..
        } = expression.as_ref()
        && target_type.is_pointer()
        && target_type == inner_type
        && pointee_struct == inner_struct
        && pointee_volatile == inner_volatile
        && pointee_constant == inner_constant
    {
        current = expression;
    }
    current
}

// Probe with the already-lowered goal: its bound variables retain their
// identities even when the surface goal uses an internal alpha-renamed binder.
// Re-lowering that surface spelling outside its binder scope is not valid.
fn mirrored_order_goal(goal: &Proposition) -> Option<Proposition> {
    let Proposition::ConditionIs(condition, value) = goal else {
        return None;
    };
    if let Some((operator, [left, right], truth)) = goal.written_integer_comparison() {
        use crate::kernel::IntegerComparisonOperator as Op;
        let reversed = match operator {
            Op::LessThan => Op::GreaterThan,
            Op::LessEqual => Op::GreaterEqual,
            Op::GreaterThan => Op::LessThan,
            Op::GreaterEqual => Op::LessEqual,
            Op::Equal | Op::NotEqual => return None,
        };
        return Some(Proposition::condition_is(
            reversed.written_lookup(&right, &left),
            truth,
        ));
    }
    let (format, relation, [left, right]) = condition.producer_view().comparison()?;
    let reversed = match relation {
        CompareRelation::LessThan => CompareRelation::GreaterThan,
        CompareRelation::LessEqual => CompareRelation::GreaterEqual,
        CompareRelation::GreaterThan => CompareRelation::LessThan,
        CompareRelation::GreaterEqual => CompareRelation::LessEqual,
        CompareRelation::Equal => return None,
    };
    Some(Proposition::condition_is(
        StoredConditionTerm::written_machine_comparison(format, reversed, [right, left]),
        *value,
    ))
}

/// `b == a` for the fact `a == b`.
fn swapped_bitvector_equality(fact: &Proposition) -> Option<Proposition> {
    // A 32-bit equality swaps at `int32` (rule K6); an 8- or 16-bit one at
    // its own format.
    let Proposition::ConditionIs(condition, value) = fact else {
        return None;
    };
    let (
        format @ (MachineIntegerType::Int32
        | MachineIntegerType::UInt32
        | MachineIntegerType::Int8
        | MachineIntegerType::UInt8
        | MachineIntegerType::Int16
        | MachineIntegerType::UInt16),
        CompareRelation::Equal,
        [left, right],
    ) = condition.producer_view().comparison()?
    else {
        return None;
    };
    Some(Proposition::condition_is(
        StoredConditionTerm::written_machine_comparison(
            CompareRelation::Equal.fact_format(format),
            CompareRelation::Equal,
            [right, left],
        ),
        *value,
    ))
}

/// Whether a goal is explicitly named by a restricted premise, either as
/// the premise itself or as one of its conjunction leaves. Checked fact
/// indexing makes those leaves available to `close()`; this predicate
/// keeps that closure tied to the user's finite `using` list.
fn selected_premise_contains_goal(premise: &Proposition, goal: &Proposition) -> bool {
    if premise == goal || condition_polarity_equivalent(premise, goal) {
        return true;
    }
    match premise {
        Proposition::And(left, right) => {
            selected_premise_contains_goal(left, goal)
                || selected_premise_contains_goal(right, goal)
        }
        _ => false,
    }
}

#[cfg(test)]
mod native_observation_tests {
    use super::*;

    fn observed() -> SyntaxTerm {
        SyntaxTerm::Call {
            name: "to_integer".into(),
            arguments: vec![SyntaxTerm::Call {
                name: "v".into(),
                arguments: Vec::new(),
            }],
        }
    }

    fn is_native_of_v(term: &SyntaxTerm) -> bool {
        matches!(
            term,
            SyntaxTerm::CUnary { operand, .. }
                if matches!(operand.as_ref(), SyntaxTerm::Call { name, .. } if name == "v")
        )
    }

    #[test]
    fn an_observation_read_at_a_state_is_native_at_that_state() {
        let at = SyntaxTerm::At {
            selector: ProgramPointSelector::test_entry("entry".into()),
            expression: Box::new(observed()),
        };
        assert!(observed_integer(&at));
        let SyntaxTerm::At { expression, .. } = native_observation(at) else {
            panic!("at(s, to_integer(v)) keeps its state");
        };
        assert!(is_native_of_v(&expression), "{expression:?}");

        let old = SyntaxTerm::Old(Box::new(observed()));
        assert!(observed_integer(&old));
        let SyntaxTerm::Old(expression) = native_observation(old) else {
            panic!("old(to_integer(v)) keeps its state");
        };
        assert!(is_native_of_v(&expression), "{expression:?}");
    }
}

#[cfg(test)]
mod synthesized_literal_tests {
    use super::*;
    use crate::surface::tests::raw_machine_comparison;

    #[test]
    fn mirrored_machine_candidates_keep_the_written_operands_and_polarity() {
        use crate::kernel::MachineOperandView;
        let _session = crate::kernel::VerificationSession::enter();
        let a = OldMachineTerm::var(Variable(71233));
        let b = OldMachineTerm::var(Variable(71234));
        for format in [MachineIntegerType::UInt16, MachineIntegerType::UInt32] {
            for (relation, reversed, candidate_format) in [
                (
                    CompareRelation::GreaterThan,
                    CompareRelation::LessThan,
                    format,
                ),
                (
                    CompareRelation::Equal,
                    CompareRelation::Equal,
                    CompareRelation::Equal.fact_format(format),
                ),
            ] {
                let condition = StoredConditionTerm::written_machine_comparison(
                    format,
                    relation,
                    [&a, &b].map(MachineOperandView::Old),
                );
                let fact = Proposition::condition_is(condition.clone(), false);
                let candidate = if relation == CompareRelation::Equal {
                    swapped_bitvector_equality(&fact)
                } else {
                    mirrored_order_goal(&fact)
                }
                .unwrap();
                assert_eq!(
                    candidate.written_machine_comparison(),
                    Some((candidate_format, reversed, [&b, &a], false))
                );
            }
        }
    }

    #[test]
    fn native_comparison_observation_preserves_synthesized_integer_alias() {
        let kernel = Proposition::condition_is(
            raw_machine_comparison(
                MachineIntegerType::Int32,
                CompareRelation::LessEqual,
                &OldMachineTerm::var(Variable(991984)),
                &OldMachineTerm::constant(10),
            ),
            true,
        );
        let value =
            crate::surface::proof::surface_synthesis::integer_typed_expression(SyntaxTerm::Call {
                name: "to_integer".into(),
                arguments: vec![SyntaxTerm::Binding("x".into())],
            });
        let written = SyntaxProposition::Comparison {
            left: SyntaxTerm::At {
                selector: ProgramPointSelector::ProgramPoint(ProgramPointRef {
                    region: CodeRegionRef::Function,
                    kind: ProgramPointKind::Entry,
                }),
                expression: Box::new(value),
            },
            operator: ComparisonOperator::LessEqual,
            right: SyntaxTerm::IntegerLiteral("10".into()),
        };
        assert_eq!(
            observed_native_surface_comparison(&kernel, &written),
            written
        );
    }

    #[test]
    fn requirement_matching_does_not_select_an_unrelated_trivial_goal() {
        let _session = crate::kernel::VerificationSession::enter();
        let requirement = |proposition| UnresolvedRequirement {
            proposition,
            context: None,
            introductions: Default::default(),
            call_site: None,
            assertion_condition: None,
            theorem_source: None,
            statement_safety: false,
            surface: None,
        };
        let less_equal = |left, right| {
            raw_machine_comparison(
                MachineIntegerType::Int32,
                CompareRelation::LessEqual,
                &left,
                &right,
            )
        };
        let trivial = Proposition::condition_is(less_equal(0u32.into(), 0u32.into()), true);
        let bound = Proposition::condition_is(
            less_equal(OldMachineTerm::var(Variable(71_229)), 10u32.into()),
            true,
        );
        assert!(!lowered_states_requirement(
            &bound,
            &requirement(trivial.clone())
        ));
        assert!(lowered_states_requirement(
            &trivial,
            &requirement(trivial.clone())
        ));
        let whole = Proposition::And(Box::new(trivial.clone()), Box::new(bound));
        assert!(!lowered_states_requirement(&whole, &requirement(trivial)));
        let separation = Proposition::ResourceSeparate {
            left: Box::new(crate::kernel::Resource::Emp),
            right: Box::new(crate::kernel::Resource::Emp),
        };
        let whole = Proposition::And(Box::new(whole), Box::new(separation.clone()));
        assert!(lowered_states_requirement(&whole, &requirement(separation)));
    }

    #[test]
    fn signed_certificate_spelling_matches_exact_read_atoms() {
        use crate::kernel::{Address, LoadKind, SymbolicMemory, intern_memory};
        let _session = crate::kernel::VerificationSession::enter();
        let pointer = Address::symbolic(Variable(71_230));
        let before = intern_memory(SymbolicMemory::new());
        let after = intern_memory(before.memory().clone().store(
            pointer.clone(),
            crate::kernel::test_terms::int32_literal_value(1),
        ));
        let read =
            |memory, pointer, kind| OldMachineTerm::read_named(memory, Box::new(pointer), kind);
        let value = read(
            crate::kernel::ProgramPoint::at(&before),
            pointer.clone(),
            LoadKind::Int32,
        );
        let atom = |term: &OldMachineTerm| {
            crate::kernel::proof::signed_arithmetic::SignedArithmeticAtom::from_canonical_operand(
                crate::kernel::MachineOperandView::Old(term),
            )
        };
        assert_eq!(atom(&value), atom(&value));
        for other in [
            read(
                crate::kernel::ProgramPoint::at(&after),
                pointer.clone(),
                LoadKind::Int32,
            ),
            read(
                crate::kernel::ProgramPoint::at(&before),
                pointer.offset_by_bytes(4),
                LoadKind::Int32,
            ),
            read(
                crate::kernel::ProgramPoint::at(&before),
                pointer,
                LoadKind::UInt32,
            ),
        ] {
            assert_ne!(atom(&value), atom(&other));
        }
    }

    #[test]
    fn retained_requirements_match_mirrored_orders_and_stored_read_sources() {
        use crate::kernel::{
            Address, CompareRelation as R, KernelTerm, LoadKind, MachineBinaryOp as Op,
            MachineOperandView as V, SymbolicMemory, intern_memory,
        };
        let _session = crate::kernel::VerificationSession::enter();
        let ty = MachineIntegerType::Int32;
        let x = OldMachineTerm::var(Variable(71231));
        let sum = OldMachineTerm::logical_machine_binary(ty, Op::Add, x, 1u32.into());
        let pointer = Address::symbolic(Variable(71232));
        let before = intern_memory(SymbolicMemory::new());
        let after = intern_memory(
            before
                .memory()
                .clone()
                .store(pointer.clone(), crate::kernel::int32(sum.clone())),
        );
        let read =
            |memory| OldMachineTerm::read_named(memory, Box::new(pointer.clone()), LoadKind::Int32);
        let retained = |relation, left: &OldMachineTerm, right: &OldMachineTerm| {
            let roots = [left, right].map(|v| KernelTerm::retained_machine_operand(ty, V::Old(v)));
            Proposition::condition_is(
                crate::kernel::machine_integer::comparison::condition_for_operand_views(
                    ty,
                    relation,
                    roots.each_ref().map(V::Shared),
                ),
                true,
            )
        };
        let zero = OldMachineTerm::constant(0);
        let order = retained(R::GreaterEqual, &sum, &zero);
        let mirror = retained(R::LessEqual, &zero, &sum);
        let exports = crate::kernel::KernelTermExport::machine_export_count();
        assert!(propositions_match_after_canonical_loads(&order, &mirror));
        assert!(!propositions_match_after_canonical_loads(
            &order,
            &retained(R::LessThan, &zero, &sum)
        ));
        let native = Proposition::condition_is(
            crate::kernel::StoredConditionTerm::written_machine_comparison(
                ty,
                R::Equal,
                [
                    crate::kernel::MachineOperandView::Old(&sum),
                    crate::kernel::MachineOperandView::Old(&sum),
                ],
            ),
            true,
        );
        assert!(propositions_match_after_canonical_loads(
            &native,
            &retained(
                R::Equal,
                &read(crate::kernel::ProgramPoint::at(&after)),
                &sum
            )
        ));
        assert!(!propositions_match_after_canonical_loads(
            &native,
            &retained(
                R::Equal,
                &read(crate::kernel::ProgramPoint::at(&before)),
                &sum
            )
        ));
        assert_eq!(
            crate::kernel::KernelTermExport::machine_export_count(),
            exports
        );
    }

    #[test]
    fn upper_bound_split_reads_integer_observations_of_the_native_increment() {
        let _session = crate::kernel::VerificationSession::enter();
        let index = Variable(71_220);
        let pivot = OldMachineTerm::var(Variable(71_221));
        let observe = |value| {
            crate::kernel::IntegerTerm::from_machine(MachineIntegerType::Int32, value).unwrap()
        };
        let bound = |amount| {
            Proposition::condition_is(
                crate::kernel::IntegerComparisonOperator::LessThan.condition(
                    observe(OldMachineTerm::var(index)),
                    observe(OldMachineTerm::add_at(
                        MachineIntegerType::Int32,
                        pivot.clone(),
                        OldMachineTerm::constant(amount),
                    )),
                ),
                true,
            )
        };
        let accepted = bound(1);
        let rejected = bound(2);
        let exports = crate::kernel::KernelTermExport::machine_export_count();
        assert_eq!(
            kernel_upper_bound_split_candidate(&accepted),
            Some((
                index,
                crate::kernel::SharedMachineIntegerTerm::intern(
                    MachineIntegerType::Int32,
                    pivot.clone()
                )
            ))
        );
        assert!(kernel_upper_bound_split_candidate(&rejected).is_none());
        assert_eq!(
            crate::kernel::KernelTermExport::machine_export_count(),
            exports
        );
    }

    #[test]
    fn signed_literal_spelling_handles_int32_minimum_without_overflow() {
        let minimum = surface_signed_integer_literal(&BigInt::from(i32::MIN));
        assert!(matches!(
            minimum,
            SyntaxTerm::Negate(inner)
                if matches!(inner.as_ref(), SyntaxTerm::IntegerLiteral(value) if value == "2147483648")
        ));

        let ordinary = surface_signed_integer_literal(&BigInt::from(-17));
        assert!(matches!(
            ordinary,
            SyntaxTerm::Negate(inner)
                if matches!(inner.as_ref(), SyntaxTerm::IntegerLiteral(value) if value == "17")
        ));
    }

    fn comparison(left: &str, operator: ComparisonOperator, right: &str) -> SyntaxProposition {
        let expression = |text: &str| match text.parse::<i64>() {
            Ok(_) => SyntaxTerm::IntegerLiteral(text.to_string()),
            Err(_) => SyntaxTerm::Binding(text.to_string()),
        };
        SyntaxProposition::Comparison {
            left: expression(left),
            operator,
            right: expression(right),
        }
    }

    #[test]
    fn arithmetic_operand_anchoring_preserves_negated_comparison_polarity() {
        for (operator, complement) in [
            (
                ComparisonOperator::LessEqual,
                ComparisonOperator::GreaterThan,
            ),
            (
                ComparisonOperator::LessThan,
                ComparisonOperator::GreaterEqual,
            ),
            (
                ComparisonOperator::GreaterEqual,
                ComparisonOperator::LessThan,
            ),
            (
                ComparisonOperator::GreaterThan,
                ComparisonOperator::LessEqual,
            ),
            (ComparisonOperator::Equal, ComparisonOperator::NotEqual),
            (ComparisonOperator::NotEqual, ComparisonOperator::Equal),
        ] {
            let original = comparison("a", operator, "b");
            let negated = SyntaxProposition::Not(Box::new(original.clone()));
            assert_eq!(
                surface_comparison_with_anchored_operands(&negated),
                comparison("a", complement, "b")
            );
            let doubled = SyntaxProposition::Not(Box::new(negated));
            assert_eq!(
                surface_comparison_with_anchored_operands(&doubled),
                original
            );
        }
    }

    /// A `>`-spelled premise is the same ordered pair as its `<` restatement,
    /// so adding it to a `>=`-spelled premise must pair the lower sides with
    /// each other.  Leaving the "greater" sides unswapped printed
    /// `(a + 0) < (0 + b)`, which no longer lowered to the kernel's sum.
    #[test]
    fn printed_sum_orders_a_greater_than_premise_like_its_less_than_spelling() {
        let strict = comparison("a", ComparisonOperator::GreaterThan, "0");
        let loose = comparison("b", ComparisonOperator::GreaterEqual, "0");
        let sum = integer_surface_add(&strict, &loose).expect("the sum is printable");

        let restated = comparison("0", ComparisonOperator::LessThan, "a");
        let restated_sum = integer_surface_add(&restated, &loose).expect("the sum is printable");
        assert_eq!(sum, restated_sum);

        let SyntaxProposition::Comparison {
            left,
            operator,
            right,
        } = &sum
        else {
            panic!("the printed sum is a comparison");
        };
        assert_eq!(*operator, ComparisonOperator::LessThan);
        assert_eq!(
            *left,
            SyntaxTerm::Add(
                Box::new(SyntaxTerm::IntegerLiteral("0".into())),
                Box::new(SyntaxTerm::IntegerLiteral("0".into())),
            )
        );
        assert_eq!(
            *right,
            SyntaxTerm::Add(
                Box::new(SyntaxTerm::Binding("a".into())),
                Box::new(SyntaxTerm::Binding("b".into())),
            )
        );
    }

    #[cfg(test)]
    mod scaling_tests {
        include!("../../scaling_tests/surface/proof/smart_closures/synthesized_literal_tests.rs");
    }
}

/// How a 32-bit unsigned order relates its two operands.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum UnsignedOrder {
    Less,
    LessEqual,
    Greater,
    GreaterEqual,
}

/// A held `uint32` order and its operands.
fn unsigned_order_parts(
    proposition: &Proposition,
) -> Option<(UnsignedOrder, OldMachineTerm, OldMachineTerm)> {
    let (MachineIntegerType::UInt32, relation, [left, right], true) =
        proposition.written_machine_comparison()?
    else {
        return None;
    };
    let order = match relation {
        CompareRelation::LessThan => UnsignedOrder::Less,
        CompareRelation::LessEqual => UnsignedOrder::LessEqual,
        CompareRelation::GreaterThan => UnsignedOrder::Greater,
        CompareRelation::GreaterEqual => UnsignedOrder::GreaterEqual,
        CompareRelation::Equal => return None,
    };
    Some((order, left.clone(), right.clone()))
}

/// A step requirement spelled in Surface syntax.
pub(in crate::surface::proof) struct RequirementSpelling {
    pub(in crate::surface::proof) surface: SyntaxProposition,
}

/// The disjuncts of a disjunction, flattened.
fn flattened_disjuncts(proposition: &Proposition) -> Vec<&Proposition> {
    let mut disjuncts = Vec::new();
    let mut pending = vec![proposition];
    while let Some(next) = pending.pop() {
        match next {
            Proposition::Or(left, right) => {
                pending.push(right);
                pending.push(left);
            }
            other => disjuncts.push(other),
        }
    }
    disjuncts
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/surface/proof/smart_closures/indexed_arithmetic_tests.rs");
    mod product_identity {
        include!("../../scaling_tests/surface/proof/smart_closures/product_identity_tests.rs");
    }
    mod literal_scaled_identity {
        include!(
            "../../scaling_tests/surface/proof/smart_closures/literal_scaled_identity_tests.rs"
        );
    }
    mod refuted_goal {
        include!("../../scaling_tests/surface/proof/smart_closures/refuted_goal_tests.rs");
    }
    mod pointer_equality_rewrite {
        include!(
            "../../scaling_tests/surface/proof/smart_closures/pointer_equality_rewrite_tests.rs"
        );
    }
}

/// The sides of a native machine equality fact a smart `rewrite` can cite:
/// a 32- or 64-bit equality, or an 8- or 16-bit one, which is the same fact
/// as the `int32` equality of its widenings (rule K8).
fn rewrite_equality_sides(equality: &Proposition) -> Option<(&OldMachineTerm, &OldMachineTerm)> {
    let (format, CompareRelation::Equal, [left, right], true) =
        equality.written_machine_comparison()?
    else {
        return None;
    };
    (format.format().bits() < 32
        || matches!(
            format,
            MachineIntegerType::Int32 | MachineIntegerType::UInt32 | MachineIntegerType::Int64
        ))
    .then_some((left, right))
}

/// A machine literal: a smart `rewrite` reduces operands to literals and
/// never expands one.
fn is_rewrite_literal(term: &OldMachineTerm) -> bool {
    term.written_literal_bits().is_some()
}

#[test]
fn machine_offset_refusal_respects_wraparound_and_word_width() {
    use crate::kernel::IntegerTerm;
    for format in [
        MachineIntegerType::Int32,
        MachineIntegerType::UInt32,
        MachineIntegerType::Int64,
        MachineIntegerType::UInt64,
    ] {
        let base = OldMachineTerm::var(Variable(981_772));
        let observe = |value| IntegerTerm::from_machine(format, value).unwrap();
        let three =
            crate::kernel::machine_integer::range::constant_word(format, &3.into()).unwrap();
        let plus_three = observe(OldMachineTerm::logical_machine_binary(
            format,
            MachineBinaryOp::Add,
            base.clone(),
            three,
        ));
        let plus_three: crate::kernel::SharedIntegerTerm = plus_three.into();
        let exact_three: crate::kernel::SharedIntegerTerm =
            IntegerTerm::add(observe(base.clone()), IntegerTerm::constant(3.into())).into();
        let exact_four: crate::kernel::SharedIntegerTerm =
            IntegerTerm::add(observe(base.clone()), IntegerTerm::constant(4.into())).into();
        assert!(!incompatible_machine_offsets(&plus_three, &exact_three));
        assert!(incompatible_machine_offsets(&plus_three, &exact_four));
        let modulo_three: crate::kernel::SharedIntegerTerm = IntegerTerm::add(
            observe(base),
            IntegerTerm::constant(BigInt::from(3) + (BigInt::one() << format.format().bits())),
        )
        .into();
        assert!(
            !incompatible_machine_offsets(&plus_three, &modulo_three),
            "congruence alone must not reject equal residues"
        );
    }
}

#[test]
fn operation_identities_order_dependencies_with_multiple_roots() {
    use crate::kernel::IntegerTerm;
    let format = MachineIntegerType::Int32;
    let inner = OldMachineTerm::logical_machine_binary(
        format,
        MachineBinaryOp::Add,
        OldMachineTerm::var(Variable(989_776)),
        OldMachineTerm::constant(1),
    );
    let outer = OldMachineTerm::logical_machine_binary(
        format,
        MachineBinaryOp::Add,
        inner.clone(),
        OldMachineTerm::constant(2),
    );
    let observe = |word| match IntegerTerm::from_machine(format, word).unwrap() {
        IntegerTerm::Machine(machine) => machine,
        _ => unreachable!("an observation"),
    };
    let (inner, outer) = (observe(inner), observe(outer));
    let shared = |machine: &crate::kernel::SharedMachineIntegerTerm| {
        crate::kernel::SharedIntegerTerm::from(IntegerTerm::Machine(machine.clone()))
    };
    for roots in [
        vec![inner.clone(), outer.clone()],
        vec![outer.clone(), inner.clone()],
    ] {
        let identities = operation_identities(roots);
        assert_eq!(identities.len(), 2);
        assert_eq!(identities[0].0, shared(&outer));
        assert_eq!(identities[1].0, shared(&inner));
    }
}

// Discovery methods are deliberately not methods of Proof.

// Source spelling adapters for the kernel ProofSearch interface.
mod search;
pub(in crate::surface::proof) use search::region_naming_returned_read;

impl<'a> Proof<'a> {
    /// The recorded spellings premises are read from: a pure theorem's
    /// requirements, a fixed-state proof's or outcome's recorded lowerings,
    /// or the execution frontier's.
    pub(super) fn premise_surface_facts(&self) -> Option<&SurfacePropositionMap> {
        match self.context.as_ref() {
            ProofContext::Pure(context) => Some(&context.theorem_context.surface_requirements),
            ProofContext::FixedState(context) => Some(context.surface_propositions),
            ProofContext::Execution(_) => match self.focused_outcome_data() {
                Some(data) => Some(&data.surface_propositions),
                None => Some(&self.execution()?.presentation.surface_propositions),
            },
        }
    }
}

#[path = "driver/scripts.rs"]
mod driver;
pub(in crate::surface::proof) use driver::ReturnJoinFacts;

/// One line naming the statement that may have overwritten a cell and the
/// fact that keeps it, as the store search spelled that fact. `facts` are
/// the refusal's own: where they already hold the fact, it was learned
/// after the statement, and stating it again is no repair.
pub(in crate::surface::proof) fn describe_recorded_store_separation_miss(
    miss: &crate::surface::proof::proof_object::StoreSeparationMiss,
    facts: &crate::kernel::proof::PureFactStore,
) -> String {
    crate::surface::diagnostics::describe_store_separation_miss(
        &miss.statement,
        miss.cell_text.as_deref(),
        &crate::surface::printing::source_click_proposition(&miss.fact),
        store_separation_fact_known(miss, facts),
    )
}

/// Whether `facts` already hold the disequality `miss` could not prove, in
/// either orientation: a case split states `0 != u` where the search spelled
/// `u != 0`.
pub(in crate::surface::proof) fn store_separation_fact_known(
    miss: &crate::surface::proof::proof_object::StoreSeparationMiss,
    facts: &crate::kernel::proof::PureFactStore,
) -> bool {
    let assumptions = facts.assumptions();
    assumptions.proves_exact(&miss.indices_differ)
        || crate::kernel::mirrored_equality(&miss.indices_differ)
            .is_some_and(|mirrored| assumptions.proves_exact(&mirrored))
}

mod division;
mod fact_projection;
mod machine_bridges;
mod multiplication;

/// The prepared argument object a call argument passes, through casts.
fn prepared_argument_binding(argument: &ProgramExpression) -> Option<&crate::kernel::BindingName> {
    match argument {
        ProgramExpression::Variable(name) => Some(name),
        ProgramExpression::Cast { expression, .. } => prepared_argument_binding(expression),
        _ => None,
    }
}
