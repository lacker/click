//! `arithmetic() using { ... }` on a linear `uint64` or `int64` order or
//! equality goal, or a linear `uint32` order goal, the certificate families
//! miss.
//!
//! A 64-bit goal is proved through its exact Integer observations, by the
//! steps a proof would write by hand: each listed 64-bit order premise is
//! restated over its observations by `close()`, each sum or difference in
//! the premises and the goal is shown to stay in range (an unsigned one does
//! not wrap, a signed one is defined) and then observed term by term by its
//! in-range identity, the Integer claim is composed with ordinary library
//! laws, and `close()` concludes the goal. It checks intrinsic type ranges
//! and the exact operation identities from their two stated bounds. The
//! checked steps are retained directly for expansion.
use super::*;
use crate::kernel::CompareRelation;

/// Which integers a goal orders: the 64-bit ones, or `uint32`, whose order
/// this route reads only for an order goal ([`Carrier::of_order_goal`]).
#[derive(Clone, Copy, Eq, PartialEq)]
pub(super) enum Carrier {
    UInt64,
    Int64,
    UInt32,
}

impl Carrier {
    /// [`Carrier::of`], and a `uint32` order: the goals and premises an
    /// `arithmetic() using` order bridge reads.
    fn of_order_goal(proposition: &Proposition) -> Option<Self> {
        let (format, relation, _) = proposition.machine_comparison_kind()?;
        if relation == CompareRelation::Equal {
            return None;
        }
        match format {
            MachineIntegerType::Int64 => Some(Self::Int64),
            MachineIntegerType::UInt64 => Some(Self::UInt64),
            MachineIntegerType::UInt32 => Some(Self::UInt32),
            _ => None,
        }
    }

    pub(super) fn of(proposition: &Proposition) -> Option<Self> {
        Self::of_order_goal(proposition).filter(|carrier| *carrier != Self::UInt32)
    }

    pub(super) fn name(self) -> &'static str {
        match self {
            Self::UInt64 => "uint64",
            Self::Int64 => "int64",
            Self::UInt32 => "uint32",
        }
    }

    /// Preserve the comparison's implicit promotion when emitting arguments
    /// for a bridge whose binders explicitly require a 64-bit value.
    pub(super) fn typed_literals(self, expression: &SyntaxTerm) -> SyntaxTerm {
        match expression {
            SyntaxTerm::IntegerLiteral(text) => {
                let value = match self {
                    Self::UInt64 => text
                        .parse::<u64>()
                        .ok()
                        .map(crate::kernel::program_expression::uint64_literal),
                    Self::Int64 => text.parse::<i64>().ok().map(|value| {
                        ProgramExpression::value(ProgramValue::Int64(
                            OldMachineTerm::int64_constant(value),
                        ))
                    }),
                    Self::UInt32 => text.parse::<u32>().ok().map(|value| {
                        ProgramExpression::value(ProgramValue::UInt32(
                            OldMachineTerm::uint32_constant(value),
                        ))
                    }),
                };
                value
                    .map(SyntaxTerm::ProgramExpression)
                    .unwrap_or_else(|| expression.clone())
            }
            SyntaxTerm::Add(left, right) => SyntaxTerm::Add(
                Box::new(self.typed_literals(left)),
                Box::new(self.typed_literals(right)),
            ),
            SyntaxTerm::Subtract(left, right) => SyntaxTerm::Subtract(
                Box::new(self.typed_literals(left)),
                Box::new(self.typed_literals(right)),
            ),
            SyntaxTerm::At {
                selector,
                expression,
            } => {
                let read = at_operand(selector, expression);
                if matches!(read, SyntaxTerm::At { .. }) {
                    read
                } else {
                    self.typed_literals(&read)
                }
            }
            _ => expression.clone(),
        }
    }

    /// The bridge theorem `<type>_<stem>`.
    /// The machine format a goal of this carrier orders.
    pub(super) fn machine_type(self) -> crate::kernel::MachineIntegerType {
        match self {
            Self::UInt64 => crate::kernel::MachineIntegerType::UInt64,
            Self::Int64 => crate::kernel::MachineIntegerType::Int64,
            Self::UInt32 => crate::kernel::MachineIntegerType::UInt32,
        }
    }

    /// The type's range, as Integer literals.
    fn range(self) -> (String, String) {
        let (minimum, maximum) = crate::kernel::machine_integer::range::range(self.machine_type());
        (minimum.to_string(), maximum.to_string())
    }
}

/// How a premise or a goal relates its two sides.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Relation {
    Less,
    LessEqual,
    Equal,
}

/// `left < right`, `left <= right` or `left == right`, as the bridges state
/// them. A comparison written the other way round is read with its sides
/// exchanged, and so is a negated order: `not a < b` is `b <= a`, which
/// holds of every pair of values of one integer type. The last part says
/// whether the proposition is written in the bridge's own form.
pub(super) fn relation_parts(
    proposition: &SyntaxProposition,
) -> Option<(SyntaxTerm, SyntaxTerm, Relation, bool)> {
    if let SyntaxProposition::At {
        selector,
        proposition,
    } = proposition
    {
        let (lower, upper, relation, forward) = relation_parts(proposition)?;
        return Some((
            at_operand(selector, &lower),
            at_operand(selector, &upper),
            relation,
            forward,
        ));
    }
    let (proposition, negated) = match proposition {
        SyntaxProposition::Not(body) => (body.as_ref(), true),
        other => (other, false),
    };
    let SyntaxProposition::Comparison {
        left,
        operator,
        right,
    } = proposition
    else {
        return None;
    };
    let (lower, upper, relation, written_forward) = match (operator, negated) {
        (ComparisonOperator::LessThan, false) => (left, right, Relation::Less, true),
        (ComparisonOperator::LessEqual, false) => (left, right, Relation::LessEqual, true),
        (ComparisonOperator::GreaterThan, false) => (right, left, Relation::Less, false),
        (ComparisonOperator::GreaterEqual, false) => (right, left, Relation::LessEqual, false),
        (ComparisonOperator::Equal, false) => (left, right, Relation::Equal, true),
        (ComparisonOperator::LessThan, true) => (right, left, Relation::LessEqual, false),
        (ComparisonOperator::LessEqual, true) => (right, left, Relation::Less, false),
        (ComparisonOperator::GreaterThan, true) => (left, right, Relation::LessEqual, false),
        (ComparisonOperator::GreaterEqual, true) => (left, right, Relation::Less, false),
        _ => return None,
    };
    Some((lower.clone(), upper.clone(), relation, written_forward))
}

/// [`relation_parts`] for a comparison the kernel holds natively. One of
/// exact observations, `to_integer(a) <= to_integer(b)`, is that native
/// comparison of `a` and `b`, and is read as it.
fn native_relation_parts(
    proposition: &SyntaxProposition,
) -> Option<(SyntaxTerm, SyntaxTerm, Relation, bool)> {
    let (lower, upper, relation, forward) = relation_parts(proposition)?;
    if let (Some(lower), Some(upper)) = (observed(&lower), observed(&upper)) {
        return Some((lower, upper, relation, forward));
    }
    Some((lower, upper, relation, forward))
}

/// The machine expression `expression` observes, when it is `to_integer(e)`.
pub(super) fn observed(expression: &SyntaxTerm) -> Option<SyntaxTerm> {
    match expression {
        SyntaxTerm::Call { name, arguments } if name == "to_integer" => {
            match arguments.as_slice() {
                [argument] => Some(argument.clone()),
                _ => None,
            }
        }
        _ => None,
    }
}

/// Whether `proposition` compares two exact observations.
pub(super) fn compares_observations(proposition: &SyntaxProposition) -> bool {
    let proposition = match proposition {
        SyntaxProposition::Not(body) => body.as_ref(),
        other => other,
    };
    matches!(proposition, SyntaxProposition::Comparison { left, right, .. }
        if observed(left).is_some() && observed(right).is_some())
}

/// Read linear arithmetic in its named state. Constants are independent
/// of memory; each other operand retains the selector checked by lowering.
fn at_operand(selector: &ProgramPointSelector, expression: &SyntaxTerm) -> SyntaxTerm {
    match expression {
        SyntaxTerm::IntegerLiteral(_) | SyntaxTerm::At { .. } | SyntaxTerm::Old(_) => {
            expression.clone()
        }
        SyntaxTerm::ProgramExpression(ProgramExpression::Value(value))
            if value
                .value()
                .written_machine()
                .is_some_and(|(format, word)| {
                    use crate::kernel::{MachineIntegerType as M, WrittenMachineLeaf::Literal};
                    matches!(
                        (format, word.written_leaf()),
                        (M::UInt64, Some(Literal(M::UInt64, _)))
                            | (M::Int64, Some(Literal(M::Int64, _)))
                            | (M::UInt32, Some(Literal(M::UInt32 | M::Int32, _)))
                    )
                }) =>
        {
            expression.clone()
        }
        SyntaxTerm::Add(left, right) => SyntaxTerm::Add(
            Box::new(at_operand(selector, left)),
            Box::new(at_operand(selector, right)),
        ),
        SyntaxTerm::Subtract(left, right) => SyntaxTerm::Subtract(
            Box::new(at_operand(selector, left)),
            Box::new(at_operand(selector, right)),
        ),
        _ => SyntaxTerm::At {
            selector: selector.clone(),
            expression: Box::new(expression.clone()),
        },
    }
}

pub(super) fn relate(
    lower: SyntaxTerm,
    upper: SyntaxTerm,
    relation: Relation,
) -> SyntaxProposition {
    SyntaxProposition::Comparison {
        left: lower,
        operator: match relation {
            Relation::Less => ComparisonOperator::LessThan,
            Relation::LessEqual => ComparisonOperator::LessEqual,
            Relation::Equal => ComparisonOperator::Equal,
        },
        right: upper,
    }
}

fn order(lower: SyntaxTerm, upper: SyntaxTerm, strict: bool) -> SyntaxProposition {
    relate(
        lower,
        upper,
        if strict {
            Relation::Less
        } else {
            Relation::LessEqual
        },
    )
}

/// The exact Integer observation of a `uint64` expression. A literal is
/// written as the Integer it is: the Integer certificate reads a premise as
/// it is spelled, and `to_integer(2u64)` spelled out is an atom to it.
pub(super) fn to_integer(expression: &SyntaxTerm) -> SyntaxTerm {
    // A value read at a state is observed there: `at(s, to_integer(i))`.
    // A literal is the same at every state.
    if let SyntaxTerm::At {
        selector,
        expression,
    } = expression
    {
        return match to_integer(expression) {
            literal @ SyntaxTerm::IntegerLiteral(_) => literal,
            observed => SyntaxTerm::At {
                selector: selector.clone(),
                expression: Box::new(observed),
            },
        };
    }
    if let Some(constant) = wide_literal(expression) {
        return SyntaxTerm::IntegerLiteral(constant.to_string());
    }
    SyntaxTerm::Call {
        name: "to_integer".to_string(),
        arguments: vec![expression.clone()],
    }
}

/// The sums and differences inside `expression`, innermost first.
fn collect_operations(expression: &SyntaxTerm, operations: &mut Vec<SyntaxTerm>) {
    if let SyntaxTerm::Add(left, right) | SyntaxTerm::Subtract(left, right) = expression {
        collect_operations(left, operations);
        collect_operations(right, operations);
        if !operations.contains(expression) {
            operations.push(expression.clone());
        }
    }
}

fn wide_literal(value: &SyntaxTerm) -> Option<i128> {
    use crate::kernel::MachineIntegerType as M;
    value
        .machine_word(M::UInt64)
        .and_then(|word| word.uint64_constant())
        .map(i128::from)
        .or_else(|| {
            value
                .machine_word(M::Int64)?
                .int64_constant()
                .map(i128::from)
        })
        .or_else(|| {
            value
                .machine_word(M::UInt32)?
                .word32_constant()
                .map(i128::from)
        })
}

/// The operands of the sums and differences in `expression` that are not
/// themselves one, and are not literals: the values whose type range the
/// Integer claim may need.
fn collect_atoms(expression: &SyntaxTerm, atoms: &mut Vec<SyntaxTerm>) {
    match expression {
        SyntaxTerm::Add(left, right) | SyntaxTerm::Subtract(left, right) => {
            collect_atoms(left, atoms);
            collect_atoms(right, atoms);
        }
        SyntaxTerm::ProgramExpression(ProgramExpression::Value(value))
            if value
                .value()
                .written_machine()
                .is_some_and(|(format, word)| match format {
                    crate::kernel::MachineIntegerType::UInt64
                    | crate::kernel::MachineIntegerType::Int64 => {
                        word.uint64_constant().is_some() || word.int64_constant().is_some()
                    }
                    crate::kernel::MachineIntegerType::UInt32 => word.word32_constant().is_some(),
                    _ => false,
                }) => {}
        atom => {
            if !atoms.contains(atom) {
                atoms.push(atom.clone());
            }
        }
    }
}

/// Whether `expression` is a linear side: a sum or difference, or a plain
/// operand. A side that is itself a product, a quotient, a shift or a mask
/// is not a linear claim, and an equality over one is left to the families
/// that read those operations. Such an operation inside a sum is an operand
/// like any other: `(n - n % 4u64) - r` is linear in `n`, `n % 4u64` and `r`.
fn linear(expression: &SyntaxTerm) -> bool {
    !matches!(
        expression,
        SyntaxTerm::Multiply(..)
            | SyntaxTerm::Divide(..)
            | SyntaxTerm::Remainder(..)
            | SyntaxTerm::ShiftLeft(..)
            | SyntaxTerm::RustShiftLeft(..)
            | SyntaxTerm::ShiftRight(..)
            | SyntaxTerm::RustShiftRight(..)
            | SyntaxTerm::BitwiseAnd(..)
            | SyntaxTerm::BitwiseOr(..)
            | SyntaxTerm::BitwiseXor(..)
            | SyntaxTerm::BitwiseNot(..)
            | SyntaxTerm::Negate(..)
            | SyntaxTerm::CUnary { .. }
            | SyntaxTerm::MemoryLoad { .. }
            | SyntaxTerm::If { .. }
    )
}

/// The 64-bit type a literal written in `expression` has, if one is.
fn literal_carrier(expression: &SyntaxTerm) -> Option<Carrier> {
    match expression {
        SyntaxTerm::Add(left, right) | SyntaxTerm::Subtract(left, right) => {
            literal_carrier(left).or_else(|| literal_carrier(right))
        }
        SyntaxTerm::ProgramExpression(ProgramExpression::Value(value))
            if value
                .machine_word(crate::kernel::MachineIntegerType::UInt64)
                .is_some() =>
        {
            Some(Carrier::UInt64)
        }
        SyntaxTerm::ProgramExpression(ProgramExpression::Value(value))
            if value
                .machine_word(crate::kernel::MachineIntegerType::Int64)
                .is_some() =>
        {
            Some(Carrier::Int64)
        }
        _ => None,
    }
}

pub(super) fn have(proposition: SyntaxProposition, proof: Vec<ProofStep>) -> ProofStep {
    ProofStep::Have {
        proposition,
        proof: Box::new(ProofCertificate::from_validated_steps(proof)),
    }
}

/// Check the observed machine value's intrinsic type range.
pub(super) fn type_range(_bound: SyntaxProposition) -> ProofStep {
    ProofStep::CloseByFact
}

/// Check the machine identity after its two exact-result bounds were proved.
pub(super) fn operation_identity(
    _lower: SyntaxProposition,
    _upper: SyntaxProposition,
    _identity: SyntaxProposition,
) -> ProofStep {
    ProofStep::CloseByFact
}

thread_local! {
    static BRIDGING: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Marks the bridge's own steps. Its Integer claims have crossed the bridge:
/// the observed goal, `to_integer(a) < to_integer(b)`, reads as the native
/// goal it came from and would otherwise be bridged again.
struct BridgeScope;

impl BridgeScope {
    fn enter() -> Option<Self> {
        // Built only when entered: a guard built and dropped on a nested
        // entry would clear the flag the outer one holds.
        if BRIDGING.with(|bridging| bridging.replace(true)) {
            None
        } else {
            Some(BridgeScope)
        }
    }
}

impl Drop for BridgeScope {
    fn drop(&mut self) {
        BRIDGING.with(|bridging| bridging.set(false));
    }
}

impl<'a> Proof<'a> {}

// Discovery methods are deliberately not methods of Proof.

// Source spelling adapters for the kernel ProofSearch interface.
mod search;
