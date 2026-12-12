//! A borrowed view of a shared Integer term's root node.
//!
//! [`SharedIntegerTerm::node`] reads the kernel root node only. It never
//! builds or reads the native `IntegerTerm` compatibility output
//! (`KernelTerm::integer_native_compat`), so the `omt-census` rows for that
//! compatibility output stay attributed to the consumers still using it.
//! Fold and match payloads are read through their explicit export
//! boundaries ([`KernelFold::integer_parts`], [`KernelMatch::integer_parts`]),
//! which build only that one node's parts, never the term's cached output.
//! Children are shared handles: each is the child root wrapped in place,
//! one reference-count increment per child.
use super::kernel_term::KernelTermExport;
use super::*;
use num_bigint::BigInt;

/// One step of an Integer term, read from its root node.
pub(crate) enum IntegerNode<'a> {
    Constant(&'a BigInt),
    Variable(Variable),
    /// A machine observation read as an Integer.
    Machine(SharedMachineIntegerTerm),
    Negate(SharedIntegerTerm),
    /// Add, subtract, multiply, truncating quotient or truncating remainder,
    /// named by `operator`; never [`KernelIntegerOperator::Negate`].
    Binary(KernelIntegerOperator, SharedIntegerTerm, SharedIntegerTerm),
    /// An opaque pure specification function application.
    Application(SharedPureApplication),
    If {
        guard: &'a KernelTerm,
        then_term: SharedIntegerTerm,
        else_term: SharedIntegerTerm,
    },
    Fold(&'a KernelFold),
    Match(&'a KernelMatch),
}

impl SharedIntegerTerm {
    /// This term's root node as an [`IntegerNode`].
    pub(crate) fn node(&self) -> IntegerNode<'_> {
        let child = |root: &KernelTerm| SharedIntegerTerm::from_root(root.clone());
        match self.root().node() {
            KernelTermNode::IntegerLiteral(value) => IntegerNode::Constant(value),
            KernelTermNode::Variable(variable) => IntegerNode::Variable(*variable),
            KernelTermNode::IntegerOperation {
                operator: KernelIntegerOperator::Negate,
                arguments,
            } => IntegerNode::Negate(child(&arguments[0])),
            KernelTermNode::IntegerOperation {
                operator,
                arguments,
            } => IntegerNode::Binary(*operator, child(&arguments[0]), child(&arguments[1])),
            KernelTermNode::MachineObservation { .. } => IntegerNode::Machine(
                self.root()
                    .exact_shared_integer_observation()
                    .expect("Integer observation operand"),
            ),
            KernelTermNode::IntegerIf {
                arguments: [guard, yes, no],
            } => IntegerNode::If {
                guard,
                then_term: child(yes),
                else_term: child(no),
            },
            KernelTermNode::Fold(fold) => IntegerNode::Fold(fold),
            KernelTermNode::Match(matched) => IntegerNode::Match(matched),
            KernelTermNode::Call { .. } => IntegerNode::Application(
                self.root()
                    .integer_application()
                    .expect("Integer application arguments"),
            ),
            _ => unreachable!("an Integer root is an Integer node"),
        }
    }

    /// The machine observation this term is, read from its root: the
    /// [`IntegerNode::Machine`] payload, without reading any other node kind.
    pub(crate) fn machine(&self) -> Option<SharedMachineIntegerTerm> {
        self.root().exact_shared_integer_observation()
    }

    /// Whether the two terms are equal as their native `IntegerTerm`
    /// nodes are: the same machine observation, or the same root node,
    /// whose children compare by identity. Shallow: one node match and
    /// identity compares, never a walk; nothing is built.
    ///
    // TODO(M5): one machine observation can have two Integer roots. The
    // observation identity (`observation_identity.rs`) normalizes a written
    // `MemoryLoad` to `written_point: false`, so interning
    // `IntegerTerm::Machine(m)` builds a root over the normalized load,
    // while lowering a written read keeps `written_point: true` (cpp-stack,
    // `to_integer(old(this->count))`). Once an observation has one Integer
    // root, this is identity equality and should be removed.
    pub(crate) fn same_node(&self, other: &SharedIntegerTerm) -> bool {
        if self == other {
            return true;
        }
        match (self.machine(), other.machine()) {
            (Some(a), Some(b)) => a == b,
            (None, None) => self.root().node() == other.root().node(),
            _ => false,
        }
    }

    /// The product of two shared terms, folded as [`IntegerTerm::multiply`]
    /// folds it: literal operands multiply, a zero operand gives zero and a
    /// one operand gives the other operand.
    pub(crate) fn multiply(
        left: &SharedIntegerTerm,
        right: &SharedIntegerTerm,
    ) -> SharedIntegerTerm {
        use num_traits::{One, Zero};
        match (left.as_constant(), right.as_constant()) {
            (Some(a), Some(b)) => IntegerTerm::multiply(
                IntegerTerm::Constant(a.clone()),
                IntegerTerm::Constant(b.clone()),
            )
            .into(),
            (Some(zero), _) | (_, Some(zero)) if zero.is_zero() => {
                IntegerTerm::Constant(BigInt::zero()).into()
            }
            (Some(one), _) if one.is_one() => right.clone(),
            (_, Some(one)) if one.is_one() => left.clone(),
            _ => IntegerTerm::Multiply(left.clone(), right.clone()).into(),
        }
    }

    /// This term's value under its observation's value relation (rule W),
    /// one step: the observation's reading, or the term itself. The shared
    /// counterpart of `IntegerTerm::value_read`.
    pub(crate) fn value_reading_or_self(&self) -> SharedIntegerTerm {
        self.observation_value_reading()
            .unwrap_or_else(|| self.clone())
    }
}

/// An Integer fold's parts, with Integer children as shared handles.
pub(crate) struct IntegerFoldNode {
    pub(crate) index: IntegerRangeFoldIndex,
    pub(crate) initial: SharedIntegerTerm,
    pub(crate) accumulator: Variable,
    pub(crate) item: Variable,
    pub(crate) body: SharedIntegerTerm,
}

impl KernelFold {
    /// This Integer fold's parts. Machine endpoints keep their common roots.
    pub(crate) fn integer_parts(&self) -> Result<IntegerFoldNode, &'static str> {
        let IntegerTerm::RangeFold {
            index,
            initial,
            accumulator,
            item,
            body,
        } = self.integer_compatibility(&mut KernelTermExport::default())?
        else {
            unreachable!("an Integer fold exports a range fold");
        };
        Ok(IntegerFoldNode {
            index,
            initial,
            accumulator,
            item,
            body,
        })
    }
}

impl KernelMatch {
    /// This Integer match's scrutinee and arms.
    pub(crate) fn integer_parts(
        &self,
    ) -> Result<(Box<AlgebraicTerm>, Vec<AlgebraicIntegerMatchArm>), &'static str> {
        let IntegerTerm::AlgebraicMatch { scrutinee, arms } =
            self.export_integer(&mut KernelTermExport::default())?
        else {
            unreachable!("an Integer match exports an algebraic match");
        };
        Ok((scrutinee, arms))
    }
}

impl IntegerComparisonOperator {
    /// [`IntegerComparisonOperator::condition`] over shared operands: two
    /// literals fold to the comparison's truth, anything else is the
    /// written comparison.
    pub(crate) fn shared_condition(
        self,
        left: SharedIntegerTerm,
        right: SharedIntegerTerm,
    ) -> StoredConditionTerm {
        match (left.as_constant(), right.as_constant()) {
            (Some(a), Some(b)) => self.condition(
                IntegerTerm::Constant(a.clone()),
                IntegerTerm::Constant(b.clone()),
            ),
            _ => self.written(left, right),
        }
    }
}
