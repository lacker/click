//! Logical Bool operands of machine conversions. Import/export preserves the
//! written comparison format, even when fact equality identifies formats.
use super::*;
mod call;
mod comparison;
mod complete_pointer;
mod composition;
mod overflow;
mod storage;
pub use complete_pointer::KernelPointerEquality;
mod pointer_comparison;

/// Borrow a Boolean root or an exact native compatibility payload. Inspecting
/// this view never exports children, consults facts, or selects a branch.
#[derive(Clone, Copy)]
pub(crate) enum BooleanOperandView<'a> {
    Shared(&'a KernelTerm),
    Native(&'a OldConditionTerm),
}

impl<'a> From<&'a OldConditionTerm> for BooleanOperandView<'a> {
    fn from(condition: &'a OldConditionTerm) -> Self {
        Self::Native(condition)
    }
}

impl std::fmt::Debug for BooleanOperandView<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if let Some(call) = self.written_call() {
            return f.debug_tuple("BoolApplication").field(&call).finish();
        }
        if let Some([guard, yes, no]) = self.conditional() {
            return f
                .debug_struct("BoolIf")
                .field("condition", &guard)
                .field("then_condition", &yes)
                .field("else_condition", &no)
                .finish();
        }
        if let Some([a, b]) = self.equality() {
            return f.debug_tuple("BoolEqual").field(&a).field(&b).finish();
        }
        if let Some(value) = self.constant() {
            return f.debug_tuple("Constant").field(&value).finish();
        }
        if let Some(variable) = self.variable() {
            return f.debug_tuple("Variable").field(variable).finish();
        }
        if let Some((operator, operands)) =
            crate::kernel::machine_integer::comparison::written_integer_comparison(*self)
        {
            return f
                .debug_struct("IntegerCompare")
                .field("operator", &operator)
                .field("operands", &operands)
                .finish();
        }
        if let Some((format, op, operands)) = self.overflow() {
            let [left, right] = operands.map(MachineOperandView::written_predicate_operand);
            return f
                .debug_struct("Overflows")
                .field("format", &format)
                .field("op", &op)
                .field("left", left.as_ref())
                .field("right", right.as_ref())
                .finish();
        }
        self.native().fmt(f)
    }
}

impl<'a> BooleanOperandView<'a> {
    /// Reduce a Boolean operand in written child order.
    /// A repeated shared subtree contributes its result at each occurrence.
    pub(in crate::kernel) fn fold_connectives<T: Clone>(
        self,
        mut leaf: impl FnMut(BooleanOperandView<'_>) -> T,
        mut conditional: impl FnMut([T; 3]) -> T,
        mut equal: impl FnMut([T; 2]) -> T,
    ) -> T {
        let Self::Shared(root) = self else {
            return leaf(self);
        };
        if root.boolean_connective_children().is_none() {
            return leaf(self);
        }
        root.map_children_cached(
            |_| None,
            KernelTerm::boolean_connective_children,
            |child| Ok::<_, std::convert::Infallible>(leaf(BooleanOperandView::Shared(child))),
            |_, children| {
                Ok(match children.len() {
                    3 => conditional(children.try_into().ok().expect("conditional operands")),
                    2 => equal(children.try_into().ok().expect("equality operands")),
                    _ => unreachable!("Boolean connective"),
                })
            },
        )
        .expect("infallible Boolean fold")
    }

    /// Visit dependency-bearing Boolean leaves, sharing a common connective
    /// once. Call arguments and native opaque leaves keep the reader's rules.
    pub(crate) fn for_each_dependency_leaf(self, mut visit: impl FnMut(Self)) {
        let _: Result<(), std::convert::Infallible> = self.try_for_each_dependency_leaf(|leaf| {
            visit(leaf);
            Ok(())
        });
    }

    pub(in crate::kernel) fn any_dependency_leaf(
        self,
        mut predicate: impl FnMut(Self) -> bool,
    ) -> bool {
        if matches!(self, Self::Native(_)) {
            return predicate(self);
        }
        self.try_for_each_dependency_leaf(|leaf| if predicate(leaf) { Err(()) } else { Ok(()) })
            .is_err()
    }

    pub(crate) fn try_for_each_dependency_leaf<E>(
        self,
        visit: impl FnMut(Self) -> Result<(), E>,
    ) -> Result<(), E> {
        self.try_visit_dependency_leaves(
            || {
                crate::instrumentation::record_deterministic_work(1);
                Ok(())
            },
            visit,
        )
    }

    pub(in crate::kernel) fn try_visit_dependency_leaves<E>(
        self,
        mut enter: impl FnMut() -> Result<(), E>,
        mut visit: impl FnMut(Self) -> Result<(), E>,
    ) -> Result<(), E> {
        let mut pending = vec![self];
        let mut seen = std::collections::HashSet::new();
        while let Some(view) = pending.pop() {
            if let Self::Shared(root) = view
                && !seen.insert(root.id())
            {
                continue;
            }
            enter()?;
            if let Some(children) = view.conditional() {
                pending.extend(children.into_iter().rev());
            } else if let Some(children) = view.equality() {
                pending.extend(children.into_iter().rev());
            } else {
                visit(view)?;
            }
        }
        Ok(())
    }

    pub(in crate::kernel) fn reflexive_machine_comparison(self) -> Option<bool> {
        let (_, relation, [left, right]) = self.comparison()?;
        crate::kernel::machine_operand_syntax_cmp(left, right)
            .is_eq()
            .then(|| relation.holds(0, 0))
    }

    /// Exact native Boolean identity, without exporting connective trees or
    /// primitive comparison operands. Load authority is never consulted here.
    pub(crate) fn syntax_equal(self, other: Self) -> bool {
        self.syntax_equal_by(other, |a, b| {
            crate::kernel::machine_operand_syntax_cmp(a, b).is_eq()
        })
    }

    /// The callback supplies exact native machine syntax equality. Callers
    /// outside the machine correspondence traversal may reuse its syntax memo;
    /// callers inside it use the non-reentrant reader above.
    pub(crate) fn syntax_equal_by(
        self,
        other: Self,
        mut machine_equal: impl FnMut(MachineOperandView<'a>, MachineOperandView<'a>) -> bool,
    ) -> bool {
        use crate::kernel::machine_integer::comparison::{FactOperand, fact_operand_identity};
        let mut pending = vec![(self, other)];
        let mut seen = std::collections::HashSet::new();
        while let Some((left, right)) = pending.pop() {
            crate::instrumentation::record_deterministic_work(1);
            if let (Self::Shared(a), Self::Shared(b)) = (left, right)
                && (a == b || !seen.insert((a.id(), b.id())))
            {
                continue;
            }
            if let (Some(a), Some(b)) = (left.native_leaf(), right.native_leaf()) {
                if a != b {
                    return false;
                }
                continue;
            }
            match (left.constant(), right.constant()) {
                (Some(a), Some(b)) if a == b => continue,
                (None, None) => {}
                _ => return false,
            }
            match (left.variable(), right.variable()) {
                (Some(a), Some(b)) if a == b => continue,
                (None, None) => {}
                _ => return false,
            }
            match (left.call_identity(), right.call_identity()) {
                (Some(a), Some(b)) if a == b => continue,
                (None, None) => {}
                _ => return false,
            }
            match (left.conditional(), right.conditional()) {
                (Some(a), Some(b)) => {
                    pending.extend(a.into_iter().zip(b));
                    continue;
                }
                (None, None) => {}
                _ => return false,
            }
            match (left.equality(), right.equality()) {
                (Some(a), Some(b)) => {
                    pending.extend(a.into_iter().zip(b));
                    continue;
                }
                (None, None) => {}
                _ => return false,
            }
            match (left.comparison(), right.comparison()) {
                (Some((af, ar, a)), Some((bf, br, b))) => {
                    if ar != br {
                        return false;
                    }
                    let (af, a) = fact_operand_identity(af, ar, a);
                    let (bf, b) = fact_operand_identity(bf, br, b);
                    if af != bf {
                        return false;
                    }
                    for (a, b) in a.into_iter().zip(b) {
                        let equal = match (a, b) {
                            (FactOperand::Value(a), FactOperand::Value(b)) => a == b,
                            (FactOperand::Term(a), FactOperand::Term(b)) => machine_equal(a, b),
                            _ => false,
                        };
                        if !equal {
                            return false;
                        }
                    }
                    continue;
                }
                (None, None) => {}
                _ => return false,
            }
            match (left.float_comparison(), right.float_comparison()) {
                (Some((af, ao, a)), Some((bf, bo, b))) => {
                    if af != bf || ao != bo || !a.into_iter().zip(b).all(|(a, b)| a.syntax_equal(b))
                    {
                        return false;
                    }
                    continue;
                }
                (None, None) => {}
                _ => return false,
            }
            match (left.float_classification(), right.float_classification()) {
                (Some((af, ac, a)), Some((bf, bc, b))) => {
                    if af != bf || ac != bc || !a.syntax_equal(b) {
                        return false;
                    }
                    continue;
                }
                (None, None) => {}
                _ => return false,
            }
            match (left.algebraic_equality(), right.algebraic_equality()) {
                (Some(a), Some(b)) => {
                    if !a.iter().zip(&b).all(|(a, b)| a.algebraic_syntax_equal(b)) {
                        return false;
                    }
                    continue;
                }
                (None, None) => {}
                _ => return false,
            }
            match (left.overflow(), right.overflow()) {
                (Some((af, ao, a)), Some((bf, bo, b))) => {
                    if af != bf
                        || ao != bo
                        || !a.into_iter().zip(b).all(|(a, b)| machine_equal(a, b))
                    {
                        return false;
                    }
                    continue;
                }
                (None, None) => {}
                _ => return false,
            }
            match (left.pointer_offsets(), right.pointer_offsets()) {
                (Some(a), Some(b)) => {
                    if !a.iter().zip(&b).all(|(a, b)| a.syntax_equal(b)) {
                        return false;
                    }
                    continue;
                }
                (None, None) => {}
                _ => return false,
            }
            match (left.pointer_values(), right.pointer_values()) {
                (Some(a), Some(b)) => {
                    if !a.iter().zip(&b).all(|(a, b)| a.condition_syntax_equal(b)) {
                        return false;
                    }
                    continue;
                }
                (None, None) => {}
                _ => return false,
            }
            match (left.pointer_addresses(), right.pointer_addresses()) {
                (Some(a), Some(b)) => {
                    if !a.iter().zip(&b).all(|(a, b)| a.syntax_equal(b)) {
                        return false;
                    }
                    continue;
                }
                (None, None) => {}
                _ => return false,
            }
            use crate::kernel::machine_integer::comparison::written_integer_comparison;
            match (
                written_integer_comparison(left),
                written_integer_comparison(right),
            ) {
                (Some(a), Some(b)) if a == b => continue,
                (None, None) => {}
                _ => return false,
            }
            if left.native() != right.native() {
                return false;
            }
        }
        true
    }

    pub(in crate::kernel) fn stored_field(self) -> StoredConditionTerm {
        match self {
            Self::Shared(root) => {
                StoredConditionTerm::from_root(root.clone()).expect("Boolean field")
            }
            Self::Native(written) => StoredConditionTerm::from(written.clone()),
        }
    }

    pub(crate) fn truth_claim(mut self, mut value: bool) -> Proposition {
        while let Some([guard, yes, no]) = self.conditional() {
            if yes.constant() != Some(false) || no.constant() != Some(true) {
                break;
            }
            self = guard;
            value = !value;
        }
        Proposition::condition_is(self.stored_field(), value)
    }

    pub(crate) fn call_name(self) -> Option<&'a str> {
        match self {
            Self::Shared(root) if root.ty() == &KernelType::Bool => match root.node() {
                KernelTermNode::Call { name, .. } => Some(name),
                _ => None,
            },
            _ => None,
        }
    }

    /// Exact argument descriptors of this call as it occurs in its enclosing field.
    pub(crate) fn written_call(self) -> Option<SharedPureApplication> {
        match self {
            Self::Shared(root) => KernelTermExport::written_boolean_call(root).ok(),
            _ => None,
        }
    }

    pub(in crate::kernel) fn call_identity(self) -> Option<Arc<PureApplicationIdentity>> {
        match self {
            Self::Shared(root)
                if root.ty() == &KernelType::Bool
                    && matches!(root.node(), KernelTermNode::Call { .. }) =>
            {
                Some(root.condition_storage_key().call_identity())
            }
            _ => None,
        }
    }

    pub(crate) fn algebraic_equality(self) -> Option<[KernelTerm; 2]> {
        if let Self::Shared(root) = self
            && let KernelTermNode::AlgebraicEqual { arguments } = root.node()
        {
            return Some(arguments.clone());
        }
        let OldConditionTerm::AlgebraicEqual(a, b) = self.native_leaf()? else {
            return None;
        };
        Some([
            KernelTermImport::default().algebraic(a),
            KernelTermImport::default().algebraic(b),
        ])
    }

    /// Borrow the written operands for keys that compare algebraic term syntax.
    pub(crate) fn written_algebraic_equality(self) -> Option<[&'a AlgebraicTerm; 2]> {
        let native = match self {
            Self::Native(condition) => condition,
            Self::Shared(root) => {
                let KernelTermNode::AlgebraicEqual {
                    arguments: [left, right],
                } = root.node()
                else {
                    return None;
                };
                let Some(condition) = root.cached_condition_output() else {
                    return Some([
                        left.algebraic_native_term()?,
                        right.algebraic_native_term()?,
                    ]);
                };
                condition
            }
        };
        match native {
            OldConditionTerm::AlgebraicEqual(left, right) => Some([left, right]),
            _ => None,
        }
    }

    pub(crate) fn native_leaf(self) -> Option<&'a OldConditionTerm> {
        match self {
            Self::Native(value) => Some(value),
            Self::Shared(_) => None,
        }
    }

    /// Explicit compatibility boundary for callers that still need a native
    /// condition. Borrow existing leaves; only common compound roots export.
    pub(crate) fn native(self) -> std::borrow::Cow<'a, OldConditionTerm> {
        if let Self::Shared(root) = self
            && let Some(value) = root.cached_condition_output()
        {
            return std::borrow::Cow::Borrowed(value);
        }
        if let Some(value) = self.native_leaf() {
            return std::borrow::Cow::Borrowed(value);
        }
        let Self::Shared(root) = self else {
            unreachable!()
        };
        std::borrow::Cow::Owned(
            root.shallow_written_order()
                .unwrap_or_else(|| KernelTermExport::condition(root).expect("Boolean operand")),
        )
    }

    /// Select a written predicate for consumers that still need the old form.
    pub(in crate::kernel) fn written_predicate_field(
        self,
    ) -> Option<std::borrow::Cow<'a, OldConditionTerm>> {
        if self.is_bool_value_form()
            || self.constant().is_some()
            || self.variable().is_some()
            || self.overflow().is_some()
        {
            return None;
        }
        Some(match self {
            Self::Native(written) => std::borrow::Cow::Borrowed(written),
            Self::Shared(root) => std::borrow::Cow::Owned(
                KernelTermExport::condition(root).expect("Boolean predicate"),
            ),
        })
    }

    pub(crate) fn pointer_values(self) -> Option<[SharedPointer; 2]> {
        if let Self::Shared(root) = self
            && let KernelTermNode::PointerEqual(pair) = root.node()
        {
            return Some(pair.arguments().clone());
        }
        let OldConditionTerm::PointerEqual(a, b) = self.native_leaf()? else {
            return None;
        };
        Some([a.shared().clone(), b.shared().clone()])
    }

    pub(crate) fn pointer_addresses(self) -> Option<[SharedAddress; 2]> {
        if let Self::Shared(root) = self
            && let KernelTermNode::AddressEqual { arguments, .. } = root.node()
        {
            return Some(arguments.clone());
        }
        let OldConditionTerm::AddressEqual(a, b) = self.native_leaf()? else {
            return None;
        };
        Some([a.shared().clone(), b.shared().clone()])
    }

    pub(crate) fn pointer_offsets(self) -> Option<[SharedAddressOffset; 2]> {
        if let Self::Shared(root) = self
            && let KernelTermNode::AddressOffsetEqual { arguments } = root.node()
        {
            return Some(arguments.clone());
        }
        let OldConditionTerm::AddressOffsetEqual(a, b) = self.native_leaf()? else {
            return None;
        };
        Some([a.shared().clone(), b.shared().clone()])
    }

    pub(crate) fn constant(self) -> Option<bool> {
        let Self::Shared(root) = self else {
            return None;
        };
        match root.node() {
            KernelTermNode::BoolLiteral(value) => Some(*value),
            _ => None,
        }
    }

    pub(crate) fn variable(self) -> Option<&'a Variable> {
        match self {
            Self::Shared(root) => match root.node() {
                KernelTermNode::Variable(variable) => Some(variable),
                _ => None,
            },
            _ => None,
        }
    }

    pub(crate) fn conditional(self) -> Option<[Self; 3]> {
        match self {
            Self::Shared(root) => match root.node() {
                KernelTermNode::BoolIf { arguments } => {
                    Some(arguments.each_ref().map(Self::Shared))
                }
                _ => None,
            },
            _ => None,
        }
    }

    pub(crate) fn equality(self) -> Option<[Self; 2]> {
        match self {
            Self::Shared(root) => match root.node() {
                KernelTermNode::BoolEqual { arguments } => {
                    Some(arguments.each_ref().map(Self::Shared))
                }
                _ => None,
            },
            _ => None,
        }
    }

    pub(crate) fn integer_comparison_operator(self) -> Option<IntegerComparisonOperator> {
        match self {
            Self::Shared(root) => match root.node() {
                KernelTermNode::IntegerCompare { operator, .. } => Some(*operator),
                _ => None,
            },
            Self::Native(_) => None,
        }
    }

    pub(crate) fn is_integer_comparison(self) -> bool {
        self.integer_comparison_operator().is_some()
    }

    pub(crate) fn is_bool_value_form(self) -> bool {
        matches!(self, Self::Shared(root) if root.ty() == &KernelType::Bool && matches!(
            root.node(), KernelTermNode::Variable(_) | KernelTermNode::Call { .. }
            | KernelTermNode::BoolEqual { .. } | KernelTermNode::BoolIf { .. }
        ))
    }

    pub(crate) fn machine_arguments(
        self,
    ) -> Option<(MachineIntegerType, [MachineOperandView<'a>; 2])> {
        self.machine_predicate()
            .map(|(operator, operands)| (operator.format(), operands))
    }

    pub(crate) fn machine_predicate(
        self,
    ) -> Option<(
        crate::kernel::BitvectorComparisonOp,
        [MachineOperandView<'a>; 2],
    )> {
        use crate::kernel::BitvectorComparisonOp;
        self.comparison()
            .map(|(format, relation, operands)| {
                (BitvectorComparisonOp::Compare(format, relation), operands)
            })
            .or_else(|| {
                self.overflow().map(|(format, op, operands)| {
                    (BitvectorComparisonOp::Overflows(format, op), operands)
                })
            })
    }

    pub(crate) fn overflow(
        self,
    ) -> Option<(
        MachineIntegerType,
        OverflowOperation,
        [MachineOperandView<'a>; 2],
    )> {
        let Self::Shared(root) = self else {
            return None;
        };
        let KernelTermNode::BoolOverflow {
            format,
            operation,
            arguments,
        } = root.node()
        else {
            return None;
        };
        Some((
            *format,
            *operation,
            arguments.each_ref().map(written_predicate_operand),
        ))
    }

    pub(crate) fn comparison(
        self,
    ) -> Option<(
        MachineIntegerType,
        CompareRelation,
        [MachineOperandView<'a>; 2],
    )> {
        match self {
            Self::Shared(root) => match root.node() {
                KernelTermNode::BoolCompare {
                    format,
                    relation,
                    arguments,
                } => Some((
                    *format,
                    *relation,
                    arguments.each_ref().map(written_predicate_operand),
                )),
                _ => None,
            },
            Self::Native(condition) => {
                condition
                    .written_comparison_operands()
                    .map(|(format, relation, operands)| {
                        (format, relation, operands.map(MachineOperandView::Old))
                    })
            }
        }
    }
}

fn written_predicate_operand(root: &KernelTerm) -> MachineOperandView<'_> {
    match root.node() {
        KernelTermNode::WrittenMachine(input) => MachineOperandView::Old(input.value()),
        _ => MachineOperandView::Shared(root),
    }
}

impl KernelTerm {
    pub(crate) fn integer_comparison(
        operator: IntegerComparisonOperator,
        arguments: [Self; 2],
    ) -> Result<Self, &'static str> {
        if arguments
            .iter()
            .any(|argument| argument.ty() != &KernelType::Integer)
        {
            return Err("Integer comparison requires Integer operands");
        }
        Ok(Self::intern(
            KernelType::Bool,
            KernelTermNode::IntegerCompare {
                operator,
                arguments,
            },
        ))
    }

    pub(crate) fn boolean_if_raw(arguments: [Self; 3]) -> Self {
        Self::intern(KernelType::Bool, KernelTermNode::BoolIf { arguments })
    }

    pub(crate) fn boolean_equal_raw(arguments: [Self; 2]) -> Self {
        Self::intern(KernelType::Bool, KernelTermNode::BoolEqual { arguments })
    }

    /// Substitute through Boolean calls and connectives with one memo for all
    /// operand sorts. A machine or Integer call is an argument, not a Boolean
    /// application, and keeps the substitution rules for its own sort.
    pub(crate) fn map_boolean_and_call_arguments<E>(
        &self,
        leaf: impl FnMut(&Self) -> Result<Self, E>,
    ) -> Result<Self, E> {
        self.map_boolean_call_tree(leaf, |original, children| {
            Ok(match original.node() {
                KernelTermNode::Call { name, .. } => {
                    Self::checked_call(KernelType::Bool, name.clone(), children)
                }
                KernelTermNode::BoolIf { .. } => Self::boolean_if_raw([
                    children[0].clone(),
                    children[1].clone(),
                    children[2].clone(),
                ]),
                KernelTermNode::BoolEqual { .. } => {
                    Self::boolean_equal_raw([children[0].clone(), children[1].clone()])
                }
                _ => unreachable!(),
            })
        })
    }

    pub(crate) fn boolean_children_and_call_arguments(&self) -> Option<&[Self]> {
        match (self.ty(), self.node()) {
            (KernelType::Bool, KernelTermNode::Call { arguments, .. }) => Some(arguments),
            _ => self.boolean_connective_children(),
        }
    }

    fn boolean_connective_children(&self) -> Option<&[Self]> {
        match self.node() {
            KernelTermNode::BoolIf { arguments } => Some(arguments),
            KernelTermNode::BoolEqual { arguments } => Some(arguments),
            _ => None,
        }
    }

    pub(crate) fn map_boolean_call_tree<E>(
        &self,
        leaf: impl FnMut(&Self) -> Result<Self, E>,
        rebuild: impl FnMut(&Self, Vec<Self>) -> Result<Self, E>,
    ) -> Result<Self, E> {
        self.map_children_cached(
            |_| None,
            Self::boolean_children_and_call_arguments,
            leaf,
            rebuild,
        )
    }

    /// The caller's active-scope memo can stop at an already rewritten common
    /// prefix. The per-call memo still shares all newly visited connectives.
    pub(crate) fn map_boolean_with_connectives_cached<T: Clone, E>(
        &self,
        cached: impl FnMut(&Self) -> Option<T>,
        leaf: impl FnMut(&Self) -> Result<T, E>,
        mut connective: impl FnMut(&Self, &[T]) -> Result<T, E>,
    ) -> Result<T, E> {
        self.map_children_cached(
            cached,
            Self::boolean_connective_children,
            leaf,
            |root, children| connective(root, &children),
        )
    }

    fn map_children_cached<T: Clone, E>(
        &self,
        mut cached: impl FnMut(&Self) -> Option<T>,
        children_of: impl Fn(&Self) -> Option<&[Self]>,
        mut leaf: impl FnMut(&Self) -> Result<T, E>,
        mut connective: impl FnMut(&Self, Vec<T>) -> Result<T, E>,
    ) -> Result<T, E> {
        let mut rewritten = HashMap::<u64, T>::new();
        let mut pending = vec![(self, false)];
        while let Some((term, finish)) = pending.pop() {
            if rewritten.contains_key(&term.id()) {
                continue;
            }
            if let Some(result) = cached(term) {
                rewritten.insert(term.id(), result);
                continue;
            }
            crate::instrumentation::record_deterministic_work(1);
            let Some(children) = children_of(term) else {
                rewritten.insert(term.id(), leaf(term)?);
                continue;
            };
            if !finish {
                pending.push((term, true));
                pending.extend(children.iter().rev().map(|child| (child, false)));
                continue;
            }
            let children: Vec<_> = children
                .iter()
                .map(|child| rewritten[&child.id()].clone())
                .collect();
            let result = connective(term, children)?;
            rewritten.insert(term.id(), result);
        }
        Ok(rewritten
            .remove(&self.id())
            .expect("rewritten Boolean root"))
    }
}

impl KernelTermImport {
    pub(crate) fn condition(&mut self, condition: &OldConditionTerm) -> KernelTerm {
        use KernelTermNode as Node;
        use OldConditionTerm as Old;
        crate::instrumentation::record_deterministic_work(1);
        let node = match condition {
            Old::PointerEqual(a, b) => {
                return KernelTerm::pointer_equal_raw([a.shared().clone(), b.shared().clone()]);
            }
            Old::AddressEqual(a, b) => {
                return KernelTerm::address_equal_raw([a.shared().clone(), b.shared().clone()]);
            }
            Old::AddressOffsetEqual(a, b) => {
                return KernelTerm::address_offset_equal_raw([
                    a.shared().clone(),
                    b.shared().clone(),
                ]);
            }
            Old::Compare {
                format,
                relation,
                left,
                right,
            } => Node::BoolCompare {
                format: *format,
                relation: *relation,
                arguments: [self.machine(*format, left), self.machine(*format, right)],
            },

            Old::Float32(value) => return self.float_condition(KernelFloatType::Float32, value),
            Old::Float64(value) => return self.float_condition(KernelFloatType::Float64, value),
            Old::AlgebraicEqual(left, right) => Node::AlgebraicEqual {
                arguments: [self.algebraic(left), self.algebraic(right)],
            },
        };
        KernelTerm::intern(KernelType::Bool, node)
    }
}

impl KernelTermExport {
    #[cfg(test)]
    pub(crate) fn stored_condition(term: &KernelTerm) -> Result<StoredConditionTerm, &'static str> {
        if let KernelTermNode::BoolLiteral(value) = term.node() {
            return Ok(StoredConditionTerm::constant(*value));
        }
        if term.requires_stored_boolean() {
            return Ok(StoredConditionTerm::from_root(term.clone()).expect("Bool root"));
        }
        Self::condition(term).map(StoredConditionTerm::from_native_input)
    }

    pub(crate) fn condition(term: &KernelTerm) -> Result<OldConditionTerm, &'static str> {
        use KernelTermNode as Node;
        use OldConditionTerm as Old;
        if term.ty() != &KernelType::Bool {
            return Err("expected Bool kernel term");
        }
        crate::instrumentation::record_deterministic_work(1);
        Ok(match term.node() {
            Node::BoolOverflow { .. } => return Err("overflow tests require a stored operand"),
            Node::PointerEqual(pair) => {
                let [a, b] = pair.arguments();
                Old::PointerEqual(Box::new(a.export()?), Box::new(b.export()?))
            }
            Node::AddressEqual {
                arguments: [a, b], ..
            } => Old::AddressEqual(Box::new(a.export()?), Box::new(b.export()?)),
            Node::AddressOffsetEqual { arguments: [a, b] } => Old::AddressOffsetEqual(
                Box::new(AddressOffset::try_from_shared(a.clone())?),
                Box::new(AddressOffset::try_from_shared(b.clone())?),
            ),
            Node::BoolLiteral(_) => return Err("Boolean literals require a stored operand"),
            Node::Variable(_) => return Err("Boolean variables require a stored operand"),
            Node::BoolCompare {
                format,
                relation,
                arguments,
            } => Old::Compare {
                format: *format,
                relation: *relation,
                left: Box::new(Self::condition_machine_operand(&arguments[0])?),
                right: Box::new(Self::condition_machine_operand(&arguments[1])?),
            },
            Node::IntegerCompare { .. } => {
                return Err("Integer comparisons require a stored operand");
            }
            Node::FloatCompare { .. } | Node::FloatClassify { .. } => Self::float_condition(term)?,
            Node::AlgebraicEqual { arguments } => Old::AlgebraicEqual(
                Box::new(Self::default().algebraic(&arguments[0])?),
                Box::new(Self::default().algebraic(&arguments[1])?),
            ),
            Node::BoolEqual { .. } => return Err("Boolean equalities require a stored operand"),
            Node::BoolIf { .. } => return Err("Boolean conditionals require a stored operand"),
            Node::Call { .. } => return Err("Boolean calls require a stored operand"),
            _ => return Err("expected Bool kernel node"),
        })
    }

    pub(in crate::kernel) fn condition_machine_operand(
        term: &KernelTerm,
    ) -> Result<OldMachineTerm, &'static str> {
        // Fixed-size atoms have their exact written form already. Only a
        // compound guard operand needs the remaining Boolean export boundary.
        if let Some(written) = term.retained_machine_input() {
            return Ok(written.clone());
        }
        if let Some(atom) = term.written_machine_atom() {
            return Ok(atom);
        }
        match term.node() {
            KernelTermNode::MemoryLoad { .. } => {
                Ok(term.machine_read_leaf().expect("read descriptor").clone())
            }
            _ => Self::machine(term),
        }
    }
}

impl KernelTerm {
    /// Reconstruct at most one arithmetic node from its written leaves for
    /// identity checks on comparisons that have no cached condition output.
    pub(crate) fn written_shallow_machine_arithmetic(&self) -> Option<OldMachineTerm> {
        match self.node() {
            KernelTermNode::MachineUnary {
                format,
                operator,
                operand,
            } => Some(OldMachineTerm::Unary {
                format: *format,
                op: *operator,
                operand: Box::new(operand.written_machine_atom()?),
            }),
            KernelTermNode::MachineBinary {
                format,
                operator,
                arguments: [left, right],
            } => Some(OldMachineTerm::Binary {
                format: *format,
                op: *operator,
                left: Box::new(left.written_machine_atom()?),
                right: Box::new(right.written_machine_atom()?),
            }),
            _ => self.written_machine_atom(),
        }
    }

    pub(crate) fn written_machine_atom(&self) -> Option<OldMachineTerm> {
        match self.node() {
            KernelTermNode::Variable(variable) => Some(OldMachineTerm::Variable(*variable)),
            KernelTermNode::MachineLiteral(value) => Some(value.old_term()),
            KernelTermNode::ThreadHandle(id) => Some(OldMachineTerm::ThreadHandle(*id)),
            _ => None,
        }
    }
}

#[cfg(test)]
pub(super) fn written_substitution_result(root: &KernelTerm) -> String {
    // The written form includes declaration and cast details that Boolean fact
    // equality may ignore. Shared storage IDs can differ for the same spelling.
    match root.node() {
        KernelTermNode::BoolLiteral(value) => format!("Constant({value})"),
        KernelTermNode::BoolEqual { arguments } => format!(
            "BoolEqual({}, {})",
            written_substitution_result(&arguments[0]),
            written_substitution_result(&arguments[1])
        ),
        KernelTermNode::BoolIf { arguments } => format!(
            "BoolIf({}, {}, {})",
            written_substitution_result(&arguments[0]),
            written_substitution_result(&arguments[1]),
            written_substitution_result(&arguments[2])
        ),
        KernelTermNode::Variable(variable) => format!("Variable({variable:?})"),
        KernelTermNode::BoolOverflow { .. } => format!("{:?}", BooleanOperandView::Shared(root)),
        _ => format!("{:?}", KernelTermExport::condition(root).unwrap()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn boolean_identity_matches_native_formats_and_composites() {
        let _session = crate::kernel::VerificationSession::enter();
        let mut cases = vec![crate::kernel::StoredConditionTerm::constant(false)];
        for format in crate::kernel::machine_integer::FORMATS {
            for relation in [
                CompareRelation::Equal,
                CompareRelation::LessThan,
                CompareRelation::GreaterEqual,
            ] {
                cases.push(StoredConditionTerm::from_native_input(
                    OldConditionTerm::Compare {
                        format,
                        relation,
                        left: Box::new(OldMachineTerm::Variable(Variable(964_096))),
                        right: Box::new(OldMachineTerm::machine_constant(
                            MachineIntegerConstant::from_signed(format.format(), 1).unwrap(),
                        )),
                    },
                ));
            }
        }
        let common: Vec<_> = cases
            .iter()
            .map(StoredConditionTerm::kernel_operand)
            .collect();
        // The fact map must agree with the written ordering, including keys
        // that collapse across machine formats. Insert in reverse to catch a
        // comparator that only works with the producer on one side.
        let mut facts = crate::kernel::ConditionFacts::default();
        let mut reference = std::collections::BTreeMap::new();
        for (index, root) in common.iter().enumerate().rev() {
            let truth = index % 2 == 0;
            facts =
                facts.with_inserted(StoredConditionTerm::from_root(root.clone()).unwrap(), truth);
            reference.insert(cases[index].try_old_form().cloned(), truth);
        }
        assert_eq!(facts.len(), reference.len());
        for ((stored, value), (written, truth)) in facts.iter_stored().zip(&reference) {
            assert_eq!(stored.try_old_form(), written.as_ref());
            assert_eq!(value, truth);
            if let Some(written) = written {
                assert_eq!(facts.get(written), Some(truth));
            } else {
                assert_eq!(stored.producer_view().constant(), Some(false));
            }
        }
        let binder = StoredConditionTerm::variable(Variable(964_095));
        let facts = facts.with_inserted(binder.clone(), true);
        assert_eq!(facts.stored_value(&binder), Some(true));
        assert_eq!(facts.len(), reference.len() + 1);
        for (i, a) in cases.iter().enumerate() {
            for (j, b) in cases.iter().enumerate() {
                let expected = a == b;
                let shared_a = BooleanOperandView::Shared(&common[i]);
                let shared_b = BooleanOperandView::Shared(&common[j]);
                let eq_a = KernelTerm::boolean_equal_raw([common[i].clone(), common[i].clone()]);
                let eq_b = KernelTerm::boolean_equal_raw([common[j].clone(), common[j].clone()]);
                let equal_a = StoredConditionTerm::from_root(eq_a).unwrap();
                let equal_b = StoredConditionTerm::from_root(eq_b).unwrap();
                assert_eq!(
                    equal_a.operand_view().syntax_equal(equal_b.operand_view()),
                    expected
                );
                assert_eq!(
                    facts
                        .clone()
                        .with_inserted(equal_a, true)
                        .stored_value(&equal_b),
                    expected.then_some(true)
                );
                assert_eq!(
                    shared_a.syntax_equal(shared_b),
                    expected,
                    "{a:?} versus {b:?}"
                );
                assert_eq!(shared_a.syntax_equal(b.producer_view()), expected);
                assert_eq!(a.producer_view().syntax_equal(shared_b), expected);
            }
        }
    }

    #[test]
    fn common_boolean_substitution_keeps_unfolded_connectives_and_scoped_folds() {
        use crate::kernel::reasoning::substitute_bitvector_variable_in_common_condition;
        let _session = crate::kernel::VerificationSession::enter();
        let free = Variable(971_001);
        let accumulator = Variable(971_002);
        let fold = OldMachineTerm::RangeFold {
            start: Box::new(OldMachineTerm::constant(0)),
            end: Box::new(OldMachineTerm::Variable(free)),
            initial: Box::new(OldMachineTerm::Variable(accumulator)),
            accumulator,
            item: Variable(971_003),
            body: Box::new(OldMachineTerm::add(
                OldMachineTerm::Variable(free),
                OldMachineTerm::Variable(accumulator),
            )),
        };
        let source = crate::kernel::StoredConditionTerm::boolean_if_raw(
            crate::kernel::StoredConditionTerm::variable(free),
            OldConditionTerm::Compare {
                format: MachineIntegerType::Int32,
                relation: CompareRelation::LessThan,
                left: Box::new(fold.clone()),
                right: Box::new(OldMachineTerm::Variable(Variable(971_004))),
            },
            crate::kernel::StoredConditionTerm::constant(false),
        );
        let root = source.kernel_operand();
        let replacement = OldMachineTerm::Variable(accumulator);
        let expected =
            crate::kernel::reasoning::substitute_bitvector_variable(&fold, free, &replacement);
        let actual =
            substitute_bitvector_variable_in_common_condition(&root, free, &replacement).unwrap();
        let [_, then_branch, _] = BooleanOperandView::Shared(&actual).conditional().unwrap();
        let (_, _, operands) = then_branch.comparison().unwrap();
        let MachineOperandView::Shared(left) = operands[0] else {
            panic!("common comparison child")
        };
        let actual_fold = KernelTermExport::machine(left).unwrap();
        assert_eq!(
            crate::kernel::proof::fact_keys::bitvector_folds_alpha_equivalent(
                &actual_fold,
                &expected
            ),
            Some(true)
        );
        assert!(matches!(actual.node(), KernelTermNode::BoolIf { .. }));
    }

    #[test]
    fn common_boolean_pointer_substitution_keeps_native_folding_policy() {
        let _session = crate::kernel::VerificationSession::enter();
        let from = Variable(971_020);
        let pointer = Address::null();
        let atom = OldConditionTerm::Compare {
            format: MachineIntegerType::Int64,
            relation: CompareRelation::Equal,
            left: Box::new(OldMachineTerm::IntegerAddress(
                Box::new(Address::symbolic(from)),
                crate::kernel::AddressObjectClass::NONE,
            )),
            right: Box::new(OldMachineTerm::uint64_constant(0)),
        };
        let equality = StoredConditionTerm::boolean_equal_raw(atom.clone(), atom.clone());
        let rewritten = crate::kernel::reasoning::substitute_pointer_variable_in_common_condition(
            &equality.kernel_operand(),
            from,
            &pointer,
        )
        .unwrap();
        assert_eq!(rewritten, KernelTerm::boolean_literal(true));
        let rewritten_atom =
            crate::kernel::proof::term_rewrite::TermRewrite::for_pointer_variable(from, &pointer)
                .condition(&atom);
        let sources = [
            crate::kernel::StoredConditionTerm::boolean_if_raw(
                atom,
                crate::kernel::StoredConditionTerm::constant(true),
                crate::kernel::StoredConditionTerm::constant(false),
            ),
            crate::kernel::StoredConditionTerm::boolean_if_raw(
                crate::kernel::StoredConditionTerm::constant(true),
                crate::kernel::StoredConditionTerm::variable(Variable(971_021)),
                crate::kernel::StoredConditionTerm::constant(false),
            ),
        ];
        let expected = [
            rewritten_atom,
            StoredConditionTerm::variable(Variable(971_021)),
        ];
        for (source, expected) in sources.into_iter().zip(expected) {
            let root = source.kernel_operand();
            let actual = crate::kernel::reasoning::substitute_pointer_variable_in_common_condition(
                &root, from, &pointer,
            )
            .unwrap();
            assert_eq!(actual, expected.kernel_operand());
        }
    }

    #[test]
    fn common_boolean_pointer_substitution_preserves_read_state() {
        let from = Variable(971_010);
        let memory = crate::kernel::intern_memory(SymbolicMemory::new());
        let source = crate::kernel::StoredConditionTerm::boolean_equal_raw(
            crate::kernel::StoredConditionTerm::boolean_cell_read(
                crate::kernel::ProgramPoint::at(&memory.clone()),
                Address::symbolic(from),
            ),
            crate::kernel::StoredConditionTerm::constant(true),
        );
        let root = source.kernel_operand();
        let pointer = Address::symbolic(Variable(971_011));
        let actual = crate::kernel::reasoning::substitute_pointer_variable_in_common_condition(
            &root, from, &pointer,
        )
        .unwrap();
        let restored = StoredConditionTerm::from_root(actual).unwrap();
        assert_eq!(
            restored,
            crate::kernel::StoredConditionTerm::boolean_equal_raw(
                crate::kernel::StoredConditionTerm::boolean_cell_read(
                    crate::kernel::ProgramPoint::at(&memory),
                    pointer
                ),
                crate::kernel::StoredConditionTerm::constant(true)
            )
        );
    }

    #[test]
    fn boolean_views_keep_written_comparison_and_shared_children() {
        let source = OldConditionTerm::Compare {
            format: MachineIntegerType::UInt32,
            relation: CompareRelation::Equal,
            left: Box::new(OldMachineTerm::Variable(Variable(964_090))),
            right: Box::new(OldMachineTerm::constant(1)),
        };
        let common = KernelTerm::boolean_if_raw([
            KernelTermImport::for_exact_field_inputs().condition(&source),
            KernelTerm::boolean_literal(true),
            KernelTerm::boolean_equal_raw([false, true].map(KernelTerm::boolean_literal)),
        ]);
        let [guard, yes, no] = BooleanOperandView::Shared(&common).conditional().unwrap();
        for view in [BooleanOperandView::Native(&source), guard] {
            let (format, relation, operands) = view.comparison().unwrap();
            assert_eq!(format, MachineIntegerType::UInt32);
            assert_eq!(relation, CompareRelation::Equal);
            assert_eq!(operands[0].variable(), Some(&Variable(964_090)));
            assert_eq!(view.native().as_ref(), &source);
        }
        assert_eq!(yes.constant(), Some(true));
        let [left, right] = no.equality().unwrap();
        assert_eq!(left.constant(), Some(false));
        assert_eq!(right.constant(), Some(true));
        assert!(matches!(
            guard.comparison().unwrap().2[0],
            MachineOperandView::Shared(_)
        ));
    }

    #[test]
    fn integer_comparisons_preserve_all_operators_and_order_after_source_drop() {
        use IntegerComparisonOperator as Op;
        let mut distinct = std::collections::HashSet::new();
        for operator in [
            Op::LessThan,
            Op::LessEqual,
            Op::GreaterThan,
            Op::GreaterEqual,
            Op::Equal,
            Op::NotEqual,
        ] {
            let left: SharedIntegerTerm = IntegerTerm::Add(
                IntegerTerm::Variable(Variable(964_001)).into(),
                IntegerTerm::constant_i64(1).into(),
            )
            .into();
            let right: SharedIntegerTerm = IntegerTerm::constant_i64(0).into();
            let reversed = operator.written(right.clone(), left.clone());
            let source = operator.written(left.clone(), right.clone());
            let term = KernelTerm::integer_comparison(
                operator,
                [left.root().clone(), right.root().clone()],
            )
            .unwrap();
            let shared = BooleanOperandView::Shared(&term);
            let written = source.producer_view();
            let exports = KernelTermExport::integer_export_count();
            assert!(shared.syntax_equal(written));
            assert!(written.syntax_equal(shared));
            assert!(!shared.syntax_equal(reversed.producer_view()));
            assert_eq!(KernelTermExport::integer_export_count(), exports);
            assert_eq!(term.ty(), &KernelType::Bool);
            assert!(
                matches!(term.node(), KernelTermNode::IntegerCompare { operator: actual, .. } if *actual == operator)
            );
            assert_eq!(term.children().len(), 2);
            assert!(
                term.children()
                    .iter()
                    .all(|child| child.ty() == &KernelType::Integer)
            );
            assert!(matches!(
                term.children()[0].node(),
                KernelTermNode::IntegerOperation { .. }
            ));
            assert!(matches!(
                term.children()[1].node(),
                KernelTermNode::IntegerLiteral(_)
            ));
            assert!(distinct.insert(term.clone()));
            let facts =
                crate::kernel::ConditionFacts::default().with_inserted(source.clone(), false);
            let query = StoredConditionTerm::from_root(term.clone()).unwrap();
            for truth in [false, true] {
                let claim = crate::kernel::Proposition::condition_is(query.clone(), truth);
                let (actual, operands, polarity) = claim.written_integer_comparison().unwrap();
                assert_eq!((actual, polarity), (operator, truth));
                assert_eq!(
                    operands.map(|operand| operand.root().clone()),
                    term.children()
                );
            }
            assert_eq!(facts.stored_value(&query), Some(false));
            let Some(ProgramValue::Bool(OldMachineTerm::BoolCast { value, .. })) =
                term.boolean_value()
            else {
                panic!("expected the comparison as a Boolean word");
            };
            assert_eq!(value.root(), Some(&term));
            assert!(term.cached_condition_output().is_none());
            let nested = crate::kernel::StoredConditionTerm::boolean_equal_raw(
                source,
                crate::kernel::StoredConditionTerm::constant(false),
            );
            let nested_root = nested.root().expect("shared Boolean equality");
            let KernelTermNode::BoolEqual { arguments } = nested_root.node() else {
                panic!("expected Boolean equality");
            };
            assert_eq!(arguments[0], term);
            assert!(!nested_root.has_cached_native_argument());
            assert_eq!(arguments[1], KernelTerm::boolean_literal(false));
            drop(nested);
            let restored = KernelTermExport::stored_condition(&term).unwrap();
            assert_eq!(restored.root(), Some(&term));
            assert!(KernelTermExport::condition(&term).is_err());
        }
    }

    #[test]
    fn boolean_bridge_preserves_structure_and_comparison_format() {
        let comparison = |format| OldConditionTerm::Compare {
            format,
            relation: CompareRelation::Equal,
            left: Box::new(OldMachineTerm::Variable(Variable(961_001))),
            right: Box::new(OldMachineTerm::constant(0)),
        };
        let signed = comparison(MachineIntegerType::Int32);
        let unsigned = comparison(MachineIntegerType::UInt32);
        // Fact equality deliberately identifies these. Term identity must not.
        assert_eq!(signed, unsigned);
        assert_ne!(
            KernelTermImport::default().condition(&signed),
            KernelTermImport::default().condition(&unsigned)
        );
        for condition in [signed, unsigned]
            .into_iter()
            .map(StoredConditionTerm::from_native_input)
            .chain([
                IntegerComparisonOperator::Equal.written(
                    IntegerTerm::constant_i64(1).into(),
                    IntegerTerm::constant_i64(2).into(),
                ),
                StoredConditionTerm::constant(false),
                StoredConditionTerm::variable(Variable(961_002)),
            ])
            .chain([crate::kernel::StoredConditionTerm::boolean_if_raw(
                crate::kernel::StoredConditionTerm::constant(false),
                crate::kernel::StoredConditionTerm::constant(true),
                crate::kernel::StoredConditionTerm::constant(false),
            )])
            .chain([crate::kernel::StoredConditionTerm::boolean_equal_raw(
                crate::kernel::StoredConditionTerm::constant(true),
                crate::kernel::StoredConditionTerm::constant(true),
            )])
            .chain([StoredConditionTerm::from_written_call(
                &SharedPureApplication::intern(
                    "predicate".into(),
                    vec![PureFunctionArgument::Value(ProgramValue::Int32(
                        OldMachineTerm::Variable(Variable(961_003)),
                    ))],
                ),
            )])
        {
            for destination in [
                MachineIntegerType::Int8,
                MachineIntegerType::Int32,
                MachineIntegerType::UInt64,
                MachineIntegerType::UInt128,
            ] {
                let source = PureFunctionArgument::Value(super::super::machine::wrap_exact(
                    destination,
                    OldMachineTerm::BoolCast {
                        to: destination,
                        value: condition.clone(),
                    },
                ));
                let term = KernelTermImport::default().argument(&source);
                assert!(matches!(term.node(), KernelTermNode::BoolCast { .. }));
                assert_eq!(term.children()[0].ty(), &KernelType::Bool);
                let restored = KernelTermExport::default().argument(&term).unwrap();
                // Debug retains the comparison format that equality omits.
                assert_eq!(format!("{restored:?}"), format!("{source:?}"));
            }
        }
    }
}
