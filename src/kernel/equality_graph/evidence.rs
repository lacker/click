//! Exact source evidence owned by the service, distinct from closure queries.
use super::*;
use crate::kernel::assumptions::equality_graph_term_key;
use crate::kernel::machine_integer::comparison::{
    StructuralComparisonView, structural_machine_comparison_view,
};
use crate::kernel::{BitvectorEqualityDerivationStep, OldConditionTerm, Proposition};
use crate::kernel::{
    CompareRelation, MachineIntegerType, MachineOperandView, SharedMachineIntegerTerm,
};
use std::collections::{BTreeMap, BTreeSet};

/// The two equality-graph keys a true condition records as scalar evidence:
/// the sides of an `int32` equality, or the element indexes of a true
/// pointer-offset equality. Context-free, so a fact's evidence edge is the
/// same in every context that holds it.
pub(in crate::kernel) fn scalar_evidence_pair(
    condition: &OldConditionTerm,
    value: bool,
) -> Option<(SharedMachineIntegerTerm, SharedMachineIntegerTerm)> {
    if !value {
        return None;
    }
    if let Some(view) = scalar_word_equality(condition) {
        let [a, b] = view
            .operands
            .each_ref()
            .map(|operand| evidence_key(operand.operand_view()));
        Some((a, b))
    } else {
        offset_evidence_pair(condition)
    }
}

fn scalar_word_equality(condition: &OldConditionTerm) -> Option<StructuralComparisonView<'_>> {
    let view =
        structural_machine_comparison_view(crate::kernel::BooleanOperandView::Native(condition))?;
    (matches!(
        view.format,
        MachineIntegerType::Int32 | MachineIntegerType::UInt32
    ) && view.relation == CompareRelation::Equal)
        .then_some(view)
}

fn offset_evidence_pair(
    condition: &OldConditionTerm,
) -> Option<(SharedMachineIntegerTerm, SharedMachineIntegerTerm)> {
    let (a, b) = condition.true_pointer_offset_sides()?;
    crate::kernel::reasoning::shared_element_index_from_offset(a, 4).zip(
        crate::kernel::reasoning::shared_element_index_from_offset(b, 4),
    )
}

fn evidence_key(operand: MachineOperandView<'_>) -> SharedMachineIntegerTerm {
    match operand {
        MachineOperandView::Old(term) => SharedMachineIntegerTerm::intern(
            MachineIntegerType::Int32,
            equality_graph_term_key(term),
        ),
        MachineOperandView::Shared(_) => operand.retain(MachineIntegerType::Int32),
    }
}

impl EqualityGraph {
    pub(in crate::kernel) fn adjust_scalar_evidence_input(
        &mut self,
        condition: &crate::kernel::StoredConditionTerm,
        value: bool,
        source: Option<&Proposition>,
    ) {
        if !value {
            return;
        }
        let view = crate::kernel::machine_integer::comparison::structural_boolean_comparison_view(
            condition.producer_view(),
        )
        .filter(|view| {
            !view.negated
                && view.relation == CompareRelation::Equal
                && matches!(
                    view.format,
                    MachineIntegerType::Int32 | MachineIntegerType::UInt32
                )
        });
        let word_pair = if let Some(view) = view {
            let [a, b] = view
                .operands
                .each_ref()
                .map(|operand| operand.operand_view());
            for (term, literal) in [(a, b), (b, a)] {
                if let Some(bits) = literal.word32_constant() {
                    crate::instrumentation::record_deterministic_work(1);
                    let key = (term.retain(MachineIntegerType::Int32), bits);
                    self.admitted.scalar_literal_inputs =
                        self.admitted.scalar_literal_inputs.with_value(key);
                }
            }
            Some((evidence_key(a), evidence_key(b)))
        } else if condition
            .available_written()
            .is_some_and(|old| old.true_pointer_offset_sides().is_some())
        {
            // Track pointer coordinates even when the offsets have no scalar projection.
            None
        } else {
            return;
        };
        let mut variables = BTreeSet::new();
        // Read identities depend on their selected state/address, not the
        // values cached in that state. Record the written coordinates only;
        // an unrelated read must not disable every parameter-store partition.
        crate::kernel::reasoning::variable_collection::collect_condition_coordinate_index_variables(
            condition,
            &mut variables,
        );
        for variable in variables {
            self.admitted.scalar_dependencies =
                self.admitted.scalar_dependencies.with_value(variable);
        }
        let (a, b) = {
            let Some((a, b)) =
                word_pair.or_else(|| offset_evidence_pair(condition.available_written()?))
            else {
                return;
            };
            self.admitted
                .scalar_evidence_keys
                .insert(condition.clone(), (a.clone(), b.clone()));
            (a, b)
        };
        let source = source
            .cloned()
            .unwrap_or_else(|| Proposition::condition_is(condition.clone(), true));
        for (key, other) in [(&a, &b), (&b, &a)] {
            crate::instrumentation::record_deterministic_work(1);
            let neighbors = self
                .admitted
                .scalar_evidence_inputs
                .get(key)
                .cloned()
                .unwrap_or_default();
            let sources = neighbors.get(other).cloned().unwrap_or_default();
            let sources = sources.with_inserted(condition.clone(), source.clone());
            let neighbors = if sources.is_empty() {
                neighbors.without_key(other)
            } else {
                neighbors.with_inserted(other.clone(), sources)
            };
            if neighbors.is_empty() {
                self.admitted.scalar_evidence_inputs.remove(key);
            } else {
                self.admitted
                    .scalar_evidence_inputs
                    .insert(key.clone(), neighbors);
            }
        }
    }

    /// Select an exact common-base address equality by its indexed offset
    /// coordinates. The index nominates sources; their complete offset sides
    /// must still match, so this does not cancel scaling or discard a base.
    pub(in crate::kernel) fn exact_address_offset_equality_source(
        &self,
        left: &AddressOffset,
        right: &AddressOffset,
    ) -> Option<&Proposition> {
        let left_index = crate::kernel::reasoning::shared_element_index_from_offset(left, 4)?;
        let right_index = crate::kernel::reasoning::shared_element_index_from_offset(right, 4)?;
        self.admitted
            .scalar_evidence_inputs
            .get(&left_index)?
            .get(&right_index)?
            .iter()
            .find_map(|(_, premise)| {
                crate::instrumentation::record_deterministic_work(1);
                let Proposition::ConditionIs(condition, true) = premise else {
                    return None;
                };
                let (a, b) = condition.pointer_offset_sides()?;
                ((a == left && b == right) || (a == right && b == left)).then_some(premise)
            })
    }

    #[cfg(test)]
    pub(in crate::kernel) fn scalar_evidence_class(
        &self,
        term: &OldMachineTerm,
    ) -> Vec<OldMachineTerm> {
        self.scalar_evidence_class_view(MachineOperandView::Old(term))
            .into_iter()
            .map(|term| term.value().clone())
            .collect()
    }

    pub(in crate::kernel) fn scalar_evidence_class_view(
        &self,
        term: MachineOperandView<'_>,
    ) -> Vec<SharedMachineIntegerTerm> {
        if self.admitted.scalar_evidence_inputs.is_empty() {
            return Vec::new();
        }
        let start = evidence_key(term);
        if !self.admitted.scalar_evidence_inputs.contains_key(&start) {
            return Vec::new();
        }
        let mut seen = BTreeSet::from([start.clone()]);
        let mut pending = vec![start.clone()];
        while let Some(current) = pending.pop() {
            crate::instrumentation::record_deterministic_work(1);
            if let Some(neighbors) = self.admitted.scalar_evidence_inputs.get(&current) {
                for next in neighbors.keys() {
                    crate::instrumentation::record_deterministic_work(1);
                    if seen.insert(next.clone()) {
                        pending.push(next.clone());
                    }
                }
            }
        }
        seen.remove(&start);
        seen.remove(&term.retain(MachineIntegerType::Int32));
        // This legacy search API orders candidates by native syntax, not by
        // the allocation order of retained handles.
        fn written(term: &SharedMachineIntegerTerm) -> MachineOperandView<'_> {
            term.retained_written_operand()
                .map(MachineOperandView::Old)
                .unwrap_or_else(|| term.operand_view())
        }
        let mut members: Vec<_> = seen.into_iter().collect();
        members.sort_by(|a, b| crate::kernel::machine_operand_syntax_cmp(written(a), written(b)));
        members.dedup_by(|a, b| {
            crate::kernel::machine_operand_syntax_cmp(written(a), written(b)).is_eq()
        });
        members
    }

    /// The pointers joined to `pointer` by a chain of recorded cross-block
    /// equalities, excluding `pointer` itself: the pointer counterpart of
    /// [`Self::scalar_evidence_class`]. The edges are symmetric, so the walk
    /// costs the equalities in this one component.
    pub(in crate::kernel) fn pointer_alias_class(&self, pointer: &Address) -> Vec<Address> {
        let aliases = &self.admitted.address_base_aliases;
        if !aliases.contains_key(pointer) {
            return Vec::new();
        }
        let mut seen = BTreeSet::from([pointer.clone()]);
        let mut pending = vec![pointer.clone()];
        while let Some(current) = pending.pop() {
            crate::instrumentation::record_deterministic_work(1);
            for next in aliases
                .get(&current)
                .into_iter()
                .flat_map(|next| next.keys())
            {
                crate::instrumentation::record_deterministic_work(1);
                if seen.insert(next.clone()) {
                    pending.push(next.clone());
                }
            }
        }
        seen.remove(pointer);
        seen.into_iter().collect()
    }

    pub(in crate::kernel) fn exact_scalar_evidence_path(
        &self,
        left: MachineOperandView<'_>,
        right: MachineOperandView<'_>,
    ) -> Option<Vec<BitvectorEqualityDerivationStep>> {
        let left = left.retain(MachineIntegerType::Int32);
        let right = right.retain(MachineIntegerType::Int32);
        if left == right {
            return None;
        }
        let mut visited = BTreeSet::new();
        let mut parents =
            BTreeMap::<SharedMachineIntegerTerm, (SharedMachineIntegerTerm, Proposition)>::new();
        let mut pending = vec![left.clone()];
        while let Some(current) = pending.pop() {
            crate::instrumentation::record_deterministic_work(1);
            if !visited.insert(current.clone()) {
                continue;
            }
            if current == right {
                let mut path = Vec::new();
                let mut cursor = current;
                while cursor != left {
                    let (source, premise) = parents.get(&cursor)?;
                    path.push(BitvectorEqualityDerivationStep {
                        source: source.clone(),
                        target: cursor,
                        premise: premise.clone(),
                    });
                    cursor = source.clone();
                }
                path.reverse();
                return Some(path);
            }
            let Some(neighbors) = self.admitted.scalar_evidence_inputs.get(&current) else {
                continue;
            };
            for (next, sources) in neighbors.iter().rev() {
                if visited.contains(next) {
                    continue;
                }
                let Some(premise) = sources.iter().find_map(|(_, premise)| {
                    let Proposition::ConditionIs(condition, true) = premise else {
                        return None;
                    };
                    let view =
                        crate::kernel::machine_integer::comparison::structural_boolean_comparison_view(
                            condition.producer_view(),
                        )?;
                    if view.negated
                        || view.relation != CompareRelation::Equal
                        || !matches!(
                            view.format,
                            MachineIntegerType::Int32 | MachineIntegerType::UInt32
                        )
                    {
                        return None;
                    }
                    view.operands
                        .iter()
                        .all(|operand| match operand.operand_view() {
                            MachineOperandView::Old(term) => equality_graph_term_key(term) == *term,
                            MachineOperandView::Shared(_) => true,
                        })
                        .then_some(premise)
                }) else {
                    continue;
                };
                parents.insert(next.clone(), (current.clone(), premise.clone()));
                pending.push(next.clone());
            }
        }
        None
    }
}

impl EqualityGraph {
    /// Read a literal or one exact written equality to it; never follow a chain.
    /// The existing class summary nominates the constant, but does not supply
    /// the written premise. State that equality explicitly when a chain or
    /// arithmetic folding is needed to derive it. Ambiguous classes decline.
    pub(in crate::kernel) fn direct_scalar_constant_view(
        &self,
        term: MachineOperandView<'_>,
    ) -> Option<u32> {
        if let MachineOperandView::Old(term) = term {
            return self.direct_scalar_constant(term);
        }
        if let Some(bits) = term.word32_constant() {
            return Some(bits);
        }
        use crate::kernel::assumptions::SignedConstantResolution as R;
        let (_, R::Known(value)) = self.scalar_normalization_class_view(term)? else {
            return None;
        };
        crate::instrumentation::record_deterministic_work(1);
        self.admitted
            .scalar_literal_inputs
            .contains(&(term.retain(MachineIntegerType::Int32), value as u32))
            .then_some(value as u32)
    }

    pub(in crate::kernel) fn direct_scalar_constant(&self, term: &OldMachineTerm) -> Option<u32> {
        if let Some(value) = term.as_const() {
            return Some(value);
        }
        use crate::kernel::assumptions::SignedConstantResolution as R;
        let (_, R::Known(value)) = self.scalar_constant_class(term)? else {
            return None;
        };
        let literal = OldMachineTerm::constant(value as u32);
        for format in [MachineIntegerType::Int32, MachineIntegerType::UInt32] {
            for (left, right) in [(term, &literal), (&literal, term)] {
                crate::instrumentation::record_deterministic_work(1);
                let query = StoredConditionTerm::machine_comparison_lookup(
                    format,
                    CompareRelation::Equal,
                    [left, right],
                );
                if self.admitted.scalar_evidence_keys.get_by(query).is_some() {
                    return Some(value as u32);
                }
            }
        }
        None
    }
}

impl EqualityGraph {
    /// A selected pointer may use the flat parameter shortcut only when no
    /// admitted scalar/offset source mentions its coordinate. A read inside
    /// the selected offset still stays on the ordinary store ladder; a read
    /// in an unrelated source does not disable this shortcut.
    pub(in crate::kernel) fn offset_has_source_dependencies(&self, offset: &AddressOffset) -> bool {
        let root = crate::kernel::primitives::offset_root_atom(offset);
        if self
            .admitted
            .pointer_offset_aliases_by_root
            .contains_key(&root)
        {
            return true;
        }
        let mut variables = BTreeSet::new();
        let selector = OldConditionTerm::AddressOffsetEqual(
            Box::new(offset.clone()),
            Box::new(AddressOffset::constant(0)),
        );
        if crate::kernel::reasoning::variable_collection::collect_condition_coordinate_index_variables(&crate::kernel::StoredConditionTerm::from_native_input(selector), &mut variables) { return true; }
        variables
            .iter()
            .any(|variable| self.admitted.scalar_dependencies.contains(variable))
    }
}
