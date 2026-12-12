//! Scoped rewrites of prepared match payloads. Constructor selection is a
//! separate checking step; this walk preserves arm order and body scopes.
use super::*;

/// Capture reservations include every declaration and every result family.
/// Walk retained algebraic match children directly; exporting each nested
/// prefix would both lose sharing and duplicate the source scan.
pub(super) fn collect_match_carriers(matched: &KernelMatch, variables: &mut CarrierVariables) {
    let mut pending: Vec<_> = matched
        .arguments
        .iter()
        .chain(matched.arms.iter().flat_map(|arm| &arm.bindings))
        .collect();
    let mut export = KernelTermExport::default();
    let mut seen = BTreeSet::new();
    let mut common_seen = BTreeSet::new();
    while let Some(child) = pending.pop() {
        if !common_seen.insert(child.id()) {
            continue;
        }
        if let KernelTermNode::Match(nested) = child.node() {
            if !variables.visit() {
                return;
            }
            if variables.shared_machine_operands.insert(child.id()) {
                pending.extend(
                    nested
                        .arguments
                        .iter()
                        .chain(nested.arms.iter().flat_map(|arm| &arm.bindings)),
                );
            }
        } else if variables.pointer_terms.is_none()
            && let KernelTermNode::Constructor(constructor) = child.node()
        {
            if !variables.visit() {
                return;
            }
            pending.extend(constructor.fields.iter().rev());
        } else if let KernelType::Program(ty) = child.ty()
            && MachineIntegerType::from_program_type(*ty).is_some()
        {
            collect_machine_operand_carriers(MachineOperandView::Shared(child), variables);
        } else if let (KernelType::Algebraic(_), KernelTermNode::Variable(variable)) =
            (child.ty(), child.node())
        {
            // Read in place, charged as the argument and algebraic walks of
            // its exported descriptor were.
            if variables.visit() && variables.visit() {
                variables.algebraic.insert(*variable);
            }
        } else if let Some(pointer) = child
            .pointer_payload()
            .and_then(crate::kernel::SharedPointer::written_view)
        {
            // The handle's written view, charged as the argument and value
            // walks of its exported descriptor were.
            if variables.visit() && variables.visit() {
                collect_pointer_value_components(pointer, variables);
            }
        } else if let Ok(argument) = export.argument(child) {
            collect_argument_carriers(&argument, variables, &mut seen);
        }
        if variables.exhausted() {
            return;
        }
    }
}

fn retained_match_replacements(
    arm: &KernelMatchArm,
    constructor: &KernelConstructor,
    schema: &AlgebraicVariantType,
    export: &mut KernelTermExport,
) -> Option<MatchFieldReplacements> {
    if arm.bindings.len() != constructor.fields.len() {
        return None;
    }
    let mut replacements = MatchFieldReplacements::default();
    for ((binding, field), expected) in arm
        .bindings
        .iter()
        .zip(&constructor.fields)
        .zip(&schema.fields)
    {
        if let (KernelTermNode::Variable(variable), AlgebraicValueType::Program(carrier)) =
            (binding.node(), expected)
            && binding.ty() == &KernelType::Program(*carrier)
            && field.ty() == binding.ty()
            && field.is_shared_machine_operand()
            && let Some(value) = StoredMachineTerm::from_root(field.clone())
        {
            let replacement = TypedProgramValueReplacement::Machine(value);
            if replacements.0.insert(*variable, replacement).is_some() {
                return None;
            }
        } else if let (
            KernelTermNode::Variable(variable),
            AlgebraicValueType::Algebraic { .. } | AlgebraicValueType::Parameter(_),
            KernelType::Algebraic(ty),
        ) = (binding.node(), expected, binding.ty())
            && ty.value_type() == *expected
            && field.ty() == binding.ty()
        {
            // The field's interned term is the replacement: no export, and
            // each use inserts the same handle.
            if replacements.2.insert(*variable, field.clone()).is_some() {
                return None;
            }
        } else {
            let field = constructor.checked_native_field(field, expected, export)?;
            let binding = KernelMatchArm::export_binding(binding, export).ok()?;
            insert_match_field(&mut replacements, &binding, &field, expected)?;
        }
    }
    Some(replacements)
}

impl TermRewrite<'_> {
    pub(in crate::kernel::proof) fn reduce_known_int32_match(
        operand: MachineOperandView<'_>,
    ) -> Option<KernelTerm> {
        let imported;
        let matched = match operand {
            MachineOperandView::Old(value @ OldMachineTerm::AlgebraicMatch { scrutinee, .. })
                if matches!(scrutinee.node, AlgebraicTermNode::Constructor { .. })
                    && is_simple_int32_match(value) =>
            {
                imported = KernelMatch::import_machine(
                    &mut KernelTermImport::default(),
                    MachineIntegerType::Int32,
                    value,
                )?;
                &imported
            }
            MachineOperandView::Shared(root) => {
                let KernelTermNode::Match(matched) = root.node() else {
                    return None;
                };
                if !matches!(matched.arguments[0].node(), KernelTermNode::Constructor(_))
                    || !matched
                        .arms
                        .iter()
                        .zip(&matched.arguments[1..])
                        .all(|(arm, body)| {
                            MachineOperandView::Shared(body).word32_constant().is_some()
                                || matches!(body.node(), KernelTermNode::Variable(_))
                                    && arm.bindings.contains(body)
                        })
                {
                    return None;
                }
                matched
            }
            _ => return None,
        };
        Self::reduce_constructor_match(matched)
    }

    pub(crate) fn reduce_known_integer_match(
        term: &SharedIntegerTerm,
    ) -> Option<SharedIntegerTerm> {
        let IntegerTerm::AlgebraicMatch { scrutinee, .. } = term.as_ref() else {
            return None;
        };
        if !matches!(scrutinee.node, AlgebraicTermNode::Constructor { .. }) {
            return None;
        }
        let root = KernelTermImport::default().integer(term);
        let KernelTermNode::Match(matched) = root.node() else {
            return None;
        };
        let value = Self::reduce_constructor_match(matched)?;
        KernelTermExport::default().integer(&value).ok()
    }

    pub(crate) fn retained_match(
        &mut self,
        matched: &KernelMatch,
    ) -> Result<KernelMatch, RewriteRefusal> {
        let result = self.retained_match_in(matched);
        self.refusal_observed.set(true);
        result
    }

    pub(super) fn retained_match_in(
        &mut self,
        matched: &KernelMatch,
    ) -> Result<KernelMatch, RewriteRefusal> {
        let result = self.rewrite_retained_match_scopes(matched);
        if let Some(refusal) = self.refusal_status() {
            return Err(refusal);
        }
        result.ok_or(RewriteRefusal::UnsupportedScope)
    }

    pub(in crate::kernel) fn reduce_constructor_match(matched: &KernelMatch) -> Option<KernelTerm> {
        Self::empty().reduce_retained_match(matched).ok().flatten()
    }

    /// Select only a checked constructor and substitute its fields simultaneously.
    /// None means the existing checker has no reduction, including symbolic inputs.
    pub(crate) fn reduce_retained_match(
        &mut self,
        matched: &KernelMatch,
    ) -> Result<Option<KernelTerm>, RewriteRefusal> {
        let value = self.reduce_retained_match_in(matched);
        self.refusal_observed.set(true);
        match self.refusal_status() {
            Some(refusal) => Err(refusal),
            None => Ok(value),
        }
    }

    pub(super) fn reduce_retained_match_in(&mut self, matched: &KernelMatch) -> Option<KernelTerm> {
        let scrutinee = &matched.arguments[0];
        let KernelTermNode::Constructor(constructor) = scrutinee.node() else {
            return None;
        };
        let schema = constructor.checked_schema()?;
        let index = matched
            .arms
            .iter()
            .position(|arm| arm.variant == constructor.variant)?;
        let arm = &matched.arms[index];
        let body = &matched.arguments[index + 1];
        let replacements =
            retained_match_replacements(arm, constructor, schema, &mut self.fold_integer_bridge)?;
        self.substitute_match_replacements(replacements, |rewrite| {
            rewrite.rewrite_retained_match_child(body)
        })
    }

    /// The selected arm sees all constructor fields simultaneously. Propagate
    /// refusals before exposing a result to either machine representation.
    pub(super) fn substitute_match_fields<T>(
        &mut self,
        bindings: &[AlgebraicValue],
        fields: &[AlgebraicValue],
        types: &[AlgebraicValueType],
        body: impl FnOnce(&mut TermRewrite<'_>) -> Option<T>,
    ) -> Option<T> {
        if bindings.len() != fields.len() {
            return None;
        }
        self.substitute_match_replacements(match_field_replacements(bindings, fields, types)?, body)
    }

    fn substitute_match_replacements<T>(
        &mut self,
        (program, integer, algebraic): MatchFieldReplacements,
        body: impl FnOnce(&mut TermRewrite<'_>) -> Option<T>,
    ) -> Option<T> {
        let mut rewrite = TermRewrite::for_typed_variable_roots(
            &program,
            &integer,
            std::borrow::Cow::Borrowed(&algebraic),
        );
        let value = body(&mut rewrite);
        self.changed |= rewrite.changed;
        rewrite.refusal_observed.set(true);
        self.unsupported_integer_scope |= rewrite.unsupported_integer_scope;
        self.integer_work_exhausted |= rewrite.integer_work_exhausted;
        #[cfg(test)]
        {
            self.visits += rewrite.visits;
        }
        if self.refusal_status().is_some() {
            return None;
        }
        if value.is_some() {
            self.changed = true;
        }
        value
    }

    pub(super) fn rewrite_retained_match_value_in(
        &mut self,
        matched: &KernelMatch,
        retain_integer_match: bool,
    ) -> Option<KernelTerm> {
        let matched = match self.retained_match_in(matched) {
            Ok(matched) => matched,
            Err(_) => {
                if self.refusal_status().is_none() {
                    self.unsupported_integer_scope = true;
                }
                return None;
            }
        };
        if (renaming() && matches!(matched.result_type, KernelType::Program(_)))
            || (self.preserves_algebraic_matches()
                && matches!(&matched.result_type, KernelType::Algebraic(ty) if !ty.rigid))
            || (retain_integer_match && matched.retains_known_integer_comparison())
        {
            return Some(matched.into_term());
        }
        let reduced = self.reduce_retained_match_in(&matched);
        if self.refusal_status().is_some() {
            return None;
        }
        Some(reduced.unwrap_or_else(|| matched.into_term()))
    }

    fn reserve_retained_match_variables(&mut self, matched: &KernelMatch) -> Option<()> {
        self.ensure_replacement_carriers();
        if self.source_variables_reserved {
            return Some(());
        }
        let mut variables = self.new_carrier_variables();
        collect_match_carriers(matched, &mut variables);
        self.reserve_source_variables(variables);
        (!self.checked_work_exhausted()).then_some(())
    }

    fn rewrite_retained_match_child(&mut self, child: &KernelTerm) -> Option<KernelTerm> {
        // An exact machine source can replace the whole scalar match before
        // its arms are visited. That mode still compares the written word.
        if let KernelTermNode::Match(matched) = child.node()
            && (matches!(child.ty(), KernelType::Algebraic(_))
                || self.bitvector.is_none()
                    && matches!(
                        child.ty(),
                        KernelType::Program(
                            ProgramType::Bool | ProgramType::Float32 | ProgramType::Float64
                        )
                    ))
        {
            self.visit();
            if self.checked_work_exhausted() {
                return None;
            }
            let key = (
                child.id(),
                self.scope_id,
                self.source_disabled,
                self.integer_shadowed,
                self.resolve_registered_loads,
                false,
            );
            let memo = self
                .shared_machine_cache
                .get_or_insert_with(Default::default)
                .clone();
            if let Some(value) = memo.borrow().get(&key).cloned() {
                return Some(value);
            }
            let value = if let Some((from, to)) = self.algebraic
                && matches!(child.ty(), KernelType::Algebraic(_))
                && !self.source_disabled
                && self.retained_algebraic_source_matches(child, from)?
            {
                self.changed = true;
                let replacement = self.rewrite_algebraic_replacement(to);
                KernelTermImport::default().argument(&PureFunctionArgument::algebraic(replacement))
            } else {
                self.rewrite_retained_match_value_in(matched, false)?
            };
            if self.refusal_status().is_some() {
                return None;
            }
            memo.borrow_mut().insert(key, value.clone());
            return Some(value);
        }
        if let KernelType::Program(ty) = child.ty()
            && MachineIntegerType::from_program_type(*ty).is_some()
        {
            return self.shared_machine_operand(child);
        }
        if let Some(value) = self.rewrite_retained_algebraic_child(child) {
            return value;
        }
        let argument = self.fold_integer_bridge.argument(child).ok()?;
        let rewritten = self.argument(&argument);
        if self.refusal_status().is_some() {
            return None;
        }
        // Variable descriptors have no field payload to transport. Other
        // algebraic values may carry pointer evidence that value equality
        // deliberately ignores, so retain the rewritten payload in that case.
        if let (PureFunctionArgument::Algebraic(before), PureFunctionArgument::Algebraic(after)) =
            (&argument, &rewritten)
            && matches!((&before.node, &after.node), (AlgebraicTermNode::Variable(a), AlgebraicTermNode::Variable(b)) if a == b)
            && before.algebraic_type == after.algebraic_type
        {
            return Some(child.clone());
        }
        Some(KernelTermImport::default().argument(&rewritten))
    }

    /// An algebraic variable or constructor whose rewrite substitutes only
    /// typed variables stays interned: a replaced variable is its field's
    /// handle, and a constructor keeps its shared children. None leaves the
    /// child to the native walk, which also covers every other source.
    fn rewrite_retained_algebraic_child(
        &mut self,
        child: &KernelTerm,
    ) -> Option<Option<KernelTerm>> {
        if !matches!(child.ty(), KernelType::Algebraic(_))
            || self.typed_variables.is_none()
            || self.algebraic.is_some()
            || self.comparison_algebraic_reads.is_some()
        {
            return None;
        }
        match child.node() {
            KernelTermNode::Variable(variable) => {
                self.visit();
                if self.checked_work_exhausted() {
                    return Some(None);
                }
                if let Some(mapped) = self.scope.algebraic.get(variable) {
                    return Some(Some(KernelTerm::variable(child.ty().clone(), *mapped)));
                }
                let replacement = self
                    .typed_variables
                    .as_ref()
                    .and_then(|replacements| replacements.algebraic.get(variable))
                    .cloned();
                if replacement.is_some() {
                    self.changed = true;
                }
                Some(Some(replacement.unwrap_or_else(|| child.clone())))
            }
            KernelTermNode::Constructor(constructor)
                if constructor.fields.iter().all(|field| match field.ty() {
                    KernelType::Algebraic(_) | KernelType::Integer => true,
                    KernelType::Program(ty) => MachineIntegerType::from_program_type(*ty).is_some(),
                    _ => false,
                }) =>
            {
                self.visit();
                if self.checked_work_exhausted() {
                    return Some(None);
                }
                let key = (
                    child.id(),
                    self.scope_id,
                    self.source_disabled,
                    self.integer_shadowed,
                    self.resolve_registered_loads,
                    false,
                );
                let memo = self
                    .shared_machine_cache
                    .get_or_insert_with(Default::default)
                    .clone();
                if let Some(value) = memo.borrow().get(&key).cloned() {
                    return Some(Some(value));
                }
                let mut fields = Vec::with_capacity(constructor.fields.len());
                for field in &constructor.fields {
                    let Some(field) = self.rewrite_retained_match_child(field) else {
                        return Some(None);
                    };
                    fields.push(field);
                }
                if self.refusal_status().is_some() {
                    return Some(None);
                }
                let value = if fields == constructor.fields {
                    child.clone()
                } else {
                    KernelConstructor {
                        algebraic_type: constructor.algebraic_type.clone(),
                        variant: constructor.variant.clone(),
                        fields,
                    }
                    .into_term()
                };
                memo.borrow_mut().insert(key, value.clone());
                Some(Some(value))
            }
            _ => None,
        }
    }

    /// Exact native source equality over common constructor and match children.
    /// Native leaves retain AlgebraicTerm's pointer-evidence-insensitive value
    /// equality; arm declarations and order retain the same exact semantics.
    fn retained_algebraic_source_matches(
        &mut self,
        root: &KernelTerm,
        source: &AlgebraicTerm,
    ) -> Option<bool> {
        let mut pending = vec![(root, source)];
        while let Some((root, source)) = pending.pop() {
            self.visit();
            if self.checked_work_exhausted() {
                return None;
            }
            if root.ty() != &KernelType::Algebraic(source.algebraic_type.clone()) {
                return Some(false);
            }
            match (root.node(), &source.node) {
                (KernelTermNode::Variable(left), AlgebraicTermNode::Variable(right)) => {
                    if left != right {
                        return Some(false);
                    }
                }
                (KernelTermNode::Constructor(_), AlgebraicTermNode::Constructor { .. }) => {
                    let source = KernelTermImport::default().algebraic(source);
                    if !root.algebraic_syntax_equal_while(&source, || {
                        self.visit();
                        !self.checked_work_exhausted()
                    })? {
                        return Some(false);
                    }
                }
                (KernelTermNode::Match(matched), AlgebraicTermNode::Match { scrutinee, arms }) => {
                    if matched.arms.len() != arms.len() {
                        return Some(false);
                    }
                    pending.push((&matched.arguments[0], scrutinee));
                    for ((arm, body), source) in
                        matched.arms.iter().zip(&matched.arguments[1..]).zip(arms)
                    {
                        self.visit();
                        if self.checked_work_exhausted() {
                            return None;
                        }
                        if arm.variant != source.variant
                            || arm.bindings.len() != source.bindings.len()
                            || arm.export_bindings(&mut self.fold_integer_bridge).ok()?
                                != source.bindings
                        {
                            return Some(false);
                        }
                        pending.push((body, &source.body));
                    }
                }
                _ => return Some(false),
            }
        }
        Some(true)
    }

    fn rewrite_retained_match_scopes(&mut self, matched: &KernelMatch) -> Option<KernelMatch> {
        self.reserve_retained_match_variables(matched)?;
        let scrutinee = self.rewrite_retained_match_child(&matched.arguments[0])?;
        let mut arms = Vec::with_capacity(matched.arms.len());
        let mut import = KernelTermImport::default();
        for (arm, body) in matched.arms.iter().zip(&matched.arguments[1..]) {
            let (retained, body) = self.in_match_scope(|rewrite, changes| {
                if !rewrite.prepare_match_bindings(arm.bindings.len()) {
                    return None;
                }
                let mut retained = arm.clone();
                for binding in &mut retained.bindings {
                    if let KernelTermNode::Variable(variable) = binding.node()
                        && let KernelType::Program(ty) = binding.ty()
                        && MachineIntegerType::from_program_type(*ty).is_some()
                    {
                        let mapped = rewrite.rewrite_match_binding(
                            BindingCarrier::Program,
                            *variable,
                            changes,
                        )?;
                        if mapped != *variable {
                            *binding = KernelTerm::variable(binding.ty().clone(), mapped);
                        }
                        continue;
                    }
                    let mut source =
                        KernelMatchArm::export_binding(binding, &mut rewrite.fold_integer_bridge)
                            .ok()?;
                    if let Some((carrier, variable)) = binding_variable(&source) {
                        let mapped = rewrite.rewrite_match_binding(carrier, variable, changes)?;
                        if mapped != variable {
                            replace_binding_variable(&mut source, carrier, mapped);
                            *binding = import.match_field(&source);
                        }
                    }
                }
                let body = if rewrite.conditions.is_some() {
                    body.clone()
                } else {
                    rewrite.rewrite_retained_match_child(body)?
                };
                Some((retained, body))
            })?;
            arms.push((retained, body));
            if self.checked_work_exhausted() {
                return None;
            }
        }
        KernelMatch::new(matched.result_type.clone(), scrutinee, arms).ok()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn known_machine_match_substitutes_the_exact_retained_wide_field() {
        for format in [MachineIntegerType::Int128, MachineIntegerType::UInt128] {
            let _session = crate::kernel::VerificationSession::enter();
            let carrier = format.program_type();
            let ty = KernelType::Program(carrier);
            let arm = |bindings| KernelMatchArm {
                variant: "Arm".into(),
                bindings,
                binding_names: Default::default(),
            };
            let symbolic =
                KernelTermImport::default().algebraic(&KernelMatch::test_scrutinee(vec![]));
            let field = KernelMatch::new(
                ty.clone(),
                symbolic,
                vec![(
                    arm(vec![]),
                    KernelTerm::variable(ty.clone(), Variable(996_022)),
                )],
            )
            .unwrap()
            .into_term();
            let binding = KernelTerm::variable(ty.clone(), Variable(996_023));
            for with_integer in [false, true] {
                let mut types = vec![AlgebraicValueType::Program(carrier)];
                let mut fields = vec![field.clone()];
                let mut bindings = vec![binding.clone()];
                if with_integer {
                    types.push(AlgebraicValueType::Integer);
                    fields.push(KernelTerm::variable(KernelType::Integer, Variable(996_024)));
                    bindings.push(KernelTerm::variable(KernelType::Integer, Variable(996_025)));
                }
                let datatype = KernelMatch::test_scrutinee(types);
                let known = KernelConstructor {
                    algebraic_type: datatype.algebraic_type,
                    variant: "Arm".into(),
                    fields,
                }
                .into_term();
                let matched =
                    KernelMatch::new(ty.clone(), known, vec![(arm(bindings), binding.clone())])
                        .unwrap();
                let exports = KernelTermExport::machine_export_count();
                let match_outputs = KernelMatch::scalar_output_count();
                let mut carriers = CarrierVariables::for_rewrite(false);
                collect_match_carriers(&matched, &mut carriers);
                assert!(carriers.program_values.contains(&Variable(996_022)));
                let reduced = TermRewrite::empty()
                    .reduce_retained_match(&matched)
                    .unwrap();
                assert_eq!(reduced, Some(field.clone()));
                assert_eq!(KernelTermExport::machine_export_count(), exports);
                assert_eq!(KernelMatch::scalar_output_count(), match_outputs);
            }
        }
    }

    #[test]
    fn machine_match_comparison_rewrites_the_selected_payload_without_legacy_arms() {
        let _session = VerificationSession::enter();
        for format in [
            MachineIntegerType::Int8,
            MachineIntegerType::UInt8,
            MachineIntegerType::Int16,
            MachineIntegerType::UInt16,
            MachineIntegerType::Int32,
            MachineIntegerType::UInt32,
            MachineIntegerType::Int64,
            MachineIntegerType::UInt64,
            MachineIntegerType::Int128,
            MachineIntegerType::UInt128,
        ] {
            let carrier = format.program_type();
            let ty = KernelType::Program(carrier);
            let symbolic = KernelMatch::test_scrutinee(vec![AlgebraicValueType::Program(carrier)]);
            let payload_id = Variable(996_026);
            let payload = KernelTerm::variable(ty.clone(), payload_id);
            let binding = KernelTerm::variable(ty.clone(), Variable(996_027));
            let other = if format == MachineIntegerType::UInt32 {
                KernelTerm::written_machine_literal(format, 3)
            } else {
                KernelTerm::variable(ty.clone(), Variable(996_028))
            };
            let mut known = symbolic.clone();
            known.node = AlgebraicTermNode::Constructor {
                variant: "Arm".into(),
                fields: vec![AlgebraicValue::Program(
                    format
                        .value_from_term(OldMachineTerm::var(payload_id))
                        .expect("test value admits its written operand"),
                )],
            };
            for (scrutinee, expected) in [(&known, &payload), (&symbolic, &binding)] {
                let matched = KernelMatch::new(
                    ty.clone(),
                    KernelTermImport::default().algebraic(scrutinee),
                    vec![(
                        KernelMatchArm {
                            variant: "Arm".into(),
                            bindings: vec![binding.clone()],
                            binding_names: Default::default(),
                        },
                        binding.clone(),
                    )],
                )
                .unwrap()
                .into_term();
                let predicate = StoredConditionTerm::written_machine_comparison_with_raw_reads(
                    format,
                    CompareRelation::LessThan,
                    [&matched, &other].map(MachineOperandView::Shared),
                );
                let exports = KernelTermExport::machine_export_count();
                let arm_outputs = KernelMatch::scalar_output_count();
                let result = TermRewrite::empty().rewrite_written_field(&predicate);
                let (actual_format, relation, [MachineOperandView::Shared(left), right]) = result
                    .producer_view()
                    .comparison()
                    .expect("rewritten comparison")
                else {
                    panic!("expected a retained machine comparison");
                };
                assert_eq!(
                    (actual_format, relation),
                    (format, CompareRelation::LessThan)
                );
                if format == MachineIntegerType::UInt32 {
                    assert_eq!(
                        right.written_literal_bits(),
                        Some((MachineIntegerType::Int32, 3))
                    );
                } else {
                    assert_eq!(right.variable(), Some(&Variable(996_028)));
                }
                if scrutinee == &known {
                    assert_eq!(left, expected);
                } else {
                    let KernelTermNode::Match(matched) = left.node() else {
                        panic!("unknown scrutinee must preserve its arms");
                    };
                    assert_eq!(matched.arms[0].bindings, std::slice::from_ref(&binding));
                    assert_eq!(&matched.arguments[1], expected);
                }
                assert_eq!(KernelTermExport::machine_export_count(), exports);
                assert_eq!(KernelMatch::scalar_output_count(), arm_outputs);
            }
        }
    }

    #[test]
    fn written_match_comparisons_admit_both_wide_field_carriers() {
        let _session = VerificationSession::enter();
        let formats = [MachineIntegerType::Int128, MachineIntegerType::UInt128];
        let carriers = formats.map(MachineIntegerType::program_type);
        let bindings = [Variable(996_041), Variable(996_042)];
        let payloads = [Variable(996_043), Variable(996_044)];
        let fields = |values: [Variable; 2]| {
            formats
                .into_iter()
                .zip(values)
                .map(|(format, variable)| {
                    AlgebraicValue::Program(
                        format
                            .value_from_term(OldMachineTerm::var(variable))
                            .expect("test value admits its written operand"),
                    )
                })
                .collect()
        };
        let symbolic =
            KernelMatch::test_scrutinee(carriers.map(AlgebraicValueType::Program).to_vec());
        let known = AlgebraicTerm {
            algebraic_type: symbolic.algebraic_type.clone(),
            node: AlgebraicTermNode::Constructor {
                variant: "Arm".into(),
                fields: fields(payloads),
            },
        };
        for (index, format) in formats.into_iter().enumerate() {
            let ty = KernelType::Program(format.program_type());
            let other = KernelTerm::variable(ty.clone(), Variable(996_045));
            for (scrutinee, expected) in [(&known, payloads[index]), (&symbolic, bindings[index])] {
                let word = OldMachineTerm::AlgebraicMatch {
                    scrutinee: Box::new(scrutinee.clone()),
                    arms: vec![AlgebraicBitvectorMatchArm {
                        variant: "Arm".into(),
                        bindings: fields(bindings),
                        body: OldMachineTerm::var(bindings[index]),
                        binding_names: BindingNames::written(&["signed".into(), "unsigned".into()]),
                    }],
                };
                let exports = KernelTermExport::machine_export_count();
                let arm_outputs = KernelMatch::scalar_output_count();
                let fact = StoredConditionTerm::written_machine_comparison_with_raw_reads(
                    format,
                    CompareRelation::LessThan,
                    [
                        MachineOperandView::Old(&word),
                        MachineOperandView::Shared(&other),
                    ],
                );
                let (_, _, [MachineOperandView::Shared(original), _]) =
                    fact.producer_view().comparison().unwrap()
                else {
                    panic!("retained comparison");
                };
                let KernelTermNode::Match(matched) = original.node() else {
                    panic!("retained original match");
                };
                for (binding, carrier) in matched.arms[0].bindings.iter().zip(carriers) {
                    assert_eq!(binding.ty(), &KernelType::Program(carrier));
                }
                let rewritten = TermRewrite::empty().rewrite_written_field(&fact);
                let (_, _, [MachineOperandView::Shared(result), _]) =
                    rewritten.producer_view().comparison().unwrap()
                else {
                    panic!("retained rewritten comparison");
                };
                let selected = if scrutinee == &known {
                    result
                } else {
                    let KernelTermNode::Match(matched) = result.node() else {
                        panic!("symbolic match");
                    };
                    &matched.arguments[1]
                };
                assert_eq!(selected.ty(), &ty);
                assert_eq!(
                    MachineOperandView::Shared(selected).variable(),
                    Some(&expected)
                );
                assert_eq!(KernelTermExport::machine_export_count(), exports);
                assert_eq!(KernelMatch::scalar_output_count(), arm_outputs);
                let (_, [actual, _]) = fact.written_machine_predicate_operands().unwrap();
                assert_eq!(actual, &word);
                let OldMachineTerm::AlgebraicMatch { arms, .. } = actual else {
                    panic!("written arms");
                };
                assert_eq!(arms[0].binding_names.get(0), Some("signed"));
                assert_eq!(arms[0].binding_names.get(1), Some("unsigned"));
            }
        }
    }

    #[test]
    fn retained_int64_match_equality_uses_unsigned_order_premises() {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int64;
        let ty = KernelType::Program(format.program_type());
        let scrutinee = KernelTermImport::default().algebraic(&KernelMatch::test_scrutinee(vec![]));
        let left = KernelMatch::new(
            ty.clone(),
            scrutinee,
            vec![(
                KernelMatchArm {
                    variant: "Arm".into(),
                    bindings: vec![],
                    binding_names: Default::default(),
                },
                KernelTerm::variable(ty.clone(), Variable(996_029)),
            )],
        )
        .unwrap()
        .into_term();
        let right = KernelTerm::variable(ty, Variable(996_030));
        let [a, b] = [&left, &right].map(MachineOperandView::Shared);
        let comparison = StoredConditionTerm::written_machine_comparison_with_raw_reads(
            format,
            CompareRelation::Equal,
            [a, b],
        );
        let before = KernelTermExport::machine_export_count();
        let arm_outputs = KernelMatch::scalar_output_count();
        let facts = HashMap::from([
            (
                StoredConditionTerm::unsigned_word64_order_views(CompareRelation::LessEqual, a, b),
                true,
            ),
            (
                StoredConditionTerm::unsigned_word64_order_views(CompareRelation::LessThan, a, b),
                false,
            ),
        ]);
        let mut rewrite = TermRewrite::empty();
        rewrite.logical_conditions = Some(&facts);
        assert_eq!(
            rewrite
                .rewrite_written_field(&comparison)
                .producer_view()
                .constant(),
            Some(true)
        );
        assert!(!left.has_cached_machine_leaf());
        assert_eq!(KernelTermExport::machine_export_count(), before);
        assert_eq!(KernelMatch::scalar_output_count(), arm_outputs);
    }

    #[test]
    fn known_match_integer_address_uses_the_written_null_comparison() {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int64;
        let ty = KernelType::Program(format.program_type());
        let pointer = Pointer::new(
            Address::symbolic(Variable(996_031)),
            ProgramType::UInt8Pointer,
        );
        let mut scrutinee = KernelMatch::test_scrutinee(vec![]);
        scrutinee.node = AlgebraicTermNode::Constructor {
            variant: "Arm".into(),
            fields: vec![],
        };
        let matched = KernelMatch::new(
            ty,
            KernelTermImport::default().algebraic(&scrutinee),
            vec![(
                KernelMatchArm {
                    variant: "Arm".into(),
                    bindings: vec![],
                    binding_names: Default::default(),
                },
                KernelTerm::rewritten_integer_address(format, &pointer, None),
            )],
        )
        .unwrap()
        .into_term();
        let zero = KernelTerm::written_machine_literal(MachineIntegerType::UInt64, 0)
            .with_machine_observation_type(format);
        let comparison = StoredConditionTerm::written_machine_comparison_with_raw_reads(
            format,
            CompareRelation::Equal,
            [&matched, &zero].map(MachineOperandView::Shared),
        );
        let expected = StoredConditionTerm::address_equal(pointer.address(), &Address::null());
        let before = KernelTermExport::machine_export_count();
        let arm_outputs = KernelMatch::scalar_output_count();
        let result = TermRewrite::empty().rewrite_written_field(&comparison);
        assert!(
            result
                .producer_view()
                .syntax_equal(expected.producer_view())
        );
        assert!(!matched.has_cached_machine_leaf());
        assert_eq!(KernelTermExport::machine_export_count(), before);
        assert_eq!(KernelMatch::scalar_output_count(), arm_outputs);
    }

    #[test]
    fn algebraic_rewrite_preserves_a_simple_int32_comparison_match_after_an_iota_read() {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let ty = KernelType::Program(format.program_type());
        let from =
            KernelMatch::test_scrutinee(vec![AlgebraicValueType::Program(ProgramType::Int32)]);
        let mut to = from.clone();
        to.node = AlgebraicTermNode::Constructor {
            variant: "Arm".into(),
            fields: vec![AlgebraicValue::Program(crate::kernel::int32(
                OldMachineTerm::constant(7),
            ))],
        };
        let binding = KernelTerm::variable(ty.clone(), Variable(996_032));
        let original = KernelMatch::new(
            ty.clone(),
            KernelTermImport::default().algebraic(&from),
            vec![(
                KernelMatchArm {
                    variant: "Arm".into(),
                    bindings: vec![binding.clone()],
                    binding_names: Default::default(),
                },
                binding.clone(),
            )],
        )
        .unwrap()
        .into_term();
        let literal = KernelTerm::written_machine_literal(MachineIntegerType::UInt32, 7)
            .with_machine_observation_type(format);
        let comparison = StoredConditionTerm::written_machine_comparison_with_raw_reads(
            format,
            CompareRelation::Equal,
            [&original, &literal].map(MachineOperandView::Shared),
        );
        let before = KernelTermExport::machine_export_count();
        let arm_outputs = KernelMatch::scalar_output_count();

        let mut rewrite = TermRewrite::new(&from, &to);
        let reduced = rewrite
            .shared_machine_operand(&original)
            .expect("ordinary iota");
        assert_eq!(
            MachineOperandView::Shared(&reduced).word32_constant(),
            Some(7)
        );
        let result = rewrite.rewrite_written_field(&comparison);
        let (_, _, [MachineOperandView::Shared(left), right]) =
            result.producer_view().comparison().unwrap()
        else {
            panic!("expected retained comparison operands");
        };
        let KernelTermNode::Match(matched) = left.node() else {
            panic!("the proof rewrite keeps the written match");
        };
        assert!(matches!(
            matched.arguments[0].node(),
            KernelTermNode::Constructor(_)
        ));
        assert_eq!(matched.arms[0].bindings, std::slice::from_ref(&binding));
        assert_eq!(matched.arguments[1], binding);
        assert_eq!(
            right.written_literal_bits(),
            Some((MachineIntegerType::UInt32, 7))
        );

        let replacement = KernelTerm::variable(ty, Variable(996_033));
        let mut exact = TermRewrite::new(&from, &to);
        exact.bitvector = Some((
            MachineOperandView::Shared(&original),
            MachineOperandView::Shared(&replacement),
        ));
        let result = exact.rewrite_written_field(&comparison);
        assert_eq!(
            result.producer_view().comparison().unwrap().2[0].variable(),
            Some(&Variable(996_033))
        );
        assert!(!original.has_cached_machine_leaf());
        assert!(!left.has_cached_machine_leaf());
        assert_eq!(KernelTermExport::machine_export_count(), before);
        assert_eq!(KernelMatch::scalar_output_count(), arm_outputs);
    }

    #[test]
    fn int32_match_computation_uses_the_selected_arm_without_exporting_the_match() {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let ty = KernelType::Program(ProgramType::Int32);
        let word = |n| KernelTermImport::default().machine(format, &OldMachineTerm::constant(n));
        let binding = KernelTerm::variable(ty.clone(), Variable(7));
        let field = KernelTerm::variable(ty.clone(), Variable(8));
        let symbol =
            KernelMatch::test_scrutinee(vec![AlgebraicValueType::Program(ProgramType::Int32)]);
        let known = KernelConstructor {
            algebraic_type: symbol.algebraic_type.clone(),
            variant: "Arm".into(),
            fields: vec![field.clone()],
        }
        .into_term();
        let unknown = KernelTermImport::default().algebraic(&symbol);
        for (scrutinee, expected) in [(known, Some(field)), (unknown, None)] {
            let matched = KernelMatch::new(
                ty.clone(),
                scrutinee,
                vec![(
                    KernelMatchArm {
                        variant: "Arm".into(),
                        bindings: vec![binding.clone()],
                        binding_names: BindingNames::written(&["payload".into()]),
                    },
                    binding.clone(),
                )],
            )
            .unwrap()
            .into_term();
            let other = word(9);
            let exports = KernelTermExport::machine_export_count();
            let reduced = crate::kernel::proof::fact_reasoning::reduce_known_int32_match_comparison(
                CompareRelation::LessThan,
                [&matched, &other].map(MachineOperandView::Shared),
            );

            assert_eq!(KernelTermExport::machine_export_count(), exports);
            let actual = reduced.as_ref().map(|condition| {
                let KernelTermNode::BoolCompare { arguments, .. } =
                    condition.root().unwrap().node()
                else {
                    panic!("comparison");
                };
                assert_eq!(arguments[1], other);
                arguments[0].clone()
            });
            assert_eq!(actual, expected);

            let value = ExecutionValue::Shared(matched.clone());
            for term in [
                Term::Bitvector32(StoredMachineTerm::from_value(value.clone()).unwrap()),
                Term::ProgramValue(value.into()),
            ] {
                let exports = KernelTermExport::machine_export_count();
                let mut rewrite = TermRewrite::empty();
                let output = rewrite.term(&term);
                assert_eq!(rewrite.refusal(), None);
                let root = match &output {
                    Term::Bitvector32(value) => value.root(),
                    Term::ProgramValue(value) => value.root(),
                    _ => panic!("machine result"),
                };
                assert_eq!(root, Some(expected.as_ref().unwrap_or(&matched)));
                assert_eq!(KernelTermExport::machine_export_count(), exports);
            }
        }
    }

    #[test]
    fn retained_algebraic_children_keep_exact_replacement_and_iota_opacity() {
        let leaf = KernelMatch::test_scrutinee(vec![]);
        let native = AlgebraicTerm {
            algebraic_type: leaf.algebraic_type.clone(),
            node: AlgebraicTermNode::Match {
                scrutinee: Box::new(leaf.clone()),
                arms: vec![AlgebraicResultMatchArm {
                    variant: "Arm".into(),
                    bindings: vec![],
                    binding_names: Default::default(),
                    body: leaf.clone(),
                }],
            },
        };
        let inner = KernelMatch::import_algebraic(&mut KernelTermImport::default(), &native)
            .unwrap()
            .into_term();
        let outer = KernelMatch::new(
            KernelType::Algebraic(leaf.algebraic_type.clone()),
            inner.clone(),
            vec![(
                KernelMatchArm {
                    variant: "Arm".into(),
                    bindings: vec![],
                    binding_names: Default::default(),
                },
                inner,
            )],
        )
        .unwrap();
        let mut replacement = leaf;
        replacement.node = AlgebraicTermNode::Variable(Variable(991997));
        let exports = KernelTermExport::algebraic_export_count();
        let mut rewrite = TermRewrite::new(&native, &replacement);
        assert_eq!(rewrite.reduce_retained_match(&outer).unwrap(), None);
        assert_eq!(KernelTermExport::algebraic_export_count(), exports);
        let result = rewrite.retained_match(&outer).unwrap();
        for child in &result.arguments {
            assert_eq!(
                child.ty(),
                &KernelType::Algebraic(replacement.algebraic_type.clone())
            );
            assert!(matches!(
                child.node(),
                KernelTermNode::Variable(variable) if *variable == Variable(991997)
            ));
            assert_eq!(
                KernelTermExport::default().argument(child),
                Ok(PureFunctionArgument::algebraic(replacement.clone()))
            );
        }
        assert_eq!(KernelTermExport::algebraic_export_count(), exports);
    }

    #[test]
    fn common_numeric_match_reduction_agrees_with_native_checked_fields() {
        for format in [
            MachineIntegerType::Int32,
            MachineIntegerType::UInt64,
            MachineIntegerType::Int128,
            MachineIntegerType::UInt128,
        ] {
            let ty = format.program_type();
            let binding = AlgebraicValue::Program(
                format
                    .value_from_term(OldMachineTerm::var(Variable(7)))
                    .expect("test value admits its written operand"),
            );
            let mut scrutinee = KernelMatch::test_scrutinee(vec![AlgebraicValueType::Program(ty)]);
            scrutinee.node = AlgebraicTermNode::Constructor {
                variant: "Arm".into(),
                fields: vec![AlgebraicValue::Program(
                    format
                        .value_from_term(OldMachineTerm::var(Variable(8)))
                        .expect("test value admits its written operand"),
                )],
            };
            let native = OldMachineTerm::AlgebraicMatch {
                scrutinee: Box::new(scrutinee.clone()),
                arms: vec![AlgebraicBitvectorMatchArm {
                    variant: "Arm".into(),
                    bindings: vec![binding],
                    binding_names: Default::default(),
                    body: OldMachineTerm::var(Variable(7)),
                }],
            };
            let common =
                KernelMatch::import_machine(&mut KernelTermImport::default(), format, &native)
                    .unwrap();
            let result = TermRewrite::empty()
                .reduce_retained_match(&common)
                .unwrap()
                .unwrap();
            assert_eq!(
                KernelTermExport::machine(&result).unwrap(),
                OldMachineTerm::var(Variable(8))
            );
        }
        let mut scrutinee = KernelMatch::test_scrutinee(vec![AlgebraicValueType::Integer]);
        scrutinee.node = AlgebraicTermNode::Constructor {
            variant: "Arm".into(),
            fields: vec![AlgebraicValue::Integer(IntegerTerm::Variable(Variable(8)))],
        };
        let native = IntegerTerm::AlgebraicMatch {
            scrutinee: Box::new(scrutinee),
            arms: vec![AlgebraicIntegerMatchArm {
                variant: "Arm".into(),
                bindings: vec![AlgebraicValue::Integer(IntegerTerm::Variable(Variable(7)))],
                binding_names: Default::default(),
                body: IntegerTerm::Variable(Variable(7)).into(),
            }],
        };
        let common =
            KernelMatch::import_integer(&mut KernelTermImport::default(), &native).unwrap();
        let result = TermRewrite::empty()
            .reduce_retained_match(&common)
            .unwrap()
            .unwrap();
        assert_eq!(
            KernelTermExport::default()
                .integer(&result)
                .unwrap()
                .as_ref(),
            &IntegerTerm::Variable(Variable(8))
        );
    }

    #[test]
    fn nested_scalar_match_rewrite_keeps_unknown_arms_and_selects_the_bound_field() {
        let _session = VerificationSession::enter();
        for ty in [
            ProgramType::Bool,
            ProgramType::Float32,
            ProgramType::Float64,
        ] {
            let value = |variable| {
                ProgramValue::from_bitvector_term(ty, OldMachineTerm::var(Variable(variable)))
                    .unwrap()
            };
            let binding = AlgebraicValue::Program(value(7));
            let symbolic = KernelMatch::test_scrutinee(vec![AlgebraicValueType::Program(ty)]);
            let mut known = symbolic.clone();
            known.node = AlgebraicTermNode::Constructor {
                variant: "Arm".into(),
                fields: vec![AlgebraicValue::Program(value(8))],
            };
            let nested = |scrutinee, body| OldMachineTerm::AlgebraicMatch {
                scrutinee: Box::new(scrutinee),
                arms: vec![AlgebraicBitvectorMatchArm {
                    variant: "Arm".into(),
                    binding_names: Default::default(),
                    bindings: vec![binding.clone()],
                    body,
                }],
            };
            for (source, expected) in [
                (known, OldMachineTerm::var(Variable(8))),
                (
                    symbolic.clone(),
                    nested(symbolic.clone(), OldMachineTerm::var(Variable(7))),
                ),
            ] {
                let input = ProgramValue::from_bitvector_term(
                    ty,
                    nested(
                        symbolic.clone(),
                        nested(source, OldMachineTerm::var(Variable(7))),
                    ),
                )
                .unwrap();
                let root =
                    KernelTermImport::default().argument(&PureFunctionArgument::Value(input));
                let KernelTermNode::Match(outer) = root.node() else {
                    panic!("scalar match")
                };
                let before = KernelMatch::scalar_output_count();
                let rewritten = TermRewrite::empty().retained_match(outer).unwrap();
                assert_eq!(KernelMatch::scalar_output_count(), before);
                assert_eq!(
                    rewritten
                        .export_machine(&mut KernelTermExport::default())
                        .unwrap(),
                    nested(symbolic.clone(), expected)
                );
            }
        }
    }

    #[test]
    fn common_match_rewrite_preserves_integer_capture_and_machine_scopes() {
        let native = IntegerTerm::AlgebraicMatch {
            scrutinee: Box::new(KernelMatch::test_scrutinee(vec![
                AlgebraicValueType::Integer,
            ])),
            arms: vec![AlgebraicIntegerMatchArm {
                variant: "Arm".into(),
                binding_names: Default::default(),
                bindings: vec![AlgebraicValue::Integer(IntegerTerm::Variable(Variable(2)))],
                body: IntegerTerm::Add(
                    IntegerTerm::Variable(Variable(1)).into(),
                    IntegerTerm::Variable(Variable(2)).into(),
                )
                .into(),
            }],
        };
        let common =
            KernelMatch::import_integer(&mut KernelTermImport::default(), &native).unwrap();
        let replacement = IntegerTerm::Variable(Variable(2));
        let renamings = BTreeMap::new();
        let mut old =
            TermRewrite::for_integer_variables(Variable(1), &replacement, false, &renamings);
        let expected = old.integer(&native);
        assert_eq!(old.refusal(), None);
        let mut new =
            TermRewrite::for_integer_variables(Variable(1), &replacement, false, &renamings);
        let actual = new.retained_match(&common).unwrap();
        assert_eq!(
            actual
                .export_integer(&mut KernelTermExport::default())
                .unwrap(),
            expected
        );
        assert!(new.scope.integer.is_empty());
        assert!(!new.integer_shadowed);

        for format in [
            MachineIntegerType::Int32,
            MachineIntegerType::Int128,
            MachineIntegerType::UInt128,
        ] {
            let native = OldMachineTerm::AlgebraicMatch {
                scrutinee: Box::new(KernelMatch::test_scrutinee(vec![
                    AlgebraicValueType::Program(format.program_type()),
                ])),
                arms: vec![AlgebraicBitvectorMatchArm {
                    variant: "Arm".into(),
                    binding_names: Default::default(),
                    bindings: vec![AlgebraicValue::Program(
                        format
                            .value_from_term(OldMachineTerm::var(Variable(2)))
                            .expect("test value admits its written operand"),
                    )],
                    body: OldMachineTerm::written_binary(
                        format,
                        MachineBinaryOp::Add,
                        OldMachineTerm::var(Variable(1)),
                        OldMachineTerm::var(Variable(2)),
                    ),
                }],
            };
            let common =
                KernelMatch::import_machine(&mut KernelTermImport::default(), format, &native)
                    .unwrap();
            for target in [Variable(1), Variable(2)] {
                let source = OldMachineTerm::var(target);
                let replacement = OldMachineTerm::var(Variable(2));
                let mut old = TermRewrite::for_bits(&source, &replacement);
                let expected = old.bits(&native);
                assert_eq!(old.refusal(), None);
                let mut new = TermRewrite::for_bits(&source, &replacement);
                let exports = KernelTermExport::machine_export_count();
                let actual = new.retained_match(&common).unwrap();
                assert_eq!(KernelTermExport::machine_export_count(), exports);
                assert_eq!(
                    actual
                        .export_machine(&mut KernelTermExport::default())
                        .unwrap(),
                    expected
                );
                assert!(new.scope.program_values.is_empty());
            }
        }
    }

    #[test]
    fn common_match_pointer_transport_preserves_states_and_avoids_capture() {
        let _session = VerificationSession::enter();
        let memory = intern_memory(SymbolicMemory::new());
        let source = Variable(3);
        let bound = Variable(2);
        let read = |variable| {
            OldMachineTerm::read_named(
                ProgramPoint::at(&memory),
                Box::new(Address::symbolic(variable)),
                LoadKind::Int32,
            )
        };
        let native = OldMachineTerm::AlgebraicMatch {
            scrutinee: Box::new(KernelMatch::test_scrutinee(vec![
                AlgebraicValueType::Program(ProgramType::Int32Pointer),
            ])),
            arms: vec![AlgebraicBitvectorMatchArm {
                variant: "Arm".into(),
                binding_names: Default::default(),
                bindings: vec![AlgebraicValue::Program(ProgramValue::typed_pointer(
                    Address::symbolic(bound),
                    ProgramType::Int32Pointer,
                ))],
                body: OldMachineTerm::written_binary(
                    MachineIntegerType::Int32,
                    MachineBinaryOp::Add,
                    read(source),
                    read(bound),
                ),
            }],
        };
        let common = KernelMatch::import_machine(
            &mut KernelTermImport::default(),
            MachineIntegerType::Int32,
            &native,
        )
        .unwrap();
        let replacement = Address::symbolic(bound);
        let mut old = TermRewrite::for_pointer_variable(source, &replacement);
        let expected = old.bits(&native);
        assert_eq!(old.refusal(), None);
        let mut new = TermRewrite::for_pointer_variable(source, &replacement);
        let actual = new.retained_match(&common).unwrap();
        assert_eq!(
            actual
                .export_machine(&mut KernelTermExport::default())
                .unwrap(),
            expected
        );
        assert!(new.scope.program_values.is_empty());
    }

    #[test]
    fn retained_algebraic_match_keeps_rewritten_pointer_evidence() {
        use crate::kernel::effective_type::{CAccessClass, CStructClass};
        let class = CAccessClass::Struct(CStructClass::opaque("RetainedPointer"));
        let original = ProgramValue::typed_pointer(
            Address::symbolic(Variable(991940)),
            ProgramType::Int32Pointer,
        );
        let replacement = original
            .clone()
            .with_pointer_object_class(Some(class.clone()));
        assert_eq!(
            original, replacement,
            "value equality intentionally omits pointer evidence"
        );
        let key = AlgebraicValueType::Algebraic {
            name: "PointerBox".into(),
            arguments: vec![],
        };
        let variants: std::sync::Arc<[AlgebraicVariantType]> = vec![AlgebraicVariantType {
            name: "Box".into(),
            fields: vec![AlgebraicValueType::Program(ProgramType::Int32Pointer)],
        }]
        .into();
        let ty = AlgebraicType {
            rigid: false,
            name: "PointerBox".into(),
            arguments: vec![],
            variants: variants.clone(),
            schemas: std::sync::Arc::new(AlgebraicSchemas::new(BTreeMap::from([(key, variants)]))),
        };
        let native = AlgebraicTerm {
            algebraic_type: ty.clone(),
            node: AlgebraicTermNode::Match {
                scrutinee: Box::new(KernelMatch::test_scrutinee(vec![])),
                arms: vec![AlgebraicResultMatchArm {
                    variant: "Arm".into(),
                    binding_names: Default::default(),
                    bindings: vec![],
                    body: AlgebraicTerm {
                        algebraic_type: ty,
                        node: AlgebraicTermNode::Constructor {
                            variant: "Box".into(),
                            fields: vec![AlgebraicValue::Program(original.clone())],
                        },
                    },
                }],
            },
        };
        let common =
            KernelMatch::import_algebraic(&mut KernelTermImport::default(), &native).unwrap();
        let (ProgramValue::Pointer(from), ProgramValue::Pointer(to)) = (&original, &replacement)
        else {
            unreachable!()
        };
        let mut rewrite = TermRewrite::for_pointer_value_exact(from, to);
        let result = rewrite.retained_match(&common).unwrap().into_term();
        let result = KernelTermExport::default().algebraic(&result).unwrap();
        let AlgebraicTermNode::Match { arms, .. } = result.node else {
            unreachable!()
        };
        let AlgebraicTermNode::Constructor { fields, .. } = &arms[0].body.node else {
            unreachable!()
        };
        let AlgebraicValue::Program(ProgramValue::Pointer(pointer)) = &fields[0] else {
            unreachable!()
        };
        assert!(pointer.supports_object_class(&class));
    }

    #[test]
    fn common_match_refusal_restores_scope_and_keeps_the_native_refusal() {
        let source = OldMachineTerm::written_binary(
            MachineIntegerType::Int32,
            MachineBinaryOp::Add,
            OldMachineTerm::var(Variable(1)),
            OldMachineTerm::var(Variable(2)),
        );
        let native = OldMachineTerm::AlgebraicMatch {
            scrutinee: Box::new(KernelMatch::test_scrutinee(vec![
                AlgebraicValueType::Program(ProgramType::Int32),
            ])),
            arms: vec![AlgebraicBitvectorMatchArm {
                variant: "Arm".into(),
                binding_names: Default::default(),
                bindings: vec![AlgebraicValue::Program(crate::kernel::int32(
                    OldMachineTerm::var(Variable(2)),
                ))],
                body: source.clone(),
            }],
        };
        let common = KernelMatch::import_machine(
            &mut KernelTermImport::default(),
            MachineIntegerType::Int32,
            &native,
        )
        .unwrap();
        let replacement = OldMachineTerm::constant(7);
        let mut old = TermRewrite::for_bits(&source, &replacement);
        let _ = old.bits(&native);
        let expected = old
            .refusal()
            .expect("composite source under a C binder refuses");
        let mut new = TermRewrite::for_bits(&source, &replacement);
        assert_eq!(new.retained_match(&common), Err(expected));
        assert!(new.scope.program_values.is_empty());
    }

    #[test]
    fn written_match_rewrite_source_checks_retained_payload_and_binder_keys() {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let binder = Variable(996_026);
        let payload = Variable(996_027);
        for carrier in [MachineIntegerType::Int128, MachineIntegerType::UInt128] {
            let field = |id| {
                AlgebraicValue::Program(
                    carrier
                        .value_from_term(OldMachineTerm::var(id))
                        .expect("test value admits its written operand"),
                )
            };
            let build = |binder, payload| {
                let mut scrutinee = KernelMatch::test_scrutinee(vec![AlgebraicValueType::Program(
                    carrier.program_type(),
                )]);
                scrutinee.node = AlgebraicTermNode::Constructor {
                    variant: "Arm".into(),
                    fields: vec![field(payload)],
                };
                OldMachineTerm::AlgebraicMatch {
                    scrutinee: Box::new(scrutinee),
                    arms: vec![AlgebraicBitvectorMatchArm {
                        variant: "Arm".into(),
                        bindings: vec![field(binder)],
                        binding_names: Default::default(),
                        body: OldMachineTerm::constant(6),
                    }],
                }
            };
            let native = build(binder, payload);
            let retained = KernelTermImport::default().machine(format, &native);
            let operand = MachineOperandView::Shared(&retained);
            let outputs = || {
                (
                    KernelTermExport::algebraic_export_count(),
                    KernelTermExport::machine_export_count(),
                    KernelMatch::scalar_output_count(),
                )
            };
            let before = outputs();
            let mut rewrite = TermRewrite::empty();
            assert!(rewrite.matches_machine_source(&native, operand));
            assert!(!rewrite.matches_machine_source(&build(Variable(996_028), payload), operand));
            assert!(!rewrite.matches_machine_source(&build(binder, Variable(996_029)), operand));
            assert_eq!(outputs(), before);
        }
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../../scaling_tests/kernel/proof/term_rewrite/retained_matches.rs");
}
