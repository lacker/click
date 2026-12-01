//! Pointer substitution's existing Boolean folding policy over shared roots.
use super::*;
use crate::kernel::BooleanOperandView as B;

pub(in crate::kernel) fn substitute_pointer_boolean_value(
    root: &KernelTerm,
    from: Variable,
    to: &Address,
) -> Option<KernelTerm> {
    let mut rewrite = TermRewrite::for_pointer_variable(from, to);
    let mut variables = rewrite.new_carrier_variables();
    let mut pending = vec![root];
    let mut seen = std::collections::HashSet::new();
    let mut seen_integers = BTreeSet::new();
    while let Some(term) = pending.pop() {
        if !seen.insert(term.id()) {
            continue;
        }
        crate::instrumentation::record_deterministic_work(1);
        if let Some(children) = term.boolean_children_and_call_arguments() {
            pending.extend(children.iter().rev());
            continue;
        }
        if term.ty() != &KernelType::Bool {
            collect_argument_carriers(
                &term.boolean_call_argument_descriptor().ok()?,
                &mut variables,
                &mut seen_integers,
            );
            continue;
        }
        let leaf = B::Shared(term);
        if leaf.variable().is_some() || leaf.constant().is_some() {
            continue;
        }
        if let Some((_, operands)) = leaf.machine_arguments() {
            for operand in operands {
                collect_machine_operand_carriers(operand, &mut variables);
            }
        } else if leaf.float_predicate().is_some() {
            collect_condition_view_carriers(leaf, &mut variables);
        } else if let Some(values) = leaf.pointer_values() {
            for value in values {
                for address in value.addresses() {
                    collect_common_address_carriers(address, &mut variables);
                }
            }
        } else if let Some(addresses) = leaf.pointer_addresses() {
            for address in addresses {
                collect_common_address_carriers(&address, &mut variables);
            }
        } else if let Some(offsets) = leaf.pointer_offsets() {
            SharedAddressOffset::visit_pair(&offsets, |node| {
                collect_common_offset_node_carriers(node, &mut variables);
            });
        } else {
            collect_condition_carriers(&leaf.native(), &mut variables);
        }
    }
    rewrite.reserve_source_variables(variables);
    let result = root.map_boolean_call_tree::<()>(|leaf| {
        if leaf.ty() != &KernelType::Bool {
            let descriptor = leaf.boolean_call_argument_descriptor().map_err(|_| ())?;
            let mapped = rewrite.argument(&descriptor);
            return Ok(KernelTermImport::default().boolean_call_operand(mapped));
        }
        if let KernelTermNode::BoolCompare { format, relation, arguments } = leaf.node() {
            let left = rewrite.shared_machine_operand(&arguments[0]).ok_or(())?;
            let right = rewrite.shared_machine_operand(&arguments[1]).ok_or(())?;
            let arguments = [left, right];
            // The native rewrite canonicalizes only a 64-bit address/zero
            // equality here. Other comparisons retain their written node.
            if *format == MachineIntegerType::Int64 && *relation == CompareRelation::Equal {
                let views = arguments.each_ref().map(MachineOperandView::Shared);
                if [(views[0], views[1]), (views[1], views[0])].into_iter().any(|(address, zero)| {
                    zero.uint64_constant() == Some(0)
                        && matches!(address, MachineOperandView::Shared(root)
                            if matches!(root.machine_conversion_leaf(), Some(OldMachineTerm::IntegerAddress(..))))
                }) {
                    return Ok(KernelTerm::boolean_comparison(*format, *relation, arguments));
                }
            }
            return Ok(KernelTerm::boolean_comparison_raw(*format, *relation, arguments));
        }
        if let KernelTermNode::BoolOverflow { format,operation,arguments } = leaf.node() {
            return Ok(KernelTerm::boolean_overflow_raw(*format,*operation,[rewrite.shared_machine_operand(&arguments[0]).ok_or(())?,rewrite.shared_machine_operand(&arguments[1]).ok_or(())?]));
        }
        if let KernelTermNode::PointerEqual(pair) = leaf.node() {
            let [a,b] = pair.arguments();
            let pair = [rewrite.boolean_pointer_value(a).ok_or(())?, rewrite.boolean_pointer_value(b).ok_or(())?];
            return Ok(if renaming() { KernelTerm::pointer_equal_raw(pair) } else { KernelTerm::pointer_equal(pair) });
        }
        if let KernelTermNode::AddressEqual { arguments, .. } = leaf.node() {
            return Ok(KernelTerm::address_equal_raw([
                rewrite.boolean_address(&arguments[0]).ok_or(())?,
                rewrite.boolean_address(&arguments[1]).ok_or(())?,
            ]));
        }
        if let KernelTermNode::AddressOffsetEqual { arguments } = leaf.node() {
            use crate::kernel::{KernelAddressOffset as O, SharedAddressOffset as S};
            let offsets = S::try_map_pair(arguments, |_, node| {
                // This entry point is pointer-variable substitution only:
                // offsets retain their raw shape; registered loads stay closed.
                let node = match node {
                    O::Int32Scaled { value, byte_width } => O::Int32Scaled {
                        value: rewrite.shared_machine_operand(&value).ok_or(())?, byte_width },
                    O::Int64Scaled { value, byte_width, unsigned } => O::Int64Scaled {
                        value: rewrite.shared_machine_operand(&value).ok_or(())?, byte_width, unsigned },
                    node => node,
                };
                node.into_shared().map_err(|_| ())
            })?;
            return Ok(KernelTerm::address_offset_equal_raw(offsets));
        }
        if let KernelTermNode::Variable(variable) = leaf.node() {
            return Ok(rewrite.rewrite_boolean_variable(*variable).kernel_operand());
        }
        if matches!(leaf.node(), KernelTermNode::BoolLiteral(_)) {
            let result = rewrite.rewrite_boolean_literal(&B::Shared(leaf).stored_field());
            if rewrite.refusal().is_some() { return Err(()); }
            return Ok(result.kernel_operand());
        }
        if let Some(result) = rewrite.rewrite_float_predicate(B::Shared(leaf)) {
            return Ok(result.kernel_operand());
        }
        let native = B::Shared(leaf).native();
        let result = rewrite.condition(&native);
        if rewrite.refusal().is_some() { return Err(()); }
        Ok(KernelTermImport::default().stored_condition(&result))
    }, |original, children| {
        match original.node() {
            KernelTermNode::Call { name, .. } => Ok(KernelTerm::checked_call(
                KernelType::Bool,
                name.clone(),
                children.into_iter().map(folded_boolean_call_operand).collect(),
            )),
            KernelTermNode::BoolEqual { .. } => Ok(
                if B::Shared(&children[0]).syntax_equal(B::Shared(&children[1])) {
                    KernelTerm::boolean_literal(true)
                } else { KernelTerm::boolean_equal_raw([children[0].clone(), children[1].clone()]) }
            ),
            KernelTermNode::BoolIf { .. } => {
                let guard = folded_shared_machine_condition(children[0].clone());
                let yes = B::Shared(&children[1]);
                let no = B::Shared(&children[2]);
                Ok(match B::Shared(&guard).constant() {
                    Some(true) => children[1].clone(),
                    Some(false) => children[2].clone(),
                    None if yes.syntax_equal(no) => children[1].clone(),
                    None if yes.constant() == Some(true) && no.constant() == Some(false) => guard,
                    None => KernelTerm::boolean_if_raw([guard, children[1].clone(), children[2].clone()]),
                })
            }
            _ => unreachable!(),
        }
    }).ok();
    result.filter(|_| rewrite.refusal().is_none())
}

/// A Boolean argument was a byte-sized BoolCast at the native call boundary.
fn folded_boolean_call_operand(operand: KernelTerm) -> KernelTerm {
    if let KernelTermNode::AlgebraicEqual { arguments } = operand.node()
        && arguments.iter().all(|argument|
            matches!(argument.node(), KernelTermNode::Constructor(value) if value.fields.is_empty()))
    {
        let condition = B::Shared(&operand).native().into_owned();
        return folded_machine_condition(condition).kernel_operand();
    }
    folded_shared_machine_condition(operand)
}

fn collect_common_address_carriers(
    address: &crate::kernel::SharedAddress,
    variables: &mut CarrierVariables,
) {
    if !variables.visit() {
        return;
    }
    // These entry points substitute variables, not exact pointer terms.
    debug_assert!(variables.pointer_terms.is_none());
    collect_address_base_carriers(address.atom(), variables);
    address
        .offset()
        .visit_root_while(|node| collect_common_offset_node_carriers(node, variables));
}

fn collect_common_offset_node_carriers(
    node: &KernelAddressOffset,
    variables: &mut CarrierVariables,
) -> bool {
    collect_offset_node_carriers(node, variables, |value, variables| {
        collect_machine_operand_carriers(MachineOperandView::Shared(value), variables);
    })
}

impl TermRewrite<'_> {
    /// The raw address policy used by pointer-variable Boolean values and by
    /// native pointer-call substitution. The numeric callback owns binder scope;
    /// this outer entry has no fact-driven or registered-load normalization.
    fn boolean_address(
        &mut self,
        source: &crate::kernel::SharedAddress,
    ) -> Option<crate::kernel::SharedAddress> {
        use crate::kernel::{SharedAddress as A, SharedAddressOffset as S};
        debug_assert!(!self.resolve_registered_loads && self.conditions.is_none());
        let offset = self.rewrite_retained_offset(source.offset()).ok()?;
        let block = source.atom();
        let replacement = self.pointer_variable.and_then(|(from, to)| match block {
            AddressBase::Symbolic(variable) | AddressBase::FunctionSymbolic(variable)
                if *variable == from =>
            {
                Some(to.clone())
            }
            AddressBase::ExternalObject(variable) if *variable == from => {
                Some(to.object_identity())
            }
            _ => None,
        });
        let result = if let Some(replacement) = replacement {
            self.changed = true;
            A::new(
                replacement.block(),
                S::add(replacement.offset.shared().clone(), offset),
            )
        } else {
            // Only the opaque block atom crosses its existing native rewrite
            // boundary. The original shared displacement is handled above.
            let atom = self.pointer(&Address::new(block.clone(), AddressOffset::constant(0)));
            A::new(atom.block(), offset)
        };
        self.refusal().is_none().then_some(result)
    }
}

pub(in crate::kernel) fn substitute_application_address_bits(
    source: &crate::kernel::SharedAddress,
    from: Variable,
    to: &OldMachineTerm,
) -> Option<crate::kernel::SharedAddress> {
    let from = OldMachineTerm::Variable(from);
    let mut rewrite = TermRewrite::for_bits(&from, to);
    let mut variables = rewrite.new_carrier_variables();
    collect_common_address_carriers(source, &mut variables);
    rewrite.reserve_source_variables(variables);
    rewrite.boolean_address(source)
}

pub(in crate::kernel) fn substitute_application_address_pointer(
    source: &crate::kernel::SharedAddress,
    from: Variable,
    to: &Address,
) -> Option<crate::kernel::SharedAddress> {
    let mut rewrite = TermRewrite::for_pointer_variable(from, to);
    let mut variables = rewrite.new_carrier_variables();
    collect_common_address_carriers(source, &mut variables);
    rewrite.reserve_source_variables(variables);
    rewrite.boolean_address(source)
}

impl TermRewrite<'_> {
    /// Complete formal-variable substitution, retaining the native provenance
    /// and opaque-domain policy. This entry has no exact-value or fact rewrite.
    fn boolean_pointer_value(
        &mut self,
        source: &crate::kernel::SharedPointer,
    ) -> Option<crate::kernel::SharedPointer> {
        use crate::kernel::{
            KernelAddressOffset as O, SharedAddress as A, SharedAddressOffset as S,
            SharedPointer as V,
        };
        let (from, to) = self.pointer_variable?;
        debug_assert!(
            self.pointer_value_exact.is_none()
                && self.typed_variables.is_none()
                && !self.pointer_addresses_only
        );
        let p = source.node();
        let base = p
            .address
            .block()
            .address(AddressOffset::constant(0))
            .into_shared();
        let selected = |address: &A| matches!(address.atom(),AddressBase::Symbolic(v)|AddressBase::FunctionSymbolic(v) if *v == from);
        let replacement = (selected(&p.address) && p.provenance.syntax_equal(&base))
            .then(|| Pointer::new(to.clone(), source.as_ptr().node().program_type).into_shared());
        let target_identity = to.object_identity().into_shared();
        let provenance = if let Some(target) = &replacement {
            target.node().provenance.clone()
        } else if selected(&p.provenance) {
            target_identity.clone()
        } else {
            self.boolean_address(&p.provenance)?
        };
        let opaque = match p.array.owner() {
            None => None,
            Some(origin) if replacement.is_some() && origin.syntax_equal(&base) => {
                replacement.as_ref().unwrap().node().array.owner().cloned()
            }
            Some(origin) if selected(origin) => Some(target_identity),
            Some(origin) => Some(self.boolean_address(origin)?),
        };
        // A wide pointer's element count is substituted as a machine operand.
        let count = match source.len() {
            Some(count) => Some(self.shared_machine_operand(count)?),
            None => None,
        };
        let mut mapped = source
            .map_condition_addresses(|address| self.boolean_address(address).ok_or(()), count)
            .ok()?
            .node()
            .clone();
        mapped.provenance = provenance;
        mapped.array = mapped.array.with_owner(opaque);
        if !p.array.is_known()
            && let Some(replacement) = replacement
            && replacement.node().array.is_known()
        {
            // An opaque array object replaced by a known one takes its bounds.
            mapped.array = crate::kernel::primitives::KernelArrayObject::from_parts(
                true,
                replacement.node().array.bounds().cloned(),
                None,
            );
        }
        // Native condition rewriting canonicalizes addresses after replacing
        // the complete value, without rewriting the retained bounds width or
        // the element count.
        let mapped = V::new(mapped);
        let count = mapped.len().cloned();
        mapped
            .map_condition_addresses(
                |address| {
                    let offset = address.offset().try_map_root(|_, node| {
                        let mapped = match node {
                            O::Add([a, b]) => return Ok::<_, ()>(S::add(a, b)),
                            O::Int32Scaled { value, byte_width } => {
                                let index = S::exact_index(&value);
                                if let Some(written) = index.retained_written_operand() {
                                    return Ok(AddressOffset::scale_int32(
                                        crate::kernel::eval::canonical_term(written),
                                        byte_width,
                                    )
                                    .into_shared());
                                }
                                O::Int32Scaled { value, byte_width }
                            }
                            O::Int64Scaled {
                                value,
                                byte_width,
                                unsigned,
                            } => {
                                let index = S::exact_index(&value);
                                if let Some(written) = index.retained_written_operand() {
                                    return Ok(AddressOffset::scale_int64(
                                        crate::kernel::eval::canonical_term(written),
                                        byte_width,
                                        unsigned,
                                    )
                                    .into_shared());
                                }
                                O::Int64Scaled {
                                    value,
                                    byte_width,
                                    unsigned,
                                }
                            }
                            node => node,
                        };
                        mapped.into_shared().map_err(|_| ())
                    })?;
                    Ok::<_, ()>(A::new(address.block(), offset))
                },
                count,
            )
            .ok()
            .filter(|_| self.refusal().is_none())
    }
}

/// Existing native scalar folding at a conditional guard, after substitution.
/// Standalone predicate values retain their raw constructor spelling.
pub(super) fn folded_shared_machine_condition(guard: KernelTerm) -> KernelTerm {
    let mut guard = guard;
    if let KernelTermNode::BoolCompare {
        format,
        relation,
        arguments,
    } = guard.node()
        && super::folds_rewritten_comparison(*format, *relation)
    {
        guard = KernelTerm::boolean_comparison(*format, *relation, arguments.clone());
    } else if let Some(native) = B::Shared(&guard).native_leaf() {
        guard = folded_machine_condition(native.clone()).kernel_operand();
    }
    guard
}
