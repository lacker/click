//! Borrowed root views of machine operands. Inspecting a shared root never
//! requests its boxed expansion; child observations retain child handles.
use super::*;
use crate::kernel::constant_i64;
use crate::kernel::constant_u32;
use crate::kernel::{MachineCastSpelling, ProgramPoint};

// Only written machine variables are cached. Registered-load dependencies are
// resolved by each collector against its current registry, never cached here.
thread_local! {
    static SHARED_MACHINE_READ_USES: std::cell::RefCell<HashMap<(u64, Option<u32>), crate::persistent::PersistentMap<(u64, Option<u32>), KernelTerm>>> = Default::default();
    static SHARED_MACHINE_READS: std::cell::RefCell<crate::id_hash::U64Map<crate::persistent::PersistentMap<u64, KernelTerm>>> = Default::default();
    static SHARED_MACHINE_CONVERSIONS: std::cell::RefCell<crate::id_hash::U64Map<crate::persistent::PersistentMap<u64, KernelTerm>>> = Default::default();
    static SHARED_MACHINE_CARRIERS: std::cell::RefCell<crate::id_hash::U64Map<crate::persistent::PersistentSet<Variable>>> = Default::default();
}

pub(crate) fn clear_shared_machine_variable_cache() {
    super::operand_correspondence::clear();
    clear_shared_value_readings();
    KernelTerm::clear_cast_checks();
    SHARED_MACHINE_CARRIERS.with(|cache| cache.borrow_mut().clear());
    SHARED_MACHINE_CONVERSIONS.with(|cache| cache.borrow_mut().clear());
    SHARED_MACHINE_READS.with(|cache| cache.borrow_mut().clear());
    SHARED_MACHINE_READ_USES.with(|cache| cache.borrow_mut().clear());
}

impl KernelTerm {
    /// Borrow the completed syntax summary when another reader already indexed this root.
    pub(in crate::kernel) fn cached_machine_syntax_variables(
        &self,
    ) -> Option<crate::persistent::PersistentSet<Variable>> {
        SHARED_MACHINE_CARRIERS.with(|cache| cache.borrow().get(&self.id()).cloned())
    }
}

/// Written variables of the shared arithmetic storage fragment. This summary
/// reads no proof facts or load registry; callers resolve dependencies in their
/// own collection mode after the cache borrow has ended. Partial summaries are
/// never cached when the caller's budget is exhausted.
pub(crate) fn shared_machine_syntax_variables(
    root: &KernelTerm,
    mut visit: impl FnMut() -> bool,
) -> Option<crate::persistent::PersistentSet<Variable>> {
    SHARED_MACHINE_CARRIERS.with(|cache| {
        let mut cache = cache.borrow_mut();
        let mut pending = vec![(root, false)];
        while let Some((term, finish)) = pending.pop() {
            if !visit() {
                return None;
            }
            if cache.contains_key(&term.id()) {
                continue;
            }
            let result = match term.node() {
                KernelTermNode::Variable(variable) => {
                    crate::persistent::PersistentSet::default().with_value(*variable)
                }
                KernelTermNode::ThreadHandle(_)
                | KernelTermNode::MachineLiteral(_)
                | KernelTermNode::IntegerToMachine { .. }
                | KernelTermNode::FloatConvert { .. }
                | KernelTermNode::BoolCast { .. }
                | KernelTermNode::MachineObservationInput { .. }
                | KernelTermNode::ApplicationCount(_)
                | KernelTermNode::WrittenMachine(_)
                | KernelTermNode::IntegerAddress { .. }
                | KernelTermNode::MemoryLoad { .. }
                | KernelTermNode::Call { .. }
                | KernelTermNode::Fold(_)
                | KernelTermNode::Match(_) => Default::default(),
                KernelTermNode::MachineWordCall { arguments, .. } => {
                    if !finish {
                        pending.push((term, true));
                        pending.extend(arguments.iter().map(|child| (child, false)));
                        continue;
                    }
                    let mut result = crate::persistent::PersistentSet::default();
                    for child in arguments {
                        let vars = &cache[&child.id()];
                        if result.is_empty() {
                            result = vars.clone();
                            continue;
                        }
                        if result.shares_root_with(vars) {
                            continue;
                        }
                        for var in vars.iter() {
                            if !visit() {
                                return None;
                            }
                            result = result.with_value(*var);
                        }
                    }
                    result
                }
                KernelTermNode::MachineUnary { operand, .. }
                | KernelTermNode::MachineCast { operand, .. } => {
                    if !finish {
                        pending.push((term, true));
                        pending.push((operand, false));
                        continue;
                    }
                    cache[&operand.id()].clone()
                }
                KernelTermNode::MachineBinary {
                    arguments: [left, right],
                    ..
                }
                | KernelTermNode::MachineIf {
                    arguments: [_, left, right],
                } => {
                    if !finish {
                        pending.push((term, true));
                        pending.push((right, false));
                        pending.push((left, false));
                        continue;
                    }
                    let (left, right) = (&cache[&left.id()], &cache[&right.id()]);
                    let (large, small) = if left.len() >= right.len() {
                        (left, right)
                    } else {
                        (right, left)
                    };
                    let mut result = large.clone();
                    if !large.shares_root_with(small) {
                        for variable in small.iter() {
                            if !visit() {
                                return None;
                            }
                            result = result.with_value(*variable);
                        }
                    }
                    result
                }
                _ => unreachable!("shared machine observation storage fragment"),
            };
            cache.insert(term.id(), result);
        }
        Some(cache[&root.id()].clone())
    })
}

/// Conversion leaves carry scoped Integer payloads. Keep those separate from
/// scalar variable names so collectors apply their existing carrier/binder rules.
/// This memo contains syntax only; load registries are read by each caller.
pub(crate) fn shared_machine_conversion_leaves(
    root: &KernelTerm,
    visit: impl FnMut() -> bool,
) -> Option<crate::persistent::PersistentMap<u64, KernelTerm>> {
    if !root.has_machine_conversions() {
        return Some(Default::default());
    }
    shared_machine_selected_leaves(
        root,
        &SHARED_MACHINE_CONVERSIONS,
        |node| {
            matches!(
                node,
                KernelTermNode::IntegerToMachine { .. }
                    | KernelTermNode::FloatConvert { .. }
                    | KernelTermNode::BoolCast { .. }
                    | KernelTermNode::MachineObservationInput { .. }
                    | KernelTermNode::ApplicationCount(_)
                    | KernelTermNode::WrittenMachine(_)
                    | KernelTermNode::IntegerAddress { .. }
                    | KernelTermNode::Call { .. }
                    | KernelTermNode::MachineIf { .. }
                    | KernelTermNode::Fold(_)
                    | KernelTermNode::Match(_)
            )
        },
        visit,
    )
}

/// Selected scalar read nodes. Their addresses and states remain borrowed;
/// this syntax summary reads neither registry metadata nor proof facts.
pub(crate) fn shared_machine_read_leaves(
    root: &KernelTerm,
    visit: impl FnMut() -> bool,
) -> Option<crate::persistent::PersistentMap<u64, KernelTerm>> {
    if !root.has_machine_reads() {
        return Some(Default::default());
    }
    shared_machine_selected_leaves(
        root,
        &SHARED_MACHINE_READS,
        |node| matches!(node, KernelTermNode::MemoryLoad { .. }),
        visit,
    )
}

type SharedLeafCache =
    std::cell::RefCell<crate::id_hash::U64Map<crate::persistent::PersistentMap<u64, KernelTerm>>>;
fn shared_machine_selected_leaves(
    root: &KernelTerm,
    cache: &'static std::thread::LocalKey<SharedLeafCache>,
    is_leaf: fn(&KernelTermNode) -> bool,
    mut visit: impl FnMut() -> bool,
) -> Option<crate::persistent::PersistentMap<u64, KernelTerm>> {
    cache.with(|cache| {
        let mut cache = cache.borrow_mut();
        let mut pending = vec![(root, false)];
        while let Some((term, finish)) = pending.pop() {
            if !visit() {
                return None;
            }
            if cache.contains_key(&term.id()) {
                continue;
            }
            let children: Vec<_> = match term.node() {
                KernelTermNode::MachineIf { arguments } => arguments[1..].iter().collect(),
                KernelTermNode::MachineWordCall { arguments, .. } => arguments.iter().collect(),
                KernelTermNode::MachineBinary { arguments, .. } => arguments.iter().collect(),
                KernelTermNode::MachineUnary { operand, .. }
                | KernelTermNode::MachineCast { operand, .. } => vec![operand],
                _ => Vec::new(),
            };
            if !finish && !children.is_empty() {
                pending.push((term, true));
                pending.extend(children.into_iter().map(|c| (c, false)));
                continue;
            }
            let mut result = crate::persistent::PersistentMap::default();
            if is_leaf(term.node()) {
                // The retained guard crosses the existing Boolean dependency
                // boundary on its own; neither selected word arm is exported.
                let leaf = if let KernelTermNode::MachineIf { arguments } = term.node() {
                    KernelTerm::bool_cast(MachineIntegerType::UInt8, arguments[0].clone())
                        .expect("conditional Bool guard")
                } else {
                    term.clone()
                };
                result.insert(leaf.id(), leaf);
            }
            for child in children {
                let entries = &cache[&child.id()];
                if result.is_empty() {
                    result = entries.clone();
                    continue;
                }
                if result.shares_root_with(entries) {
                    continue;
                }
                let smaller = if result.len() < entries.len() {
                    let smaller = result;
                    result = entries.clone();
                    smaller
                } else {
                    entries.clone()
                };
                for (id, leaf) in smaller.iter() {
                    if !visit() {
                        return None;
                    }
                    result.insert(*id, leaf.clone());
                }
            }
            cache.insert(term.id(), result);
        }
        Some(cache[&root.id()].clone())
    })
}

/// Read occurrences with the inherited native access width. One read can occur
/// under different casts; retain each width, without caching memory availability.
pub(crate) fn shared_machine_read_uses(
    root: &KernelTerm,
    width: Option<u32>,
    mut visit: impl FnMut() -> bool,
) -> Option<crate::persistent::PersistentMap<(u64, Option<u32>), KernelTerm>> {
    if !root.has_machine_reads() {
        return Some(Default::default());
    }
    SHARED_MACHINE_READ_USES.with(|cache| {
        let mut cache = cache.borrow_mut();
        let mut pending = vec![(root, width, false)];
        while let Some((term, width, finish)) = pending.pop() {
            if !visit() {
                return None;
            }
            let key = (term.id(), width);
            if cache.contains_key(&key) {
                continue;
            }
            let children: Vec<_> = match term.node() {
                KernelTermNode::MachineIf { arguments } => {
                    arguments[1..].iter().map(|child| (child, width)).collect()
                }
                KernelTermNode::MachineBinary {
                    format, arguments, ..
                } => {
                    // Preserve binary_wide_term!'s native carrier classification.
                    let width = if !matches!(
                        format,
                        MachineIntegerType::Int32 | MachineIntegerType::UInt32
                    ) {
                        Some(8)
                    } else {
                        width
                    };
                    arguments.iter().map(|child| (child, width)).collect()
                }
                KernelTermNode::MachineCast {
                    encoding: MachineCastSpelling::Generic,
                    source,
                    operand,
                    ..
                } => vec![(operand, Some(source.format().byte_width()))],
                KernelTermNode::MachineUnary { operand, .. }
                | KernelTermNode::MachineCast { operand, .. } => vec![(operand, width)],
                _ => Vec::new(),
            };
            if !finish && !children.is_empty() {
                pending.push((term, width, true));
                pending.extend(
                    children
                        .into_iter()
                        .map(|(child, width)| (child, width, false)),
                );
                continue;
            }
            let mut result = crate::persistent::PersistentMap::default();
            if matches!(
                term.node(),
                KernelTermNode::MemoryLoad { .. } | KernelTermNode::MachineWordCall { .. }
            ) {
                result.insert(key, term.clone());
            }
            for (child, width) in children {
                let entries = &cache[&(child.id(), width)];
                if result.is_empty() {
                    result = entries.clone();
                    continue;
                }
                if result.shares_root_with(entries) {
                    continue;
                }
                let smaller = if result.len() < entries.len() {
                    let smaller = result;
                    result = entries.clone();
                    smaller
                } else {
                    entries.clone()
                };
                for (key, leaf) in smaller.iter() {
                    if !visit() {
                        return None;
                    }
                    result.insert(*key, leaf.clone());
                }
            }
            cache.insert(key, result);
        }
        Some(cache[&(root.id(), width)].clone())
    })
}

// Value relations depend only on syntax. Cache each conversion edge once per
// verification, including refused readings; no fact-context identity is used.
thread_local! {
    static SHARED_VALUE_READINGS: std::cell::RefCell<HashMap<(MachineIntegerType, u64), Option<(MachineIntegerType, KernelTerm)>>> = Default::default();
}

pub(super) fn clear_shared_value_readings() {
    SHARED_VALUE_READINGS.with(|cache| cache.borrow_mut().clear());
}

pub(super) fn shared_value_reading(
    mut ty: MachineIntegerType,
    root: &KernelTerm,
) -> Option<(MachineIntegerType, KernelTerm)> {
    use MachineCastSpelling::Generic;
    SHARED_VALUE_READINGS.with(|cache| {
        let mut cache = cache.borrow_mut();
        let mut term = root.clone();
        let mut path = Vec::new();
        let result = loop {
            crate::instrumentation::record_deterministic_work(1);
            let key = (ty, term.id());
            if let Some(result) = cache.get(&key) {
                break result.clone();
            }
            path.push(key);
            // Rule W reads through a 32-bit sign conversion before checking
            // the resulting root, exactly as machine_value_reading does. σ
            // of σ is kept as written, so the operand is read again at the
            // same format: one cached step per σ node.
            if matches!(ty, MachineIntegerType::Int32 | MachineIntegerType::UInt32)
                && let KernelTermNode::MachineCast {
                    encoding: Generic,
                    source,
                    destination,
                    operand,
                } = term.node()
                && source.format().bits() == 32
                && destination.format().bits() == 32
                && source != destination
            {
                term = operand.clone();
                continue;
            }
            if let KernelTermNode::MachineCast {
                encoding: Generic,
                source,
                destination,
                operand,
            } = term.node()
            {
                if *destination != ty
                    && ty.format().bits() <= 32
                    && ty.format().contains(destination.format())
                {
                    ty = *destination;
                    continue;
                }
                if *destination != ty {
                    break None;
                }
                if ty.format().bits() > source.format().bits()
                    && ty.format().contains(source.format())
                {
                    ty = *source;
                    term = operand.clone();
                    continue;
                }
            }
            // A value-preserving 32-to-64-bit extension node is read as its
            // operand, exactly as the generic widening above.
            if let KernelTermNode::MachineCast {
                encoding,
                source,
                destination,
                operand,
            } = term.node()
                && *destination == ty
                && crate::kernel::machine_integer::conversion::reads_as_operand(
                    *encoding,
                    *source,
                    *destination,
                )
            {
                ty = *source;
                term = operand.clone();
                continue;
            }
            if let KernelTermNode::MachineLiteral(value) = term.node()
                && value.constant_at(ty).is_none()
            {
                break None;
            }
            break Some((ty, term));
        };
        for key in path {
            cache.insert(key, result.clone());
        }
        result
    })
}

/// A written scalar leaf. Its literal format belongs to the spelling, even
/// when a parent observes it at a different machine type.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub(crate) enum WrittenMachineLeaf {
    Literal(MachineIntegerType, u128),
    Variable(Variable),
    ThreadHandle(ThreadHandleId),
}

#[derive(Clone, Copy)]
pub(crate) enum MachineOperandView<'a> {
    Shared(&'a KernelTerm),
    Old(&'a OldMachineTerm),
}

impl OldMachineTerm {
    /// The exact literal format and payload in a still-native word field.
    pub(crate) fn written_literal_bits(&self) -> Option<(MachineIntegerType, u128)> {
        MachineOperandView::from(self).written_literal_bits()
    }

    pub(crate) fn written_word32_bits(&self) -> Option<u128> {
        MachineOperandView::from(self).written_word32_bits()
    }

    /// Borrow a binder or a registered read name from a written word slot.
    pub(crate) fn written_variable(&self) -> Option<&Variable> {
        MachineOperandView::from(self).variable()
    }
}

impl<'a> From<&'a OldMachineTerm> for MachineOperandView<'a> {
    fn from(value: &'a OldMachineTerm) -> Self {
        match value {
            OldMachineTerm::RetainedLiteral(leaf) | OldMachineTerm::SharedLeaf(leaf) => {
                Self::Shared(leaf.root())
            }
            _ => Self::Old(value),
        }
    }
}

impl SharedMachineIntegerTerm {
    /// The existing machine-cast constructor used for a generated checking
    /// premise. Stored terms use the structural `cast_operand` constructor.
    pub(crate) fn checking_cast_operand(&self, destination: MachineIntegerType) -> Self {
        let Some(root) = self.shared_operand() else {
            return Self::intern(
                destination,
                OldMachineTerm::machine_integer_cast(self.ty(), destination, self.value().clone()),
            );
        };
        Self::from_shared(
            destination,
            root.checking_machine_cast_preserving_sign_pairs(self.ty(), destination),
        )
        .expect("checked cast over shared arithmetic")
    }

    /// Add the written cast root without invoking a folding constructor. A
    /// 32-to-64-bit extension is the typed extension node lowering builds,
    /// its one spelling; every other conversion is a generic cast root.
    pub(crate) fn cast_operand(&self, destination: MachineIntegerType) -> Self {
        let extension =
            crate::kernel::machine_integer::conversion::extension_encoding(self.ty(), destination);
        let root = self.shared_operand().cloned().or_else(|| {
            self.captured_machine_application()
                .map(|_| KernelTerm::machine_observation_input(self.ty(), self.clone(), true))
        });
        if let Some(root) = root {
            Self::from_shared(
                destination,
                KernelTerm::machine_cast_shared(
                    extension.unwrap_or(MachineCastSpelling::Generic),
                    self.ty(),
                    destination,
                    root,
                ),
            )
            .expect("cast over shared operand")
        } else if extension.is_some() {
            Self::intern(
                destination,
                crate::kernel::machine_integer::conversion::convert_term(
                    self.ty(),
                    destination,
                    self.value().clone(),
                ),
            )
        } else {
            Self::intern(
                destination,
                OldMachineTerm::Cast {
                    spelling: MachineCastSpelling::Generic,
                    value: Box::new(self.value().clone()),
                    from: self.ty(),
                    to: destination,
                },
            )
        }
    }

    /// Keep the stored Integer or Boolean input for readers that traverse
    /// conversions directly. Other leaves use their existing operand view.
    pub(crate) fn operand_view_preserving_casts(&self) -> MachineOperandView<'_> {
        if let Some(root) = self.shared_operand()
            && matches!(
                root.node(),
                KernelTermNode::IntegerToMachine { .. } | KernelTermNode::BoolCast { .. }
            )
        {
            return MachineOperandView::Shared(root);
        }
        self.operand_view()
    }

    pub(crate) fn operand_view(&self) -> MachineOperandView<'_> {
        match &self.0.operand {
            MachineIntegerOperand::Selected {
                identity: Some(identity),
                ..
            } => identity.operand_view(),
            MachineIntegerOperand::Selected { identity: None, .. } => {
                self.structural_value().into()
            }
            MachineIntegerOperand::ExactShared { producer, .. } => MachineOperandView::Shared(
                producer
                    .shared_operand()
                    .expect("typed observation producer"),
            ),

            MachineIntegerOperand::Shared { term, .. }
                if matches!(
                    term.node(),
                    KernelTermNode::Call { .. } | KernelTermNode::ApplicationCount(_)
                ) || term.node().written_word_slots().is_some()
                    || matches!(
                        term.node(),
                        KernelTermNode::MachineObservationInput { observation, .. }
                            if observation.written_call_parts().is_some()
                    ) =>
            {
                MachineOperandView::Shared(term)
            }
            MachineIntegerOperand::Shared { term, .. } => term
                .machine_conversion_leaf()
                .map(MachineOperandView::Old)
                .unwrap_or(MachineOperandView::Shared(term)),
            MachineIntegerOperand::Application { producer, .. } => producer.native_call().into(),
            MachineIntegerOperand::Written(value)
            | MachineIntegerOperand::ExactWritten { value, .. } => value.written().into(),
        }
    }
}

pub(crate) enum MachineCallWords<'a> {
    Written(&'a [WrittenWordSlot]),
    Native(&'a [OldMachineTerm]),
    Shared(&'a [KernelTerm]),
}

impl<'a> MachineCallWords<'a> {
    pub(crate) fn len(&self) -> usize {
        match self {
            Self::Written(slots) => slots.len(),
            Self::Native(items) => items.len(),
            Self::Shared(items) => items.len(),
        }
    }

    /// Borrow an unsized written argument as selected by this call. Its
    /// constructor and optional carrier remain available in the slot even
    /// when making a machine operand view would require legacy output.
    pub(in crate::kernel) fn retained_word_slot(
        &self,
        index: usize,
    ) -> Option<&'a WrittenWordSlot> {
        let Self::Written(slots) = self else {
            return None;
        };
        slots.get(index)
    }

    /// Borrow one written argument without preparing any sibling.
    pub(crate) fn get(&self, index: usize) -> Option<MachineOperandView<'a>> {
        self.argument(index).map(|(_, operand)| operand)
    }

    /// Borrow an argument with the result format supplied by its own producer, if known.
    /// To descend into a call without requesting its whole word, use [`Self::nested_call`].
    pub(in crate::kernel) fn argument(
        &self,
        index: usize,
    ) -> Option<(Option<MachineIntegerType>, MachineOperandView<'a>)> {
        Some(match self {
            Self::Written(slots) => slots.get(index)?.argument(),
            Self::Native(words) => MachineOperandView::Old(words.get(index)?).word_argument(),
            Self::Shared(words) => MachineOperandView::Shared(words.get(index)?).word_argument(),
        })
    }

    #[cfg(test)]
    /// Borrow the selected call's own format, name and argument slots. A retained
    /// call with no result carrier can lend its children before it has any native output.
    pub(in crate::kernel) fn nested_call(
        &self,
        index: usize,
    ) -> Option<(Option<MachineIntegerType>, &'a str, MachineCallWords<'a>)> {
        if let Some((name, children)) = self.retained_untyped_call(index) {
            return Some((None, name, children));
        }
        let (format, operand) = self.argument(index)?;
        let (name, children) = operand.word_call()?;
        Some((format, name, children))
    }

    /// The selected retained call, with no attempt to read a native argument.
    pub(crate) fn retained_untyped_call(&self, index: usize) -> Option<(&'a str, Self)> {
        let WrittenWordSlot::Call(call) = self.retained_word_slot(index)? else {
            return None;
        };
        crate::instrumentation::record_deterministic_work(1);
        let (name, children) = call.parts();
        Some((name, Self::Written(children)))
    }

    pub(crate) fn retained_untyped_mixed_call(
        &self,
        index: usize,
    ) -> Option<&'a super::super::kernel_term::WrittenMixedCall> {
        let Self::Written(slots) = self else {
            return None;
        };
        let WrittenWordSlot::MixedCall(call) = slots.get(index)? else {
            return None;
        };
        crate::instrumentation::record_deterministic_work(1);
        Some(call)
    }

    pub(crate) fn iter(
        &self,
    ) -> impl ExactSizeIterator<Item = MachineOperandView<'a>> + DoubleEndedIterator + '_ {
        (0..self.len()).map(|i| self.get(i).expect("index within call arity"))
    }
}

pub(crate) struct MachineMatchView<'a> {
    pub(crate) scrutinee: &'a AlgebraicTerm,
    arms: MachineMatchArms<'a>,
}

#[derive(Clone, Copy)]
enum MachineMatchArms<'a> {
    Written(&'a [AlgebraicBitvectorMatchArm]),
    Shared(&'a KernelMatch),
}

enum MachineMatchBindings<'a> {
    Written(&'a [AlgebraicValue]),
    Shared(&'a KernelMatchArm),
}

pub(crate) struct MachineMatchArmView<'a> {
    pub(crate) variant: &'a str,
    pub(crate) binding_names: &'a crate::kernel::BindingNames,
    bindings: MachineMatchBindings<'a>,
    pub(crate) body: MachineOperandView<'a>,
}

impl<'a> MachineMatchArmView<'a> {
    pub(crate) fn written_bindings(&self) -> Option<std::borrow::Cow<'a, [AlgebraicValue]>> {
        use std::borrow::Cow;
        match self.bindings {
            MachineMatchBindings::Written(bindings) => Some(Cow::Borrowed(bindings)),
            MachineMatchBindings::Shared(arm) => Some(Cow::Owned(
                arm.export_bindings(&mut KernelTermExport::default()).ok()?,
            )),
        }
    }
}

impl<'a> MachineMatchView<'a> {
    pub(crate) fn arms(&self) -> impl ExactSizeIterator<Item = MachineMatchArmView<'a>> + '_ {
        let count = match self.arms {
            MachineMatchArms::Written(arms) => arms.len(),
            MachineMatchArms::Shared(matched) => matched.arms.len(),
        };
        (0..count).map(|index| match self.arms {
            MachineMatchArms::Written(arms) => {
                let arm = &arms[index];
                MachineMatchArmView {
                    variant: &arm.variant,
                    binding_names: &arm.binding_names,
                    bindings: MachineMatchBindings::Written(&arm.bindings),
                    body: MachineOperandView::Old(&arm.body),
                }
            }
            MachineMatchArms::Shared(matched) => {
                let arm = &matched.arms[index];
                MachineMatchArmView {
                    variant: &arm.variant,
                    binding_names: &arm.binding_names,
                    bindings: MachineMatchBindings::Shared(arm),
                    body: MachineOperandView::Shared(&matched.arguments[index + 1]),
                }
            }
        })
    }
}

impl<'a> MachineOperandView<'a> {
    pub(crate) fn written_leaf(self) -> Option<WrittenMachineLeaf> {
        use WrittenMachineLeaf as Leaf;
        let written = match self {
            Self::Shared(root) => match root.node() {
                KernelTermNode::ThreadHandle(id) => return Some(Leaf::ThreadHandle(*id)),
                KernelTermNode::Variable(var) => return Some(Leaf::Variable(*var)),
                KernelTermNode::MachineLiteral(literal) => {
                    let (format, bits) = literal.written_bits();
                    return Some(Leaf::Literal(format, bits));
                }
                node if let Some(slot) = node.written_word_slot() => return slot.written_leaf(),
                node if node.written_word_slots().is_some() => return None,
                _ => root.retained_non_call_input()?,
            },
            Self::Old(written) => written,
        };
        Some(match written {
            OldMachineTerm::RetainedLiteral(leaf) | OldMachineTerm::SharedLeaf(leaf) => {
                return Some(leaf.written());
            }
            OldMachineTerm::RetainedVariable(leaf) => Leaf::Variable(*leaf.variable()),
            _ => return None,
        })
    }

    pub(crate) fn thread_handle(self) -> Option<ThreadHandleId> {
        match self.written_leaf()? {
            WrittenMachineLeaf::ThreadHandle(id) => Some(id),
            _ => None,
        }
    }

    pub(crate) fn names_slice_load(self, load: &Load) -> bool {
        self.written_read_point()
            .is_some_and(|(point, address, kind)| {
                kind == LoadKind::SliceCount
                    && point.read_key() == load.point().read_key()
                    && point.written_read_key() == load.point().written_read_key()
                    && address.shared().same_written_producer(load.cell().shared())
            })
    }

    /// Only inspect the selected producer. Untagged calls and conditionals expose
    /// their children through word_call and conditional_view without a guessed carrier.
    pub(in crate::kernel) fn word_argument(self) -> (Option<MachineIntegerType>, Self) {
        let format = match self {
            Self::Shared(root) => match root.ty() {
                KernelType::Program(ty) => MachineIntegerType::from_program_type(*ty),
                _ => None,
            },
            Self::Old(OldMachineTerm::RetainedLiteral(leaf) | OldMachineTerm::SharedLeaf(leaf)) => {
                return leaf.word_argument();
            }
            Self::Old(OldMachineTerm::RetainedVariable(variable)) => {
                return (None, Self::Shared(variable.root()));
            }
            Self::Old(OldMachineTerm::RetainedUnary(unary)) => Some(unary.parts().0),
            Self::Old(OldMachineTerm::PureApplicationCount(_)) => Some(MachineIntegerType::UInt64),
            Self::Old(
                OldMachineTerm::RetainedBinary { format, .. }
                | OldMachineTerm::Cast { to: format, .. }
                | OldMachineTerm::BoolCast { to: format, .. }
                | OldMachineTerm::IntegerToMachine {
                    destination: format,
                    ..
                },
            ) => Some(*format),
            Self::Old(_) => None,
        };
        (format, self)
    }

    pub(crate) fn word_call(self) -> Option<(&'a str, MachineCallWords<'a>)> {
        match self {
            Self::Shared(root) if let Some((name, slots)) = root.node().written_word_slots() => {
                Some((name, MachineCallWords::Written(slots)))
            }
            Self::Shared(root)
                if let Some(call) = root
                    .written_machine_slot()
                    .and_then(|slot| slot.root())
                    .and_then(|producer| Self::Shared(producer).word_call()) =>
            {
                Some(call)
            }
            Self::Shared(root) => match root.node() {
                KernelTermNode::MachineWordCall { name, arguments } => {
                    Some((name, MachineCallWords::Shared(arguments)))
                }
                KernelTermNode::MachineObservationInput { observation, .. }
                    if let Some((name, slots)) = observation.written_call_parts() =>
                {
                    Some((name, MachineCallWords::Written(slots)))
                }
                KernelTermNode::MachineObservationInput { .. }
                | KernelTermNode::WrittenMachine(_)
                | KernelTermNode::ImportedScalar(_) => root
                    .retained_non_call_input()
                    .or_else(|| root.written_machine_input())
                    .and_then(|word| Self::Old(word).word_call()),
                _ => None,
            },
            Self::Old(OldMachineTerm::PureFunctionApplication { name, arguments }) => {
                Some((name, MachineCallWords::Native(arguments)))
            }
            _ => None,
        }
    }

    /// The exact address supplied by a numeric pointer observation.
    pub(crate) fn integer_address(self) -> Option<&'a SharedAddress> {
        self.integer_address_parts().map(|(address, _)| address)
    }

    pub(crate) fn integer_address_parts(
        self,
    ) -> Option<(
        &'a SharedAddress,
        Option<&'a crate::kernel::effective_type::CAccessClass>,
    )> {
        let native = match self {
            Self::Old(value) => value,
            Self::Shared(root) => match root.node() {
                KernelTermNode::IntegerAddress {
                    address,
                    object_class,
                    ..
                } => return Some((address, object_class.as_ref())),
                _ => root
                    .written_machine_input()
                    .or_else(|| root.retained_non_call_input())?,
            },
        };
        match native {
            OldMachineTerm::IntegerAddress(pointer, class) => {
                Some((pointer.shared(), class.0.as_ref()))
            }
            _ => None,
        }
    }

    /// Match the producer of a named read or address, including its written declaration.
    pub(crate) fn same_written_cell(self, other: Self) -> bool {
        if let Some((point, address, kind)) = self.written_read_parts() {
            return other.reads_written_cell(point, address.shared(), kind);
        }
        matches!((self.integer_address_parts(), other.integer_address_parts()),
            (Some((a, c)), Some((b, d))) if a.same_written_producer(b) && c == d)
    }

    pub(crate) fn reads_written_cell(
        self,
        point: &ProgramPoint,
        address: &SharedAddress,
        kind: LoadKind,
    ) -> bool {
        self.written_read_parts().is_some_and(|(at, cell, load)| {
            at.read_key() == point.read_key()
                && at.written_read_key() == point.written_read_key()
                && load == kind
                && cell.shared().same_written_producer(address)
        })
    }

    /// An unsigned address masked by one less than a power-of-two alignment.
    pub(crate) fn pointer_alignment<A>(
        self,
        address: impl Fn(Self) -> Option<A>,
    ) -> Option<(A, u64)> {
        let (MachineIntegerType::UInt64, MachineBinaryOp::BitwiseAnd, [left, right]) =
            self.binary()?
        else {
            return None;
        };
        let (pointer, mask) = if let Some(pointer) = address(left) {
            (pointer, right)
        } else {
            (address(right)?, left)
        };
        let alignment = mask.uint64_constant()?.checked_add(1)?;
        alignment.is_power_of_two().then_some((pointer, alignment))
    }

    pub(crate) fn is_match(self) -> bool {
        matches!(self, Self::Old(OldMachineTerm::AlgebraicMatch { .. }))
            || matches!(self, Self::Shared(root) if matches!(root.node(), KernelTermNode::Match(_)))
    }

    /// The selected scrutinee alone; equality-premise selection does not need arms.
    pub(crate) fn match_scrutinee(self) -> Option<&'a AlgebraicTerm> {
        match self {
            Self::Old(OldMachineTerm::AlgebraicMatch { scrutinee, .. }) => Some(scrutinee),
            Self::Shared(root) if let Some(slot) = root.node().written_word_slot() => {
                Some(slot.match_scrutinee()?.old_form())
            }
            Self::Shared(root) if let KernelTermNode::WrittenMachine(input) = root.node() => root
                .retained_address_index(input.format())?
                .match_scrutinee(),
            Self::Shared(root)
                if let KernelTermNode::MachineObservationInput { observation, .. } =
                    root.node() =>
            {
                observation.match_scrutinee()
            }
            Self::Shared(root) => match root.node() {
                KernelTermNode::Match(matched) => matched.arguments[0].algebraic_native_term(),
                _ => match root.written_machine_slot().and_then(|value| value.root()) {
                    Some(producer) => Self::Shared(producer).match_scrutinee(),
                    None => Self::Old(root.written_machine_input()?).match_scrutinee(),
                },
            },
            _ => None,
        }
    }

    /// Borrow the written arms. A caller can read one body or explicitly
    /// request its declarations without preparing the other arms.
    pub(crate) fn matched(self) -> Option<MachineMatchView<'a>> {
        let arms = match self {
            Self::Old(OldMachineTerm::AlgebraicMatch { arms, .. }) => {
                MachineMatchArms::Written(arms)
            }
            Self::Shared(root) if let KernelTermNode::Match(matched) = root.node() => {
                MachineMatchArms::Shared(matched)
            }
            _ => return None,
        };
        Some(MachineMatchView {
            scrutinee: self.match_scrutinee()?,
            arms,
        })
    }

    /// The exact written producer of a slice length.
    pub(crate) fn counted_application(self) -> Option<&'a SharedPureApplication> {
        let written = match self {
            Self::Shared(root) => match root.node() {
                KernelTermNode::ApplicationCount(count) => return Some(&count.application),
                node => {
                    if let Some(WrittenWordSlot::Count(application, _)) = node.written_word_slot() {
                        return Some(application);
                    }
                    root.written_machine_input()
                        .or_else(|| root.retained_non_call_input())?
                }
            },
            Self::Old(written) => written,
        };
        match written {
            OldMachineTerm::PureApplicationCount(application) => Some(application),
            _ => None,
        }
    }

    pub(crate) fn fold(self) -> Option<(Variable, Variable, [Self; 4])> {
        if let Some(value) = self.retained_native_input() {
            return Self::Old(value).fold();
        }
        match self {
            Self::Shared(root) => match root.node() {
                KernelTermNode::Fold(fold) => Some((
                    fold.accumulator,
                    fold.item,
                    fold.arguments.each_ref().map(Self::Shared),
                )),
                _ => None,
            },
            Self::Old(OldMachineTerm::RangeFold {
                start,
                end,
                initial,
                accumulator,
                item,
                body,
            }) => Some((
                *accumulator,
                *item,
                [
                    start.as_ref(),
                    end.as_ref(),
                    initial.as_ref(),
                    body.as_ref(),
                ]
                .map(Self::Old),
            )),
            _ => None,
        }
    }

    /// Borrow the guard and arms without exporting the guard's expression DAG.
    pub(crate) fn conditional_view(self) -> Option<(BooleanOperandView<'a>, [Self; 2])> {
        match self {
            Self::Shared(root) => match root.node() {
                KernelTermNode::MachineIf { arguments } => Some((
                    BooleanOperandView::Shared(&arguments[0]),
                    [Self::Shared(&arguments[1]), Self::Shared(&arguments[2])],
                )),
                node if node.written_word_slots().is_some() => None,
                _ => root
                    .retained_non_call_input()
                    .or_else(|| root.written_machine_input())
                    .and_then(|leaf| Self::Old(leaf).conditional_view()),
            },
            Self::Old(OldMachineTerm::If {
                condition,
                then_term,
                else_term,
            }) => Some((
                condition.producer_view(),
                [Self::Old(then_term), Self::Old(else_term)],
            )),
            _ => None,
        }
    }

    /// Borrow an already-native operand embedded in a shared root.
    fn retained_native_input(self) -> Option<&'a OldMachineTerm> {
        let Self::Shared(root) = self else {
            return None;
        };
        root.retained_non_call_input()
    }

    /// Retain the guard as written, including the producer of a native input.
    pub(crate) fn boolean_conversion(self) -> Option<(MachineIntegerType, StoredConditionTerm)> {
        match self {
            Self::Shared(root) => match root.node() {
                KernelTermNode::BoolCast {
                    destination,
                    operand,
                } => Some((
                    *destination,
                    StoredConditionTerm::from_root(operand.clone())?,
                )),
                _ => Self::Old(self.retained_native_input()?).boolean_conversion(),
            },
            Self::Old(OldMachineTerm::BoolCast { to, value }) => Some((*to, value.clone())),
            Self::Old(_) => None,
        }
    }

    /// Read the written Integer handle, including an explicitly retained argument.
    pub(crate) fn integer_conversion(self) -> Option<(MachineIntegerType, &'a KernelTerm)> {
        let (destination, operand) = match self {
            Self::Shared(root) => match root.node() {
                KernelTermNode::IntegerToMachine {
                    destination,
                    operand,
                } => (*destination, operand),
                _ => return Self::Old(self.retained_native_input()?).integer_conversion(),
            },
            Self::Old(OldMachineTerm::IntegerToMachine { destination, value }) => {
                (*destination, value.root())
            }
            Self::Old(_) => return None,
        };
        Some((
            destination,
            crate::kernel::machine_integer::comparison::written_integer_operand_root(operand),
        ))
    }

    /// The written Integer handle for consumers that keep or traverse the operand.
    pub(crate) fn stored_integer_conversion(
        self,
    ) -> Option<(MachineIntegerType, SharedIntegerTerm)> {
        self.integer_conversion()
            .map(|(destination, root)| (destination, SharedIntegerTerm::from_root(root.clone())))
    }

    pub(crate) fn integer_conversion_destination(self) -> Option<MachineIntegerType> {
        self.integer_conversion()
            .map(|(destination, _)| destination)
    }

    /// Read an in-range literal conversion for checking, without exporting
    /// a shared operand or evaluating a compound Integer expression.
    pub(crate) fn checked_literal_integer_conversion(
        self,
    ) -> Option<(MachineIntegerType, MachineIntegerConstant)> {
        let (destination, operand) = self.integer_conversion()?;
        let KernelTermNode::IntegerLiteral(literal) = operand.node() else {
            return None;
        };
        Some((
            destination,
            MachineIntegerConstant::from_integer(destination.format(), literal)?,
        ))
    }

    /// Read kind alone does not require a native address compatibility view.
    pub(crate) fn read_kind(self) -> Option<LoadKind> {
        match self {
            Self::Shared(root) => match root.node() {
                KernelTermNode::MemoryLoad { kind, .. } => Some(*kind),
                KernelTermNode::MachineObservationInput { .. }
                | KernelTermNode::WrittenMachine(_) => {
                    Self::Old(self.retained_native_input()?).read_kind()
                }
                _ => None,
            },
            Self::Old(OldMachineTerm::MemoryLoad(_, _, kind)) => Some(*kind),
            Self::Old(_) => None,
        }
    }

    /// Native compatibility view of a selected read. Shared addresses are adapted
    /// once at the read leaf; surrounding arithmetic is never exported.
    pub(crate) fn read(self) -> Option<(SharedMemory, &'a Address, LoadKind)> {
        let (point, address, kind) = self.read_point()?;
        Some((point.seen_memory(), address, kind))
    }

    /// Inspect the original word inside a generic scalar or call argument.
    pub(crate) fn written_input_view(self) -> Self {
        match self {
            Self::Shared(root) if let Some(input) = root.written_machine_input() => {
                Self::Old(input)
            }
            _ => self,
        }
    }

    /// Inspect a written load, including a scalar supplied by a call argument.
    pub(crate) fn written_read_point(self) -> Option<(&'a ProgramPoint, Address, LoadKind)> {
        match self {
            Self::Shared(root) => {
                if let Some(slot) = root.node().written_word_slot() {
                    return slot.written_read_point();
                }
                if root.node().written_word_slots().is_some() {
                    return None;
                }
                if let Some(input) = root
                    .written_machine_input()
                    .or_else(|| root.retained_non_call_input())
                {
                    Self::Old(input).written_read_point()
                } else {
                    root.written_read_descriptor()
                }
            }
            Self::Old(OldMachineTerm::MemoryLoad(point, address, kind)) => {
                Some((point.point(), address.address().clone(), *kind))
            }
            Self::Old(_) => None,
        }
    }

    pub(crate) fn written_cell(self) -> Option<(crate::kernel::KernelMemoryRead, LoadKind)> {
        let (point, address, kind) = self.written_read_parts()?;
        Some((
            crate::kernel::KernelMemoryRead::at(point.clone(), address),
            kind,
        ))
    }

    pub(crate) fn written_read_parts(self) -> Option<(&'a ProgramPoint, &'a Address, LoadKind)> {
        if let Self::Shared(root) = self
            && let Some(input) = root.written_machine_input()
        {
            return Self::Old(input).read_point();
        }
        self.read_point()
    }

    pub(in crate::kernel) fn read_point(self) -> Option<(&'a ProgramPoint, &'a Address, LoadKind)> {
        match self {
            Self::Shared(root) => root
                .borrowed_read_descriptor()
                .or_else(|| Self::Old(root.retained_non_call_input()?).read_point()),
            Self::Old(OldMachineTerm::MemoryLoad(point, address, kind)) => {
                Some((point.point(), address.address(), *kind))
            }
            Self::Old(_) => None,
        }
    }

    /// The exact generic 8/16-to-32-bit widening recognized by the native
    /// word reader. Inspect only this root; retain the operand's handle.
    pub(crate) fn narrow_widening32_operand(self) -> Option<(MachineIntegerType, Self)> {
        let (MachineCastSpelling::Generic, source, destination, operand) = self.cast()? else {
            return None;
        };
        crate::kernel::is_narrow_widening32(source, destination).then_some((source, operand))
    }

    /// Retain the written carrier at one fixed interpretation for indexed
    /// matching. This changes no node and reads no proof facts.
    pub(crate) fn retain(self, ty: MachineIntegerType) -> SharedMachineIntegerTerm {
        self.try_retain(ty).expect("shared operand fragment")
    }

    pub(crate) fn try_retain(self, ty: MachineIntegerType) -> Option<SharedMachineIntegerTerm> {
        match self {
            Self::Old(value) => Some(SharedMachineIntegerTerm::intern(ty, value.clone())),
            Self::Shared(term) => SharedMachineIntegerTerm::arithmetic_observation(
                ty,
                term.with_machine_observation_type(ty),
            ),
        }
    }

    pub(crate) fn accepts_cast_operand(mut self, mut ty: MachineIntegerType) -> bool {
        loop {
            if let Some(value) = self.written_literal() {
                return value.constant_at(ty).is_some();
            }
            if self.variable().is_some() {
                return true;
            }
            if ty.format().bits() == 128
                && let Some(kind) = self.read_kind()
            {
                return LoadKind::of_type(ty.program_type()) == Some(kind);
            }
            if let Self::Old(value) = self {
                return ty.accepts_cast_operand(value);
            }
            if let Some(value) = self.retained_native_input() {
                return ty.accepts_cast_operand(value);
            }
            if let Some(destination) = self.integer_conversion_destination() {
                crate::instrumentation::record_deterministic_work(1);
                return destination == ty;
            }
            if let Some((MachineCastSpelling::Generic, source, destination, operand)) = self.cast()
            {
                if destination != ty {
                    return false;
                }
                if ty.format().bits() > source.format().bits()
                    && ty.format().contains(source.format())
                {
                    ty = source;
                    self = operand;
                    continue;
                }
                return true;
            }
            return ty.format().bits() != 128;
        }
    }

    pub(crate) fn cast(
        self,
    ) -> Option<(
        crate::kernel::MachineCastSpelling,
        MachineIntegerType,
        MachineIntegerType,
        Self,
    )> {
        if PredicateWord::from_view(self).is_some() {
            return None;
        }
        if let Some(value) = self.retained_native_input() {
            return Self::Old(value).cast();
        }

        match self {
            Self::Shared(term) => match term.node() {
                KernelTermNode::MachineCast {
                    encoding,
                    source,
                    destination,
                    operand,
                } => Some((*encoding, *source, *destination, Self::Shared(operand))),
                _ => None,
            },
            Self::Old(OldMachineTerm::Cast {
                spelling,
                from,
                to,
                value,
            }) => Some((*spelling, *from, *to, Self::Old(value))),
            Self::Old(_) => None,
        }
    }

    pub(crate) fn variable(self) -> Option<&'a Variable> {
        if let Self::Shared(root) = self
            && let Some(WrittenWordSlot::Leaf(leaf, _)) = root.node().written_word_slot()
        {
            return match leaf {
                crate::kernel::execution_value::WrittenOperandLeaf::Variable(variable) => {
                    Some(variable.variable())
                }
                _ => None,
            };
        }
        if let Some(value) = self.retained_native_input() {
            return Self::Old(value).variable();
        }

        match self {
            Self::Shared(term) => match term.node() {
                KernelTermNode::Variable(variable) => Some(variable),
                _ => None,
            },
            Self::Old(OldMachineTerm::RetainedVariable(leaf)) => Some(leaf.variable()),
            Self::Old(_) => None,
        }
    }

    /// An old shift may spell its count at a different width from the word.
    /// Use the count's explicit format when present. A bare old variable
    /// has no independently written format and inherits the operator's.
    pub(in crate::kernel) fn binary_right_format(
        self,
        operator: MachineBinaryOp,
        format: MachineIntegerType,
    ) -> MachineIntegerType {
        if !operator.is_shift() {
            return format;
        }
        let written = match self {
            Self::Shared(root) => match root.ty() {
                KernelType::Program(ty) => MachineIntegerType::from_program_type(*ty),
                _ => None,
            },
            Self::Old(
                OldMachineTerm::RetainedBinary { format, .. }
                | OldMachineTerm::Cast { to: format, .. }
                | OldMachineTerm::BoolCast { to: format, .. }
                | OldMachineTerm::IntegerToMachine {
                    destination: format,
                    ..
                },
            ) => Some(*format),
            Self::Old(OldMachineTerm::RetainedUnary(unary)) => Some(unary.parts().0),
            Self::Old(OldMachineTerm::PureApplicationCount(_)) => Some(MachineIntegerType::UInt64),
            Self::Old(OldMachineTerm::MemoryLoad(_, _, kind)) => kind.written_integer_format(),
            Self::Old(word) => word.written_literal_bits().map(|(written, _)| written),
        };
        written.unwrap_or(format)
    }

    pub(crate) fn binary(self) -> Option<(MachineIntegerType, MachineBinaryOp, [Self; 2])> {
        if let Some(value) = self.retained_native_input() {
            return Self::Old(value).binary();
        }

        match self {
            Self::Shared(term) => match term.node() {
                KernelTermNode::MachineBinary {
                    format,
                    operator,
                    arguments,
                } => Some((
                    *format,
                    *operator,
                    [Self::Shared(&arguments[0]), Self::Shared(&arguments[1])],
                )),
                _ => None,
            },
            Self::Old(OldMachineTerm::RetainedBinary {
                format,
                op,
                left,
                right,
            }) => Some((
                *format,
                *op,
                [Self::Shared(left.root()), Self::Shared(right.root())],
            )),
            Self::Old(_) => None,
        }
    }

    pub(crate) fn unary(self) -> Option<(MachineIntegerType, MachineUnaryOp, Self)> {
        if let Some(value) = self.retained_native_input() {
            return Self::Old(value).unary();
        }

        match self {
            Self::Shared(term) => match term.node() {
                KernelTermNode::MachineUnary {
                    format,
                    operator,
                    operand,
                } => Some((*format, *operator, Self::Shared(operand))),
                _ => None,
            },
            Self::Old(OldMachineTerm::RetainedUnary(unary)) => {
                let (format, op, operand) = unary.parts();
                Some((format, op, Self::Shared(operand)))
            }
            _ => None,
        }
    }

    /// The legacy signed-32 constant-offset shapes, inspected at the root.
    pub(crate) fn int32_add_const_base(self, value: u32) -> Option<Self> {
        let (MachineIntegerType::Int32, crate::kernel::MachineBinaryOp::Add, [left, right]) =
            self.binary()?
        else {
            return None;
        };
        let wanted = Some(WrittenMachineLeaf::Literal(
            MachineIntegerType::Int32,
            u128::from(value),
        ));
        if right.written_leaf() == wanted {
            Some(left)
        } else if left.written_leaf() == wanted {
            Some(right)
        } else {
            None
        }
    }

    pub(crate) fn int32_add_const_parts(self) -> Option<(Self, u32)> {
        let (MachineIntegerType::Int32, crate::kernel::MachineBinaryOp::Add, [left, right]) =
            self.binary()?
        else {
            return None;
        };
        if let Some(WrittenMachineLeaf::Literal(MachineIntegerType::Int32, value)) =
            right.written_leaf()
        {
            Some((left, constant_u32(value)))
        } else if let Some(WrittenMachineLeaf::Literal(MachineIntegerType::Int32, value)) =
            left.written_leaf()
        {
            Some((right, constant_u32(value)))
        } else {
            None
        }
    }

    pub(crate) fn int32_subtract_const_parts(self) -> Option<(Self, u32)> {
        let (MachineIntegerType::Int32, crate::kernel::MachineBinaryOp::Subtract, [left, right]) =
            self.binary()?
        else {
            return None;
        };
        let Some(WrittenMachineLeaf::Literal(MachineIntegerType::Int32, value)) =
            right.written_leaf()
        else {
            return None;
        };
        Some((left, constant_u32(value)))
    }

    /// Read the exact written bits, independently of the observation's type.
    pub(crate) fn written_literal_bits(self) -> Option<(MachineIntegerType, u128)> {
        match self.written_leaf()? {
            WrittenMachineLeaf::Literal(format, bits) => Some((format, bits)),
            _ => None,
        }
    }

    /// A literal at either 32- or 64-bit word width, with either signedness.
    pub(crate) fn is_written_word_literal(self) -> bool {
        self.written_literal_bits()
            .is_some_and(|(format, _)| matches!(format.format().bits(), 32 | 64))
    }

    /// The literal at this root, keeping its written width and signedness.
    pub(crate) fn written_literal(self) -> Option<KernelMachineLiteral> {
        if let Self::Shared(root) = self
            && let KernelTermNode::MachineLiteral(literal) = root.node()
        {
            return (!matches!(literal, KernelMachineLiteral::Unmasked(..)))
                .then(|| literal.clone());
        }
        let (format, bits) = self.written_literal_bits()?;
        (bits <= format.format().mask()).then(|| KernelMachineLiteral::from_term_bits(format, bits))
    }

    /// Compatibility payload for callers that own a native word.
    pub(crate) fn literal(self) -> Option<OldMachineTerm> {
        if let Some(value) = self.retained_native_input() {
            return Self::Old(value).literal();
        }

        match self {
            Self::Shared(term) if matches!(term.node(), KernelTermNode::MachineLiteral(_)) => {
                crate::instrumentation::record_deterministic_work(1);
                term.retained_machine_leaf()
            }
            Self::Old(value) if is_machine_constant(value) => Some(value.clone()),
            _ => None,
        }
    }

    /// Compare with the written endpoint constructed by the int32 segment
    /// lowering, including its ordinary add-one reductions.
    pub(crate) fn is_int32_successor_of(self, start: Self) -> bool {
        let format = MachineIntegerType::Int32;
        match start {
            Self::Old(start) => {
                let end = OldMachineTerm::add(start.clone(), OldMachineTerm::constant(1));
                crate::kernel::machine_operand_syntax_cmp(self, MachineOperandView::Old(&end))
                    .is_eq()
            }
            Self::Shared(start) => {
                let children = [start.clone(), KernelTerm::machine_word(format, 1)];
                let sum = KernelTerm::machine_binary_shared(
                    format,
                    MachineBinaryOp::Add,
                    children.clone(),
                );
                let expected =
                    crate::kernel::proof::equality_rewrite::rebuild_normalized_machine_node(
                        &sum, &children,
                    )
                    .expect("int32 addition has a normalized result");
                crate::kernel::machine_operand_syntax_cmp(
                    self,
                    MachineOperandView::Shared(&expected),
                )
                .is_eq()
            }
        }
    }

    /// The two written 32-bit literal forms. Constant-valued operations retain
    /// their own roots and are read separately by `word32_constant`.
    /// Full payload of either written 32-bit spelling, including high bits
    /// supplied by unsized word slots. Exact zero and one tests compare this value.
    pub(crate) fn written_word32_bits(self) -> Option<u128> {
        match self.written_literal_bits()? {
            (MachineIntegerType::Int32 | MachineIntegerType::UInt32, bits) => Some(bits),
            _ => None,
        }
    }

    pub(crate) fn written_word32(self) -> Option<u32> {
        self.written_word32_bits().map(|bits| bits as u32)
    }

    pub(crate) fn word32_constant(self) -> Option<u32> {
        match self {
            Self::Old(value) => value.as_const(),
            Self::Shared(term) => term.machine_constant_reading()?.word32(),
        }
    }

    pub(crate) fn uint64_constant(self) -> Option<u64> {
        match self {
            Self::Old(value) => value.uint64_as_const(),
            Self::Shared(term) => term.machine_constant_reading()?.unsigned64(),
        }
    }

    pub(crate) fn int64_constant(self) -> Option<i64> {
        match self {
            Self::Old(value) => value.int64_as_const(),
            Self::Shared(term) => term.machine_constant_reading()?.signed64(),
        }
    }

    /// The legacy int64 root-width range, without expanding a shared cast or
    /// arithmetic operand. Generic casts deliberately retain their old refusal.
    /// A root-local unsigned bound, shared by native comparison constructors
    /// and retained shift domains. It never consults facts or walks a prefix.
    pub(crate) fn unsigned32_upper_bound(self) -> u32 {
        if let Some(value) = self.written_word32() {
            return value;
        }
        if let Some((format, MachineBinaryOp::BitwiseAnd, [a, b])) = self.binary()
            && format.format().bits() == 32
        {
            return [a, b]
                .into_iter()
                .find_map(Self::written_word32)
                .unwrap_or(u32::MAX);
        }
        if let Some((MachineCastSpelling::UInt32From64, _, _, operand)) = self.cast()
            && let Some((MachineIntegerType::UInt64, MachineBinaryOp::ShiftRight, [_, count])) =
                operand.binary()
            && let Some(WrittenMachineLeaf::Literal(_, bits)) = count.written_leaf()
            && bits < 64
        {
            return (u64::MAX >> bits as u32).min(u32::MAX as u64) as u32;
        }
        u32::MAX
    }

    pub(crate) fn int64_width_interval(self) -> Option<(i64, i64)> {
        use crate::kernel::MachineCastSpelling as E;
        if let Some(WrittenMachineLeaf::Literal(MachineIntegerType::Int64, value)) =
            self.written_leaf()
        {
            return Some((constant_i64(value), constant_i64(value)));
        }
        match self.cast() {
            Some((E::Int64From32, _, _, _)) => {
                return Some((i64::from(i32::MIN), i64::from(i32::MAX)));
            }
            Some((E::Int64FromUInt32, _, _, _)) => return Some((0, i64::from(u32::MAX))),
            _ => {}
        }
        let (MachineIntegerType::Int64, MachineBinaryOp::BitwiseAnd, [left, right]) =
            self.binary()?
        else {
            return None;
        };
        let mask = left.int64_constant().or_else(|| right.int64_constant())?;
        (mask >= 0).then_some((0, mask))
    }

    pub(crate) fn root_width(self) -> Option<CarrierWidth> {
        match self {
            Self::Old(value) => crate::kernel::root_width(value),
            Self::Shared(term) => match term.node() {
                KernelTermNode::MachineBinary { format, .. }
                | KernelTermNode::MachineUnary { format, .. } => {
                    Some(CarrierWidth::of_machine_type(*format))
                }
                KernelTermNode::MachineCast { destination, .. }
                | KernelTermNode::IntegerToMachine { destination, .. }
                | KernelTermNode::BoolCast { destination, .. } => {
                    Some(CarrierWidth::of_machine_type(*destination))
                }
                KernelTermNode::ThreadHandle(_) => Some(CarrierWidth::Bits64),
                KernelTermNode::MachineLiteral(literal) => {
                    Some(CarrierWidth::of_machine_type(literal.written_bits().0))
                }
                KernelTermNode::MachineWordCall { .. }
                | KernelTermNode::Call { .. }
                | KernelTermNode::Variable(_)
                | KernelTermNode::FloatConvert { .. }
                | KernelTermNode::MachineIf { .. }
                | KernelTermNode::Fold(_)
                | KernelTermNode::Match(_) => None,
                KernelTermNode::MemoryLoad { kind, .. } => Some(CarrierWidth::of_load(*kind)),
                _ => Self::Old(term.machine_conversion_leaf()?).root_width(),
            },
        }
    }

    pub(crate) fn observe(self, ty: MachineIntegerType) -> Option<IntegerTerm> {
        if let Some(literal) = self.written_literal() {
            return Some(IntegerTerm::constant(literal.constant_at(ty)?.to_integer()));
        }
        if let Self::Shared(term) = self
            && !term.has_opaque_observation_boundary()
            && matches!(
                term.node(),
                KernelTermNode::IntegerToMachine { .. } | KernelTermNode::BoolCast { .. }
            )
        {
            // Only an exact Integer-to-128 conversion is a wide observation.
            if ty.format().bits() == 128
                && !matches!(term.node(), KernelTermNode::IntegerToMachine { destination, .. } if *destination == ty)
            {
                return None;
            }
            let root = if let Some((destination, written)) = self.integer_conversion() {
                KernelTerm::integer_to_machine(destination, written.clone()).ok()?
            } else {
                term.clone()
            };
            return Some(IntegerTerm::Machine(SharedMachineIntegerTerm::from_shared(
                ty,
                root.with_machine_observation_type(ty),
            )?));
        }
        if let Self::Shared(term) = self
            && matches!(term.node(), KernelTermNode::Call { .. })
        {
            // The bounded native 128-bit profile does not admit call roots.
            if ty.format().bits() == 128 {
                return None;
            }
            return Some(IntegerTerm::Machine(
                SharedMachineIntegerTerm::observe_call_root(
                    ty,
                    term.with_machine_observation_type(ty),
                )?,
            ));
        }
        if let Self::Shared(term) = self
            && let Some(value) = term.machine_conversion_leaf()
        {
            return Self::Old(value).observe(ty);
        }
        match self {
            Self::Shared(term)
                if ty.format().bits() == 128
                    && !matches!(term.node(), KernelTermNode::Variable(_))
                    && !matches!(self.read(), Some((_, _, kind))
                        if LoadKind::of_type(ty.program_type()) == Some(kind))
                    && !matches!(self.cast(), Some((MachineCastSpelling::Generic, source, destination, operand))
                        if destination == ty && operand.accepts_cast_operand(source)) =>
            {
                None
            }
            Self::Shared(term) => {
                let (read_ty, read) = if matches!(term.node(), KernelTermNode::MachineCast { .. }) {
                    shared_value_reading(ty, term)?
                } else {
                    (ty, term.clone())
                };
                if let KernelTermNode::MachineLiteral(value) = read.node() {
                    return Some(IntegerTerm::constant(
                        value.constant_at(read_ty)?.to_integer(),
                    ));
                }
                let observed_ty = match term.node() {
                    KernelTermNode::MachineCast {
                        encoding: MachineCastSpelling::Generic,
                        destination,
                        ..
                    } if *destination != ty
                        && ty.format().bits() <= 32
                        && ty.format().contains(destination.format()) =>
                    {
                        *destination
                    }
                    _ => ty,
                };
                Some(IntegerTerm::Machine(
                    SharedMachineIntegerTerm::observe_shared(
                        observed_ty,
                        term.with_machine_observation_type(observed_ty),
                    )?,
                ))
            }
            Self::Old(value) => IntegerTerm::from_machine(ty, value.clone()),
        }
    }

    /// Select one read for the existing read-over-write adapter. Shared reads
    /// lend their retained native leaf; compatibility variables cost O(1).
    /// Explicit shared operators are never recursively resolved here.
    pub(crate) fn read_source(self) -> Option<std::borrow::Cow<'a, OldMachineTerm>> {
        if let Self::Shared(root) = self
            && let Some(value) = root.machine_conversion_leaf()
        {
            return Self::Old(value).read_source();
        }

        match self {
            Self::Old(value) => Some(std::borrow::Cow::Borrowed(value)),
            Self::Shared(term) => match term.node() {
                KernelTermNode::ThreadHandle(_) => {
                    term.retained_machine_leaf().map(std::borrow::Cow::Owned)
                }
                KernelTermNode::Variable(variable) => Some(std::borrow::Cow::Owned(
                    term.retained_machine_leaf()
                        .unwrap_or_else(|| OldMachineTerm::var(*variable)),
                )),
                KernelTermNode::MemoryLoad { .. } => Some(std::borrow::Cow::Borrowed(
                    term.machine_read_leaf().expect("read leaf"),
                )),
                _ => None,
            },
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn importing_a_written_literal_preserves_bits_above_its_format() {
        let _session = crate::kernel::VerificationSession::enter();
        let bits = (1u128 << 100) | 1;
        for format in [
            MachineIntegerType::Int8,
            MachineIntegerType::UInt32,
            MachineIntegerType::Int64,
        ] {
            let input = OldMachineTerm::literal_word(format, bits);
            let root = KernelTermImport::default().machine(MachineIntegerType::UInt64, &input);
            let view = MachineOperandView::Shared(&root);
            assert_eq!(view.written_literal_bits(), Some((format, bits)));
            assert!(view.written_literal().is_none());
            assert!(root.machine_literal().is_none());
            assert!(root.machine_constant_reading().is_none());
            assert_eq!(
                crate::kernel::KernelTermExport::machine(&root).unwrap(),
                input
            );
        }
    }

    #[test]
    fn written_literals_read_each_carrier_without_exporting_or_folding() {
        use MachineIntegerType::*;
        let formats = [
            Int8, UInt8, Int16, UInt16, Int32, UInt32, Int64, UInt64, Int128, UInt128,
        ];
        let _session = crate::kernel::VerificationSession::enter();
        for source in formats {
            let bits = source.format().mask();
            let native = OldMachineTerm::literal_word(source, bits);
            assert_eq!(native.written_literal_bits(), Some((source, bits)));
            let typed = KernelTerm::machine_word(source, bits);
            let before = KernelTermExport::machine_export_count();
            for view in [
                MachineOperandView::from(&native),
                MachineOperandView::Shared(&typed),
            ] {
                let literal = view.written_literal().unwrap();
                assert_eq!(literal.written_bits(), (source, bits));
                for destination in formats {
                    let expected = (destination == source
                        || destination.format().bits() == 32 && source.format().bits() == 32)
                        .then_some(bits);
                    assert_eq!(literal.constant_at(destination).map(|v| v.bits()), expected);
                    assert_eq!(view.accepts_cast_operand(destination), expected.is_some());
                    assert_eq!(
                        view.observe(destination),
                        expected.map(|bits| IntegerTerm::constant(
                            MachineIntegerConstant::from_term_bits(destination.format(), bits)
                                .to_integer(),
                        )),
                    );
                }
            }
            assert_eq!(KernelTermExport::machine_export_count(), before);
        }
        let one = KernelTerm::int32_literal(1);
        let sum =
            KernelTerm::machine_binary_shared(Int32, MachineBinaryOp::Add, [one.clone(), one]);
        assert_eq!(MachineOperandView::Shared(&sum).written_literal(), None);
    }

    #[test]
    fn unsized_literal_roots_keep_high_bits_across_native_word_slots() {
        let _session = crate::kernel::VerificationSession::enter();
        let bits = (1u128 << 100) | 1;
        for format in [
            MachineIntegerType::Int8,
            MachineIntegerType::UInt32,
            MachineIntegerType::Int64,
        ] {
            let root = KernelTerm::written_machine_literal(format, bits);
            let view = MachineOperandView::Shared(&root);
            assert_eq!(view.written_literal_bits(), Some((format, bits)));
            assert!(view.written_literal().is_none());
            assert_ne!(root, KernelTerm::machine_word(format, bits));
            let stored = root.retained_machine_leaf().unwrap();
            assert_eq!(stored.written_literal_bits(), Some((format, bits)));
            assert_eq!(KernelTermExport::machine(&root).unwrap(), stored);
            assert!(stored.as_machine_constant().is_none());
            let before = KernelTermExport::machine_export_count();
            let observed = SharedMachineIntegerTerm::intern(MachineIntegerType::UInt64, stored);
            assert_eq!(
                observed.value().written_literal_bits(),
                Some((format, bits))
            );
            let MachineOperandView::Shared(producer) = MachineOperandView::from(observed.value())
            else {
                panic!("expected the supplied literal producer");
            };
            assert_eq!(producer, &root);
            assert_eq!(KernelTermExport::machine_export_count(), before);
        }
    }

    #[test]
    fn conversion_observations_preserve_numeric_identity_and_wide_refusals() {
        use crate::kernel::{KernelTermExport, StoredConditionTerm, VerificationSession};
        use MachineIntegerType as Ty;
        let _session = VerificationSession::enter();
        let integer: SharedIntegerTerm = IntegerTerm::Variable(Variable(990320)).into();
        let guard = StoredConditionTerm::variable(Variable(990321));
        for destination in [Ty::UInt8, Ty::Int32, Ty::UInt64, Ty::Int128, Ty::UInt128] {
            for (root, written) in [
                (
                    KernelTerm::integer_to_machine(destination, integer.root().clone()).unwrap(),
                    OldMachineTerm::IntegerToMachine {
                        destination,
                        value: integer.clone(),
                    },
                ),
                (
                    KernelTerm::bool_cast(destination, guard.kernel_operand()).unwrap(),
                    OldMachineTerm::BoolCast {
                        to: destination,
                        value: guard.clone(),
                    },
                ),
            ] {
                for observation in [Ty::UInt8, Ty::Int32, Ty::UInt64, Ty::Int128, Ty::UInt128] {
                    let expected = MachineOperandView::Old(&written).observe(observation);
                    let exports = KernelTermExport::integer_export_count();
                    assert_eq!(
                        MachineOperandView::Shared(&root).observe(observation),
                        expected
                    );
                    assert_eq!(KernelTermExport::integer_export_count(), exports);
                    assert!(!root.has_cached_machine_leaf());
                }
            }
        }
    }

    #[test]
    fn checking_casts_preserve_native_composition_without_exporting() {
        use crate::kernel::{KernelTermExport, KernelTermImport, MachineBinaryOp};
        let _session = crate::kernel::VerificationSession::enter();
        let value = OldMachineTerm::written_binary(
            MachineIntegerType::Int32,
            MachineBinaryOp::Add,
            OldMachineTerm::var(Variable(990301)),
            OldMachineTerm::var(Variable(990302)),
        );
        for original in [
            MachineIntegerType::Int16,
            MachineIntegerType::UInt32,
            MachineIntegerType::Int32,
            MachineIntegerType::Int64,
        ] {
            for source in [MachineIntegerType::UInt32, MachineIntegerType::Int32] {
                for destination in [
                    MachineIntegerType::UInt32,
                    MachineIntegerType::Int32,
                    MachineIntegerType::Int16,
                ] {
                    let child = if matches!(
                        original,
                        MachineIntegerType::Int32 | MachineIntegerType::UInt32
                    ) {
                        value.clone()
                    } else {
                        OldMachineTerm::var(Variable(990303))
                    };
                    let value = OldMachineTerm::Cast {
                        spelling: MachineCastSpelling::Generic,
                        from: original,
                        to: source,
                        value: Box::new(child),
                    };
                    let root = KernelTermImport::default()
                        .machine_arithmetic(source, &value)
                        .unwrap();
                    let shared = SharedMachineIntegerTerm::from_shared(source, root).unwrap();
                    let exports = KernelTermExport::machine_export_count();
                    let result = shared.checking_cast_operand(destination);
                    assert_eq!(KernelTermExport::machine_export_count(), exports);
                    assert_eq!(
                        *result.value(),
                        OldMachineTerm::machine_integer_cast(source, destination, value)
                    );
                }
            }
        }
    }

    #[test]
    fn checking_literal_casts_preserve_the_destination_carrier() {
        use crate::kernel::machine_integer::FORMATS;
        let _session = crate::kernel::VerificationSession::enter();
        for written in FORMATS {
            let constant =
                MachineIntegerConstant::from_bits(written.format(), written.format().mask())
                    .unwrap();
            let literal = written.constant_term(constant).unwrap();
            for source in FORMATS {
                let root = KernelTermImport::default().machine(source, &literal);
                let KernelTermNode::MachineLiteral(value) = root.node() else {
                    panic!("expected literal")
                };
                assert_eq!(
                    value.constant_at(source),
                    source.constant_from_term(&literal)
                );
                if value.constant_at(source).is_none() {
                    continue;
                }
                for destination in FORMATS {
                    let cast = root.checking_machine_cast(source, destination);
                    assert_eq!(
                        KernelTermExport::machine(&cast).unwrap(),
                        OldMachineTerm::machine_integer_cast(source, destination, literal.clone()),
                        "{written:?} read as {source:?} converted to {destination:?}"
                    );
                }
            }
        }
    }

    #[test]
    fn cached_machine_constants_match_legacy_readings() {
        let _session = crate::kernel::VerificationSession::enter();
        use MachineBinaryOp::*;
        for ty in crate::kernel::machine_integer::FORMATS {
            let literal = |n: i64| {
                ty.constant_term(
                    MachineIntegerConstant::from_bits(
                        ty.format(),
                        (n as u128) & ty.format().mask(),
                    )
                    .unwrap(),
                )
                .unwrap()
            };
            let check = |boxed: OldMachineTerm| {
                let shared = KernelTermImport::default().machine(ty, &boxed);
                let cached = MachineOperandView::Shared(&shared);
                assert_eq!(cached.word32_constant(), boxed.as_const(), "{boxed:?}");
                assert_eq!(cached.int64_constant(), boxed.int64_as_const(), "{boxed:?}");
                assert_eq!(
                    cached.uint64_constant(),
                    boxed.uint64_as_const(),
                    "{boxed:?}"
                );
                assert!(matches!(
                    shared.node(),
                    KernelTermNode::MachineBinary { .. } | KernelTermNode::MachineUnary { .. }
                ));
            };
            // A signed 64-bit operator may read an unsigned word's bits.
            // The converse and cross-width operands retain their refusal.
            for operand in [
                OldMachineTerm::constant(u32::MAX),
                OldMachineTerm::int64_constant(-1),
                OldMachineTerm::uint64_constant(u64::MAX),
            ] {
                check(OldMachineTerm::written_unary(
                    ty,
                    MachineUnaryOp::BitwiseNot,
                    operand,
                ));
            }
            for a in [
                0,
                1,
                -1,
                i32::MIN as i64,
                i32::MAX as i64,
                i64::MIN,
                i64::MAX,
            ] {
                check(OldMachineTerm::written_unary(
                    ty,
                    MachineUnaryOp::BitwiseNot,
                    literal(a),
                ));
                for b in [0, 1, -1, 31, 32, 63, 64] {
                    for op in [
                        Add, Subtract, Multiply, Divide, Remainder, ShiftLeft, ShiftRight,
                        BitwiseAnd, BitwiseOr, BitwiseXor,
                    ] {
                        let inner = OldMachineTerm::written_binary(ty, op, literal(a), literal(b));
                        check(inner.clone());
                        check(OldMachineTerm::written_binary(
                            ty,
                            ShiftRight,
                            literal(a),
                            inner.clone(),
                        ));
                        check(OldMachineTerm::written_binary(ty, Add, inner, literal(1)));
                    }
                }
            }
        }
    }

    #[test]
    fn wide_shifts_require_a_literal_count_that_fits_the_width() {
        use MachineIntegerType::{Int32, Int64, UInt64};
        let _session = crate::kernel::VerificationSession::enter();
        for format in [Int64, UInt64] {
            for (count, count_format, expected) in [
                (OldMachineTerm::constant(63), Int32, Some(1)),
                (OldMachineTerm::uint64_constant(64), UInt64, None),
                (OldMachineTerm::int64_constant(-1), Int64, None),
                (OldMachineTerm::uint64_constant(1 << 32), UInt64, None),
                (
                    OldMachineTerm::written_binary(
                        UInt64,
                        MachineBinaryOp::Add,
                        OldMachineTerm::uint64_constant(1),
                        OldMachineTerm::uint64_constant(0),
                    ),
                    UInt64,
                    None,
                ),
            ] {
                let term = OldMachineTerm::written_binary(
                    format,
                    MachineBinaryOp::ShiftRight,
                    OldMachineTerm::uint64_constant(u64::MAX),
                    count,
                );
                let root = KernelTermImport::default().machine(format, &term);
                let arithmetic = KernelTermImport::default()
                    .machine_arithmetic(format, &term)
                    .unwrap();
                let observed =
                    KernelTerm::retained_machine_operand(format, MachineOperandView::Old(&term));
                for path in [&root, &arithmetic, &observed] {
                    let KernelTermNode::MachineBinary { arguments, .. } = path.node() else {
                        panic!("expected shift")
                    };
                    assert_eq!(
                        arguments[1].ty(),
                        &KernelType::Program(count_format.program_type())
                    );
                }
                let operand = MachineOperandView::Shared(&root);
                if format == Int64 {
                    assert_eq!(operand.int64_constant(), expected.map(|_| -1));
                } else {
                    assert_eq!(operand.uint64_constant(), expected);
                }
            }
        }
    }

    #[test]
    fn mixed_width_shift_keeps_the_count_read_at_its_own_type_and_point() {
        use MachineIntegerType::*;
        let _session = crate::kernel::VerificationSession::enter();
        let point = ProgramPoint::at(&intern_memory(SymbolicMemory::new()));
        let address = Address::symbolic(Variable(10994032));
        for (format, kind, count_format) in [
            (Int64, LoadKind::Int32, Int32),
            (UInt64, LoadKind::UInt32, UInt32),
            (
                UInt32,
                LoadKind::of_type(ProgramType::Int64).unwrap(),
                Int64,
            ),
        ] {
            let count = OldMachineTerm::read_named(point.clone(), address.clone(), kind);
            let expression = OldMachineTerm::written_binary(
                format,
                MachineBinaryOp::ShiftRight,
                OldMachineTerm::var(Variable(10994033)),
                count.clone(),
            );
            let root = KernelTermImport::default().machine(format, &expression);
            let KernelTermNode::MachineBinary { arguments, .. } = root.node() else {
                panic!("retained shift");
            };
            assert_eq!(
                arguments[1].ty(),
                &KernelType::Program(count_format.program_type())
            );
            assert_eq!(arguments[1].machine_read_leaf(), Some(&count));
        }
    }

    #[test]
    fn operand_views_preserve_legacy_operation_readings() {
        use crate::kernel::machine_integer::{Operation, bounds, identity, representation};
        let _session = crate::kernel::VerificationSession::enter();
        for ty in [
            MachineIntegerType::Int32,
            MachineIntegerType::UInt32,
            MachineIntegerType::Int64,
            MachineIntegerType::UInt64,
        ] {
            for op in [
                MachineBinaryOp::Add,
                MachineBinaryOp::Subtract,
                MachineBinaryOp::Multiply,
                MachineBinaryOp::Divide,
                MachineBinaryOp::Remainder,
                MachineBinaryOp::ShiftRight,
            ] {
                let left = OldMachineTerm::var(Variable(956100));
                let right = ty
                    .constant_term(
                        MachineIntegerConstant::from_integer(ty.format(), &2.into()).unwrap(),
                    )
                    .unwrap();
                let boxed = OldMachineTerm::written_binary(ty, op, left.clone(), right.clone());
                let shared = KernelTermImport::default().machine(ty, &boxed);
                let observation = SharedMachineIntegerTerm::from_shared(ty, shared).unwrap();
                let source = IntegerTerm::Machine(observation.clone());
                let expected =
                    representation::word_operation(ty, &boxed).map(|(operation, a, b)| {
                        (
                            ty,
                            operation.exact(
                                IntegerTerm::from_machine(ty, a.clone()).unwrap(),
                                IntegerTerm::from_machine(ty, b.clone()).unwrap(),
                            ),
                        )
                    });
                assert_eq!(identity::mathematical(&source), expected);
                let additive = representation::word_operation(ty, &boxed)
                    .is_some_and(|(op, _, _)| matches!(op, Operation::Add | Operation::Subtract));
                assert_eq!(
                    identity::additive_mathematical(&source),
                    additive.then_some(expected).flatten()
                );
                let view = observation.operand_view();
                let (_, _, [a, b]) = view.binary().unwrap();
                assert_eq!(a.observe(ty), IntegerTerm::from_machine(ty, left));
                assert_eq!(b.observe(ty), IntegerTerm::from_machine(ty, right));
                for upper in [false, true] {
                    let result = bounds::operation_bound(&observation, upper);
                    assert_eq!(
                        result.is_some(),
                        matches!(op, MachineBinaryOp::Divide | MachineBinaryOp::ShiftRight)
                            || op == MachineBinaryOp::Remainder
                                && (upper || ty.format().is_signed())
                    );
                }
                assert!(!observation.has_boxed_operand());
            }
        }
    }

    #[test]
    fn operand_view_observation_preserves_format_admission() {
        let _session = crate::kernel::VerificationSession::enter();
        let ty = MachineIntegerType::UInt32;
        let boxed = OldMachineTerm::written_binary(
            ty,
            MachineBinaryOp::Add,
            OldMachineTerm::var(Variable(956101)),
            OldMachineTerm::uint32_constant(0),
        );
        let shared = KernelTermImport::default().machine(ty, &boxed);
        for observed_ty in [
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
            let actual = MachineOperandView::Shared(&shared).observe(observed_ty);
            if let Some(IntegerTerm::Machine(machine)) = &actual {
                assert!(!machine.has_boxed_operand());
            }
            assert_eq!(
                actual,
                IntegerTerm::from_machine(observed_ty, boxed.clone())
            );
        }
    }
}

#[cfg(test)]
mod cast_tests {
    use super::*;

    /// σ of σ is kept as written, and rule W reads every σ of the chain: a
    /// written `(a as uint32) as int32` is observed at `int32`, and that
    /// observation, through both readers, reads as `a`'s. Reading only the
    /// outer σ left the `uint32` σ(a) observed at `int32` with no reading,
    /// so the observation did not exist: its `to_integer` lowered to "no
    /// single evaluation path", and an `int32` operation over it panicked
    /// building its domain.
    #[test]
    fn a_sign_cast_of_a_sign_cast_is_observed_through_both() {
        use MachineIntegerType::{Int32, UInt32};
        let _session = crate::kernel::VerificationSession::enter();
        let a = OldMachineTerm::var(Variable(985006));
        for (outer, inner) in [(Int32, UInt32), (UInt32, Int32)] {
            let twice = OldMachineTerm::sign_cast32(
                inner,
                outer,
                OldMachineTerm::sign_cast32(outer, inner, a.clone()),
            );
            assert!(twice.sign_cast32_operand().is_some(), "kept as written");
            let observed = IntegerTerm::from_machine(outer, twice.clone())
                .expect("σ(σ(a)) is observable at its format");
            let operand = IntegerTerm::from_machine(outer, a.clone()).unwrap();
            assert_ne!(observed, operand, "the observation keeps its σ nodes");
            assert_eq!(observed.value_read(), operand.value_read());
            let root = KernelTermImport::default()
                .machine_arithmetic(outer, &twice)
                .unwrap();
            assert_eq!(
                MachineOperandView::Shared(&root).observe(outer),
                Some(observed)
            );
            if outer == Int32 {
                // Builds its operands' observations; it panicked before.
                crate::kernel::Proposition::signed_arithmetic_domain(
                    Int32,
                    MachineBinaryOp::Add,
                    &twice,
                    &OldMachineTerm::constant(0),
                );
            }
        }
    }

    #[test]
    fn shared_widening_ranges_preserve_signedness_without_exporting() {
        use crate::kernel::{KernelType, MachineCastSpelling as E};
        let _session = crate::kernel::VerificationSession::enter();
        let mut root = KernelTerm::variable(
            KernelType::Program(MachineIntegerType::Int32.program_type()),
            Variable(985004),
        );
        for _ in 0..96 {
            root = KernelTerm::machine_binary_shared(
                MachineIntegerType::Int32,
                MachineBinaryOp::Add,
                [root.clone(), root.clone()],
            );
        }
        for (encoding, source, destination, expected) in [
            (
                E::Int64From32,
                MachineIntegerType::Int32,
                MachineIntegerType::Int64,
                Some((i64::from(i32::MIN), i64::from(i32::MAX))),
            ),
            (
                E::Int64FromUInt32,
                MachineIntegerType::UInt32,
                MachineIntegerType::Int64,
                Some((0, i64::from(u32::MAX))),
            ),
            (
                E::UInt64From32,
                MachineIntegerType::UInt32,
                MachineIntegerType::UInt64,
                None,
            ),
            (
                E::UInt64FromInt32,
                MachineIntegerType::Int32,
                MachineIntegerType::UInt64,
                None,
            ),
            (
                E::UInt64FromInt64,
                MachineIntegerType::Int64,
                MachineIntegerType::UInt64,
                None,
            ),
            (
                E::UInt32From64,
                MachineIntegerType::UInt64,
                MachineIntegerType::UInt32,
                None,
            ),
            (
                E::Generic,
                MachineIntegerType::UInt32,
                MachineIntegerType::Int64,
                None,
            ),
        ] {
            let cast = KernelTerm::machine_cast_shared(
                encoding,
                source,
                destination,
                root.with_machine_observation_type(source),
            );
            let machine = SharedMachineIntegerTerm::from_shared(destination, cast).unwrap();
            assert_eq!(machine.operand_view().int64_width_interval(), expected);
            assert!(!machine.has_boxed_operand());
            let explicit = encoding
                .unary(source, destination)
                .build_raw(OldMachineTerm::var(Variable(985005)));
            assert_eq!(explicit.int64_width_interval(), expected);
        }
    }

    #[test]
    fn checking_cast_cache_survives_restore_but_not_a_new_verification() {
        use crate::kernel::{KernelType, MachineCastSpelling as E};
        let mut term = KernelTerm::variable(
            KernelType::Program(MachineIntegerType::Int32.program_type()),
            Variable(985003),
        );
        {
            let _session = crate::kernel::VerificationSession::enter();
            let retained_state = crate::kernel::VerificationSession::capture_state();
            for _ in 0..96 {
                term = KernelTerm::machine_cast_shared(
                    E::Generic,
                    MachineIntegerType::Int32,
                    MachineIntegerType::Int32,
                    term,
                );
            }
            let expected =
                term.checking_machine_cast(MachineIntegerType::Int32, MachineIntegerType::Int8);
            assert!(crate::kernel::VerificationSession::restore_state(
                &retained_state
            ));
            crate::kernel::eval::begin_load_origin_epoch();
            let (actual, work) = crate::instrumentation::measure_deterministic_work(|| {
                term.checking_machine_cast(MachineIntegerType::Int32, MachineIntegerType::Int8)
            });
            assert_eq!(actual, expected);
            assert!(
                work <= 2,
                "restoring proof state rewalked the cast chain: {work}"
            );
        }
        let _session = crate::kernel::VerificationSession::enter();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            term.checking_machine_cast(MachineIntegerType::Int32, MachineIntegerType::Int8)
        });
        assert!(
            work >= 96,
            "another verification reused the previous cast cache: {work}"
        );
    }

    #[test]
    fn shared_cast_readings_match_boxed_readings_and_refusals() {
        use crate::kernel::{MachineCastSpelling as E, machine_integer::FORMATS};
        let _session = crate::kernel::VerificationSession::enter();
        for source in FORMATS {
            for destination in FORMATS {
                let base = OldMachineTerm::var(Variable(985001));
                let inner = OldMachineTerm::Cast {
                    spelling: MachineCastSpelling::Generic,
                    from: destination,
                    to: source,
                    value: Box::new(base.clone()),
                };
                for operand in [
                    base,
                    inner,
                    source
                        .constant_term(
                            crate::kernel::MachineIntegerConstant::from_integer(
                                source.format(),
                                &1.into(),
                            )
                            .unwrap(),
                        )
                        .unwrap(),
                ] {
                    let boxed = OldMachineTerm::Cast {
                        spelling: MachineCastSpelling::Generic,
                        from: source,
                        to: destination,
                        value: Box::new(operand),
                    };
                    let root = KernelTermImport::default()
                        .machine_arithmetic(destination, &boxed)
                        .unwrap();
                    assert_eq!(
                        MachineOperandView::Shared(&root).word32_constant(),
                        boxed.as_const()
                    );
                    assert_eq!(
                        MachineOperandView::Shared(&root).int64_constant(),
                        boxed.int64_as_const()
                    );
                    for observed in FORMATS {
                        let actual = shared_value_reading(observed, &root);
                        let expected = machine_value_reading(observed, &boxed);
                        assert_eq!(
                            actual.is_some(),
                            expected.is_some(),
                            "{observed:?}: {boxed:?}"
                        );
                        if let (Some((ty, term)), Some(expected)) = (actual, expected) {
                            let word = KernelTermExport::machine(&term).unwrap();
                            match expected {
                                ValueReading::Observation(expected_ty, expected) => {
                                    assert_eq!(ty, expected_ty);
                                    assert_eq!(&word, expected);
                                }
                                ValueReading::Constant(value) => assert_eq!(
                                    ty.constant_from_term(&word).unwrap().to_integer(),
                                    value
                                ),
                            }
                        }
                        assert_eq!(
                            MachineOperandView::Shared(&root).observe(observed),
                            IntegerTerm::from_machine(observed, boxed.clone()),
                            "observation {observed:?}: {boxed:?}"
                        );
                    }
                }
            }
        }
        let base = OldMachineTerm::var(Variable(985002));
        for op in [
            BitvectorUnaryOp::legacy_cast(MachineCastSpelling::Int64From32),
            BitvectorUnaryOp::legacy_cast(MachineCastSpelling::UInt64From32),
            BitvectorUnaryOp::legacy_cast(MachineCastSpelling::UInt32From64),
            BitvectorUnaryOp::legacy_cast(MachineCastSpelling::Int64FromUInt32),
            BitvectorUnaryOp::legacy_cast(MachineCastSpelling::UInt64FromInt32),
            BitvectorUnaryOp::legacy_cast(MachineCastSpelling::UInt64FromInt64),
        ] {
            let (encoding, source, destination) = E::of_unary(op).unwrap();
            for (format, literal) in [
                (
                    MachineIntegerType::Int32,
                    OldMachineTerm::constant(u32::MAX),
                ),
                (
                    MachineIntegerType::UInt32,
                    OldMachineTerm::uint32_constant(u32::MAX),
                ),
                (
                    MachineIntegerType::Int64,
                    OldMachineTerm::int64_constant(-1),
                ),
                (
                    MachineIntegerType::UInt64,
                    OldMachineTerm::uint64_constant(u64::MAX),
                ),
            ] {
                let computed = OldMachineTerm::written_binary(
                    format,
                    MachineBinaryOp::BitwiseOr,
                    literal.clone(),
                    literal.clone(),
                );
                for operand in [literal, computed] {
                    let boxed = op.build_raw(operand);
                    let root = KernelTermImport::default().machine(destination, &boxed);
                    let cached = MachineOperandView::Shared(&root);
                    assert_eq!(cached.word32_constant(), boxed.as_const(), "{boxed:?}");
                    assert_eq!(cached.int64_constant(), boxed.int64_as_const(), "{boxed:?}");
                    assert_eq!(
                        cached.uint64_constant(),
                        boxed.uint64_as_const(),
                        "{boxed:?}"
                    );
                }
            }
            let boxed = op.build_raw(base.clone());
            let root = KernelTermImport::default()
                .machine_arithmetic(destination, &boxed)
                .unwrap();
            assert_eq!(
                MachineOperandView::Shared(&root).cast().unwrap().0,
                encoding
            );
            assert_eq!(MachineOperandView::Shared(&root).cast().unwrap().1, source);
            for observed in FORMATS {
                assert_eq!(
                    MachineOperandView::Shared(&root).observe(observed),
                    IntegerTerm::from_machine(observed, boxed.clone())
                );
            }
        }
    }
}
