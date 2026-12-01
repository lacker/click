//! Borrowed root views of machine operands. Inspecting a shared root never
//! requests its boxed expansion; child observations retain child handles.
use super::*;
use crate::kernel::constant_u32;
use crate::kernel::int32_constant;
use crate::kernel::{MachineCastSpelling, ProgramPoint};
use crate::kernel::{constant_i64, int64_constant};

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
    super::observation_identity::clear();
    clear_shared_value_readings();
    KernelTerm::clear_cast_checks();
    SHARED_MACHINE_CARRIERS.with(|cache| cache.borrow_mut().clear());
    SHARED_MACHINE_CONVERSIONS.with(|cache| cache.borrow_mut().clear());
    SHARED_MACHINE_READS.with(|cache| cache.borrow_mut().clear());
    SHARED_MACHINE_READ_USES.with(|cache| cache.borrow_mut().clear());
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
                | KernelTermNode::WrittenMachine(_)
                | KernelTermNode::IntegerAddress { .. }
                | KernelTermNode::MemoryLoad { .. }
                | KernelTermNode::Call { .. }
                | KernelTermNode::Fold(_)
                | KernelTermNode::Match(_) => Default::default(),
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
            if matches!(term.node(), KernelTermNode::MemoryLoad { .. }) {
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

#[derive(Clone, Copy)]
pub(crate) enum MachineOperandView<'a> {
    Shared(&'a KernelTerm),
    Old(&'a OldMachineTerm),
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
        if let Some(root) = self.shared_operand() {
            Self::from_shared(
                destination,
                KernelTerm::machine_cast_shared(
                    extension.unwrap_or(MachineCastSpelling::Generic),
                    self.ty(),
                    destination,
                    root.clone(),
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

    pub(crate) fn operand_view(&self) -> MachineOperandView<'_> {
        match &self.0.operand {
            MachineIntegerOperand::Shared { term, .. }
                if matches!(term.node(), KernelTermNode::Call { .. }) =>
            {
                MachineOperandView::Shared(term)
            }
            MachineIntegerOperand::Shared { term, .. } => term
                .machine_conversion_leaf()
                .map(MachineOperandView::Old)
                .unwrap_or(MachineOperandView::Shared(term)),
            MachineIntegerOperand::Legacy(value)
            | MachineIntegerOperand::ExactLegacy { value, .. } => MachineOperandView::Old(value),
        }
    }
}

pub(crate) struct MachineMatchView<'a> {
    pub(crate) scrutinee: std::borrow::Cow<'a, AlgebraicTerm>,
    pub(crate) arms: Vec<MachineMatchArmView<'a>>,
}
pub(crate) struct MachineMatchArmView<'a> {
    pub(crate) variant: &'a str,
    pub(crate) bindings: std::borrow::Cow<'a, [AlgebraicValue]>,
    pub(crate) body: MachineOperandView<'a>,
}

impl<'a> MachineOperandView<'a> {
    /// The exact address supplied by a numeric pointer observation.
    pub(crate) fn integer_address(self) -> Option<&'a SharedAddress> {
        let native = match self {
            Self::Old(value) => value,
            Self::Shared(root) => match root.node() {
                KernelTermNode::IntegerAddress { address, .. } => return Some(address),
                _ => root.retained_machine_input()?,
            },
        };
        match native {
            OldMachineTerm::IntegerAddress(pointer, _) => Some(pointer.shared()),
            _ => None,
        }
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

    /// The selected scrutinee alone; equality-premise selection does not need arms.
    pub(crate) fn match_scrutinee(self) -> Option<std::borrow::Cow<'a, AlgebraicTerm>> {
        use std::borrow::Cow;
        match self {
            Self::Old(OldMachineTerm::AlgebraicMatch { scrutinee, .. }) => {
                Some(Cow::Borrowed(scrutinee))
            }
            Self::Shared(root) => {
                let KernelTermNode::Match(matched) = root.node() else {
                    return None;
                };
                let PureFunctionArgument::Algebraic(value) = KernelTermExport::default()
                    .argument(&matched.arguments[0])
                    .ok()?
                else {
                    return None;
                };
                Some(Cow::Owned(value))
            }
            _ => None,
        }
    }

    /// Borrow arm bodies; only the still-native typed descriptors are read.
    pub(crate) fn matched(self) -> Option<MachineMatchView<'a>> {
        use std::borrow::Cow;
        match self {
            Self::Old(OldMachineTerm::AlgebraicMatch { scrutinee, arms }) => {
                Some(MachineMatchView {
                    scrutinee: Cow::Borrowed(scrutinee),
                    arms: arms
                        .iter()
                        .map(|arm| MachineMatchArmView {
                            variant: &arm.variant,
                            bindings: Cow::Borrowed(&arm.bindings),
                            body: Self::Old(&arm.body),
                        })
                        .collect(),
                })
            }
            Self::Shared(root) => {
                let KernelTermNode::Match(matched) = root.node() else {
                    return None;
                };
                let mut export = KernelTermExport::default();
                let PureFunctionArgument::Algebraic(scrutinee) =
                    export.argument(&matched.arguments[0]).ok()?
                else {
                    return None;
                };
                let arms = matched
                    .arms
                    .iter()
                    .zip(&matched.arguments[1..])
                    .map(|(arm, body)| {
                        Some(MachineMatchArmView {
                            variant: &arm.variant,
                            bindings: Cow::Owned(arm.export_bindings(&mut export).ok()?),
                            body: Self::Shared(body),
                        })
                    })
                    .collect::<Option<Vec<_>>>()?;
                Some(MachineMatchView {
                    scrutinee: Cow::Owned(scrutinee),
                    arms,
                })
            }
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
                _ => self
                    .retained_native_input()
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
        root.retained_machine_input()
    }

    pub(crate) fn integer_conversion_destination(self) -> Option<MachineIntegerType> {
        if let Self::Shared(root) = self
            && let KernelTermNode::IntegerToMachine { destination, .. } = root.node()
        {
            return Some(*destination);
        }
        let value = match self {
            Self::Old(value) => value,
            Self::Shared(_) => self.retained_native_input()?,
        };
        match value {
            OldMachineTerm::IntegerToMachine { destination, .. } => Some(*destination),
            _ => None,
        }
    }

    /// Read an in-range literal conversion for checking, without exporting
    /// a shared operand or evaluating a compound Integer expression.
    pub(crate) fn checked_literal_integer_conversion(
        self,
    ) -> Option<(MachineIntegerType, MachineIntegerConstant)> {
        let (destination, literal) = match self {
            Self::Shared(root) => match root.node() {
                KernelTermNode::IntegerToMachine {
                    destination,
                    operand,
                } => {
                    let literal = match operand.node() {
                        KernelTermNode::IntegerLiteral(literal) => literal,
                        _ => match operand.written_argument()? {
                            PureFunctionArgument::Integer(value) => value.as_const()?,
                            _ => return None,
                        },
                    };
                    (*destination, literal)
                }
                _ => {
                    return Self::Old(self.retained_native_input()?)
                        .checked_literal_integer_conversion();
                }
            },
            Self::Old(OldMachineTerm::IntegerToMachine { value, destination }) => {
                (*destination, value.as_const()?)
            }
            Self::Old(_) => return None,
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
    pub(crate) fn read(self) -> Option<(&'a SharedMemory, &'a Address, LoadKind)> {
        let (point, address, kind) = self.read_point()?;
        Some((point.shared_memory(), address, kind))
    }

    /// Inspect a written load, including a scalar supplied by a call argument.
    pub(crate) fn written_read_point(self) -> Option<(&'a ProgramPoint, &'a Address, LoadKind)> {
        if let Self::Shared(root) = self
            && let Some(value) = root.written_machine_input()
        {
            return Self::Old(value).read_point();
        }
        self.read_point()
    }

    pub(in crate::kernel) fn read_point(self) -> Option<(&'a ProgramPoint, &'a Address, LoadKind)> {
        if let Some(value) = self.retained_native_input() {
            return Self::Old(value).read_point();
        }
        match self {
            Self::Shared(term) => Self::Old(term.machine_read_leaf()?).read_point(),
            Self::Old(OldMachineTerm::MemoryLoad(point, address, kind)) => {
                Some((point, address, *kind))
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
            Self::Shared(term) => {
                SharedMachineIntegerTerm::from_shared(ty, term.with_machine_observation_type(ty))
            }
        }
    }

    pub(crate) fn accepts_cast_operand(mut self, mut ty: MachineIntegerType) -> bool {
        loop {
            if let Some(value) = self.literal() {
                return ty.constant_from_term(&value).is_some();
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
            Self::Old(term) => {
                let (op, operand) = term.as_unary()?;
                let (encoding, source, destination) = MachineCastSpelling::of_unary(op)?;
                Some((encoding, source, destination, Self::Old(operand)))
            }
        }
    }

    pub(crate) fn variable(self) -> Option<&'a Variable> {
        if let Some(value) = self.retained_native_input() {
            return Self::Old(value).variable();
        }

        match self {
            Self::Shared(term) => match term.node() {
                KernelTermNode::Variable(variable) => Some(variable),
                _ => None,
            },
            Self::Old(OldMachineTerm::Variable(variable)) => Some(variable),
            Self::Old(_) => None,
        }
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
            Self::Old(OldMachineTerm::Binary {
                format,
                op,
                left,
                right,
            }) => Some((*format, *op, [Self::Old(left), Self::Old(right)])),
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
            Self::Old(OldMachineTerm::Unary {
                format,
                op,
                operand,
            }) => Some((*format, *op, Self::Old(operand))),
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
        if right.literal() == Some(OldMachineTerm::constant(value)) {
            Some(left)
        } else if left.literal() == Some(OldMachineTerm::constant(value)) {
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
        if let Some(int32_constant!(value)) = right.literal() {
            Some((left, constant_u32(value)))
        } else if let Some(int32_constant!(value)) = left.literal() {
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
        let Some(int32_constant!(value)) = right.literal() else {
            return None;
        };
        Some((left, constant_u32(value)))
    }

    /// Literal payload only, without descending through an operation.
    pub(crate) fn literal(self) -> Option<OldMachineTerm> {
        if let Some(value) = self.retained_native_input() {
            return Self::Old(value).literal();
        }

        match self {
            Self::Shared(term) => match term.node() {
                KernelTermNode::MachineLiteral(value) => {
                    crate::instrumentation::record_deterministic_work(1);
                    Some(value.old_term())
                }
                _ => None,
            },
            Self::Old(value) if is_machine_constant(value) => Some(value.clone()),
            _ => None,
        }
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
        if let Some(value) = self.literal().and_then(|value| value.constant32()) {
            return value;
        }
        if let Some((format, MachineBinaryOp::BitwiseAnd, [a, b])) = self.binary()
            && format.format().bits() == 32
        {
            return [a, b]
                .into_iter()
                .find_map(|operand| operand.literal().and_then(|v| v.constant32()))
                .unwrap_or(u32::MAX);
        }
        if let Some((MachineCastSpelling::UInt32From64, _, _, operand)) = self.cast()
            && let Some((MachineIntegerType::UInt64, MachineBinaryOp::ShiftRight, [_, count])) =
                operand.binary()
            && let Some(OldMachineTerm::Constant { bits, .. }) = count.literal()
            && bits < 64
        {
            return (u64::MAX >> bits as u32).min(u32::MAX as u64) as u32;
        }
        u32::MAX
    }

    pub(crate) fn int64_width_interval(self) -> Option<(i64, i64)> {
        use crate::kernel::MachineCastSpelling as E;
        if let Some(int64_constant!(value)) = self.literal() {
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
        if let Self::Shared(root) = self
            && let Some(value) = root.machine_conversion_leaf()
        {
            return Self::Old(value).root_width();
        }

        match self {
            Self::Old(value) => crate::kernel::root_width(value),
            Self::Shared(term) => match term.node() {
                KernelTermNode::MachineBinary { format, .. }
                | KernelTermNode::MachineUnary { format, .. } => {
                    Some(CarrierWidth::of_machine_type(*format))
                }
                KernelTermNode::MachineCast { destination, .. } => {
                    Some(CarrierWidth::of_machine_type(*destination))
                }
                KernelTermNode::MachineLiteral(_) => crate::kernel::root_width(&self.literal()?),
                KernelTermNode::Variable(_)
                | KernelTermNode::FloatConvert { .. }
                | KernelTermNode::MachineIf { .. }
                | KernelTermNode::Fold(_)
                | KernelTermNode::Match(_) => None,
                KernelTermNode::MemoryLoad { kind, .. } => Some(CarrierWidth::of_load(*kind)),
                KernelTermNode::IntegerToMachine { destination, .. } => {
                    Some(CarrierWidth::of_machine_type(*destination))
                }
                _ => unreachable!("shared machine operand fragment"),
            },
        }
    }

    pub(crate) fn observe(self, ty: MachineIntegerType) -> Option<IntegerTerm> {
        if let Self::Shared(term) = self
            && matches!(term.node(), KernelTermNode::Call { .. })
        {
            // The bounded native 128-bit profile does not admit call roots.
            if ty.format().bits() == 128 {
                return None;
            }
            return Some(IntegerTerm::Machine(SharedMachineIntegerTerm::from_shared(
                ty,
                term.with_machine_observation_type(ty),
            )?));
        }
        if let Self::Shared(term) = self
            && let Some(value) = term.machine_conversion_leaf()
        {
            return Self::Old(value).observe(ty);
        }
        if let Some(literal) = self.literal() {
            return IntegerTerm::from_machine(ty, literal);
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
                KernelTermNode::Variable(variable) => {
                    Some(std::borrow::Cow::Owned(OldMachineTerm::Variable(*variable)))
                }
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
    fn checking_casts_preserve_native_composition_without_exporting() {
        use crate::kernel::{KernelTermExport, KernelTermImport, MachineBinaryOp};
        let _session = crate::kernel::VerificationSession::enter();
        let value = OldMachineTerm::Binary {
            format: MachineIntegerType::Int32,
            op: MachineBinaryOp::Add,
            left: Box::new(OldMachineTerm::Variable(Variable(990301))),
            right: Box::new(OldMachineTerm::Variable(Variable(990302))),
        };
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
                        OldMachineTerm::Variable(Variable(990303))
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
                check(OldMachineTerm::Unary {
                    format: ty,
                    op: MachineUnaryOp::BitwiseNot,
                    operand: Box::new(operand),
                });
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
                check(OldMachineTerm::Unary {
                    format: ty,
                    op: MachineUnaryOp::BitwiseNot,
                    operand: Box::new(literal(a)),
                });
                for b in [0, 1, -1, 31, 32, 63, 64] {
                    for op in [
                        Add, Subtract, Multiply, Divide, Remainder, ShiftLeft, ShiftRight,
                        BitwiseAnd, BitwiseOr, BitwiseXor,
                    ] {
                        let inner = OldMachineTerm::Binary {
                            format: ty,
                            op,
                            left: Box::new(literal(a)),
                            right: Box::new(literal(b)),
                        };
                        check(inner.clone());
                        check(OldMachineTerm::Binary {
                            format: ty,
                            op: ShiftRight,
                            left: Box::new(literal(a)),
                            right: Box::new(inner.clone()),
                        });
                        check(OldMachineTerm::Binary {
                            format: ty,
                            op: Add,
                            left: Box::new(inner),
                            right: Box::new(literal(1)),
                        });
                    }
                }
            }
        }
    }

    #[test]
    fn wide_shifts_require_a_literal_count_that_fits_the_width() {
        use MachineIntegerType::{Int64, UInt64};
        let _session = crate::kernel::VerificationSession::enter();
        for format in [Int64, UInt64] {
            for (count, expected) in [
                (OldMachineTerm::constant(63), Some(1)),
                (OldMachineTerm::uint64_constant(64), None),
                (OldMachineTerm::int64_constant(-1), None),
                (OldMachineTerm::uint64_constant(1 << 32), None),
                (
                    OldMachineTerm::Binary {
                        format: UInt64,
                        op: MachineBinaryOp::Add,
                        left: Box::new(OldMachineTerm::uint64_constant(1)),
                        right: Box::new(OldMachineTerm::uint64_constant(0)),
                    },
                    None,
                ),
            ] {
                let term = OldMachineTerm::Binary {
                    format,
                    op: MachineBinaryOp::ShiftRight,
                    left: Box::new(OldMachineTerm::uint64_constant(u64::MAX)),
                    right: Box::new(count),
                };
                let root = KernelTermImport::default().machine(format, &term);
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
                let left = OldMachineTerm::Variable(Variable(956100));
                let right = ty
                    .constant_term(
                        MachineIntegerConstant::from_integer(ty.format(), &2.into()).unwrap(),
                    )
                    .unwrap();
                let boxed = OldMachineTerm::Binary {
                    format: ty,
                    op,
                    left: Box::new(left.clone()),
                    right: Box::new(right.clone()),
                };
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
        let boxed = OldMachineTerm::Binary {
            format: ty,
            op: MachineBinaryOp::Add,
            left: Box::new(OldMachineTerm::Variable(Variable(956101))),
            right: Box::new(OldMachineTerm::uint32_constant(0)),
        };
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
        let a = OldMachineTerm::Variable(Variable(985006));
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
                .build_raw(OldMachineTerm::Variable(Variable(985005)));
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
                let base = OldMachineTerm::Variable(Variable(985001));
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
        let base = OldMachineTerm::Variable(Variable(985002));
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
                let computed = OldMachineTerm::Binary {
                    format,
                    op: MachineBinaryOp::BitwiseOr,
                    left: Box::new(literal.clone()),
                    right: Box::new(literal.clone()),
                };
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
