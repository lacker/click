//! Native algebraic order projected onto shared children. Scalar fields and
//! opaque addresses keep selected descriptors until their storage slices.
use super::*;

#[derive(Clone, Debug)]
pub(in crate::kernel) struct AlgebraicStorageKey(Arc<Data>);
#[derive(Debug)]
struct Data {
    node: Node,
    fingerprint: u64,
    /// The interner epoch this node is canonical in, or 0. A node is
    /// canonical when it was interned in that epoch and every child is
    /// canonical in it too. Two canonical keys of one epoch are equal
    /// exactly when they are the same allocation.
    epoch: u64,
}
#[derive(Debug, Hash)]
enum Node {
    Atom(Atom),
    List(Vec<AlgebraicStorageKey>),
}
#[derive(Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
enum Atom {
    Tag(u8),
    Type(AlgebraicType),
    Name(String),
    Variable(Variable),
    Argument(super::scalar::ArgumentKey),
    Program(ProgramStorageKey),
    Condition(ConditionStorageKey),
    Memory(ProgramPoint),
    Address(AddressKey),
}
impl AlgebraicStorageKey {
    /// Hash-conses `node`. Its children were built before it, so a node
    /// whose children are all canonical in the current epoch is equal to an
    /// interned node exactly when their atoms are equal or their children are
    /// the same allocations: one shallow comparison per candidate with the
    /// same fingerprint, never a walk of the subtrees.
    fn new(node: Node) -> Self {
        crate::instrumentation::record_deterministic_work(1);
        let mut hash = std::collections::hash_map::DefaultHasher::new();
        node.hash(&mut hash);
        let fingerprint = hash.finish();
        INTERNED.with(|interned| {
            let mut interned = interned.borrow_mut();
            let epoch = interned.epoch;
            let canonical = match &node {
                Node::Atom(_) => true,
                Node::List(children) => children.iter().all(|child| child.0.epoch == epoch),
            };
            if !canonical {
                return Self(Arc::new(Data {
                    node,
                    fingerprint,
                    epoch: 0,
                }));
            }
            let bucket = interned.nodes.entry(fingerprint).or_default();
            // The probe is part of building the node, already charged above;
            // only fingerprint collisions add work.
            for (index, candidate) in bucket.iter().enumerate() {
                if index > 0 {
                    crate::instrumentation::record_deterministic_work(1);
                }
                if shallow_equal(&candidate.0.node, &node) {
                    return candidate.clone();
                }
            }
            let key = Self(Arc::new(Data {
                node,
                fingerprint,
                epoch,
            }));
            bucket.push(key.clone());
            key
        })
    }
    pub(super) fn matches_native_variable(&self, ty: &AlgebraicType, variable: Variable) -> bool {
        let Node::List(parts) = &self.0.node else {
            return false;
        };
        let [key_type, kind, key_var] = parts.as_slice() else {
            return false;
        };
        matches!(&key_type.0.node, Node::Atom(Atom::Type(found)) if found == ty)
            && matches!(&kind.0.node, Node::Atom(Atom::Tag(0)))
            && matches!(&key_var.0.node, Node::Atom(Atom::Variable(found)) if *found == variable)
    }

    pub(in crate::kernel) fn matches_native_term(&self, value: &AlgebraicTerm) -> bool {
        match &value.node {
            AlgebraicTermNode::Variable(variable) => {
                self.matches_native_variable(&value.algebraic_type, *variable)
            }
            _ => *self == Self::native(value),
        }
    }

    pub(in crate::kernel) fn matches_native_field(&self, value: &AlgebraicValue) -> bool {
        if let Some((ty, variable)) = Self::native_program_variable(value) {
            let Node::List(parts) = &self.0.node else {
                return false;
            };
            let [tag, payload] = parts.as_slice() else {
                return false;
            };
            let Node::List(payload) = &payload.0.node else {
                return false;
            };
            let [_, key] = payload.as_slice() else {
                return false;
            };
            return matches!(tag.0.node, Node::Atom(Atom::Tag(0)))
                && matches!(&key.0.node, Node::Atom(Atom::Program(ProgramStorageKey::Scalar(carrier, key)))
                    if *carrier == ty && key.atom() == Some(&ScalarAtom::Variable(variable)));
        }
        *self == Self::native_field(value)
    }

    fn native_program_variable(value: &AlgebraicValue) -> Option<(ProgramType, Variable)> {
        let AlgebraicValue::Program(program) = value else {
            return None;
        };
        let (_, word) = program.written_integer_operand()?;
        let WrittenMachineLeaf::Variable(variable) = word.written_leaf()? else {
            return None;
        };
        crate::kernel::registered_load_kind_for_variable(&variable)
            .is_none()
            .then(|| (program.program_type(), variable))
    }

    fn atom(value: Atom) -> Self {
        Self::new(Node::Atom(value))
    }
    fn list(values: Vec<Self>) -> Self {
        Self::new(Node::List(values))
    }
    fn tag(value: u8) -> Self {
        Self::atom(Atom::Tag(value))
    }
    fn variable(ty: &AlgebraicType, variable: Variable) -> Self {
        VARIABLE_KEYS.with(|keys| {
            keys.borrow_mut()
                .entry((ty.clone(), variable))
                .or_insert_with(|| {
                    Self::list(vec![
                        Self::atom(Atom::Type(ty.clone())),
                        Self::tag(0),
                        Self::atom(Atom::Variable(variable)),
                    ])
                })
                .clone()
        })
    }
    fn program_payload(value: ProgramStorageKey) -> Self {
        match value {
            ProgramStorageKey::Algebraic(key) => Self::list(vec![Self::tag(16), key]),
            value => Self::list(vec![
                Self::tag(value.rank()),
                Self::atom(Atom::Program(value)),
            ]),
        }
    }
    pub(in crate::kernel) fn stored_program_field(key: &ProgramStorageKey) -> Self {
        Self::list(vec![Self::tag(0), Self::program_payload(key.clone())])
    }
    fn argument(root: &KernelTerm, carrier: Option<&SharedMachineIntegerTerm>) -> Self {
        use super::scalar::ArgumentKey;

        if let Some(carrier) = carrier {
            return Self::list(vec![
                Self::tag(1),
                Self::atom(Atom::Argument(ArgumentKey::SharedMachine(carrier.clone()))),
            ]);
        }
        if matches!(root.ty(), KernelType::Algebraic(_)) {
            return Self::list(vec![Self::tag(3), for_root(root)]);
        }
        if let KernelTermNode::ProgramParameter { operand } = root.node() {
            return Self::list(vec![
                Self::tag(0),
                Self::list(vec![Self::tag(16), for_root(operand)]),
            ]);
        }
        let (rank, payload) = match ArgumentKey::shared(root) {
            ArgumentKey::Program(value) => (0, Self::program_payload(value)),
            value @ ArgumentKey::SharedMachine(_) => (1, Self::atom(Atom::Argument(value))),
            value @ ArgumentKey::Integer(_) => (2, Self::atom(Atom::Argument(value))),
            value @ ArgumentKey::Array(..) => (4, Self::atom(Atom::Argument(value))),
            ArgumentKey::Algebraic(_) => unreachable!("algebraic child was projected"),
        };
        Self::list(vec![Self::tag(rank), payload])
    }
    pub(in crate::kernel) fn native_field(value: &AlgebraicValue) -> Self {
        if let Some((ty, variable)) = Self::native_program_variable(value) {
            return Self::stored_program_field(&ProgramStorageKey::Scalar(
                ty,
                ScalarStorageKey::from_atom(ScalarAtom::Variable(variable)),
            ));
        }
        Self::field(&KernelTermImport::for_exact_field_inputs().match_field(value))
    }
    /// A field's key depends only on its term, so it is memoized by term id
    /// as [`for_root`] memoizes algebraic nodes: re-keying a constructor whose
    /// fields are unchanged costs one lookup per field.
    pub(in crate::kernel) fn field(root: &KernelTerm) -> Self {
        if let Some(key) = FIELD_KEYS.with(|keys| keys.borrow().get(&root.id()).cloned()) {
            crate::instrumentation::record_deterministic_work(1);
            return key;
        }
        let key = Self::field_uncached(root);
        FIELD_KEYS.with(|keys| keys.borrow_mut().insert(root.id(), key.clone()));
        key
    }
    fn field_uncached(root: &KernelTerm) -> Self {
        // AlgebraicValue has Program / Integer / Algebraic order; call arguments
        // have an extra SharedMachine arm, whose original carrier is retained.
        let argument = Self::argument(root, None);
        let Node::List(parts) = &argument.0.node else {
            unreachable!()
        };
        let Node::Atom(Atom::Tag(rank)) = &parts[0].0.node else {
            unreachable!()
        };
        Self::list(vec![
            Self::tag(match rank {
                0 => 0,
                2 => 1,
                3 => 2,
                _ => unreachable!("algebraic field"),
            }),
            parts[1].clone(),
        ])
    }
    fn shared(root: &KernelTerm) -> Self {
        let KernelType::Algebraic(ty) = root.ty() else {
            unreachable!("algebraic key")
        };
        if let KernelTermNode::Variable(variable) = root.node() {
            return Self::variable(ty, *variable);
        }
        let mut parts = vec![Self::atom(Atom::Type(ty.clone()))];
        match root.node() {
            KernelTermNode::Constructor(c) => parts.extend([
                Self::tag(1),
                Self::atom(Atom::Name(c.variant.clone())),
                Self::list(c.fields.iter().map(Self::field).collect()),
            ]),
            KernelTermNode::Match(m) => {
                let arms = m
                    .arms
                    .iter()
                    .zip(&m.arguments[1..])
                    .map(|(arm, body)| {
                        Self::list(vec![
                            Self::atom(Atom::Name(arm.variant.clone())),
                            Self::list(arm.bindings.iter().map(Self::field).collect()),
                            for_root(body),
                        ])
                    })
                    .collect();
                parts.extend([Self::tag(2), for_root(&m.arguments[0]), Self::list(arms)]);
            }
            KernelTermNode::AlgebraicCall(c) => parts.extend([
                Self::tag(3),
                Self::atom(Atom::Name(c.name.clone())),
                Self::list(
                    c.arguments
                        .iter()
                        .zip(&c.shared_machine_arguments)
                        .map(|(root, carrier)| Self::argument(root, carrier.as_ref()))
                        .collect(),
                ),
            ]),
            KernelTermNode::AlgebraicIf { arguments } => parts.extend([
                Self::tag(4),
                Self::atom(Atom::Condition(condition_for_root(&arguments[0]))),
                for_root(&arguments[1]),
                for_root(&arguments[2]),
            ]),
            KernelTermNode::AlgebraicRead(read) => {
                let (point, address) = read.parts();
                parts.extend([
                    Self::tag(5),
                    Self::atom(Atom::Memory(point.clone())),
                    Self::atom(Atom::Address(AddressKey::shared(address))),
                ]);
            }
            _ => unreachable!("algebraic key node"),
        }
        Self::list(parts)
    }
    /// The key of an algebraic call argument, built from the root the
    /// argument imported once.
    pub(in crate::kernel) fn argument_native(value: &crate::kernel::AlgebraicArgument) -> Self {
        if let AlgebraicTermNode::Variable(variable) = &value.node {
            return Self::variable(&value.algebraic_type, *variable);
        }
        for_root(value.key_root())
    }
    pub(in crate::kernel) fn native(value: &AlgebraicTerm) -> Self {
        if let AlgebraicTermNode::Variable(variable) = &value.node {
            return Self::variable(&value.algebraic_type, *variable);
        }
        for_root(&KernelTermImport::for_exact_field_inputs().algebraic(value))
    }
}
impl Hash for AlgebraicStorageKey {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.fingerprint.hash(state)
    }
}
impl PartialEq for AlgebraicStorageKey {
    fn eq(&self, other: &Self) -> bool {
        if self.0.epoch != 0 && self.0.epoch == other.0.epoch {
            return Arc::ptr_eq(&self.0, &other.0);
        }
        self.0.fingerprint == other.0.fingerprint && self.cmp(other).is_eq()
    }
}
impl Eq for AlgebraicStorageKey {}
impl PartialOrd for AlgebraicStorageKey {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for AlgebraicStorageKey {
    fn cmp(&self, other: &Self) -> Ordering {
        enum Task<'a> {
            Pair(&'a AlgebraicStorageKey, &'a AlgebraicStorageKey),
            End(Ordering),
        }
        let mut pending = vec![Task::Pair(self, other)];
        let mut seen = std::collections::HashSet::new();
        while let Some(task) = pending.pop() {
            match task {
                Task::End(order) if !order.is_eq() => return order,
                Task::End(_) => {}
                Task::Pair(a, b) => {
                    if Arc::ptr_eq(&a.0, &b.0)
                        || !seen.insert((Arc::as_ptr(&a.0), Arc::as_ptr(&b.0)))
                    {
                        continue;
                    }
                    crate::instrumentation::record_deterministic_work(1);
                    match (&a.0.node, &b.0.node) {
                        (Node::Atom(a), Node::Atom(b)) => {
                            let order = a.cmp(b);
                            if !order.is_eq() {
                                return order;
                            }
                        }
                        (Node::List(a), Node::List(b)) => {
                            pending.push(Task::End(a.len().cmp(&b.len())));
                            pending.extend(a.iter().zip(b).rev().map(|(a, b)| Task::Pair(a, b)));
                        }
                        _ => unreachable!("same native key position has the same grammar"),
                    }
                }
            }
        }
        Ordering::Equal
    }
}
impl Drop for AlgebraicStorageKey {
    fn drop(&mut self) {
        fn take(key: &mut AlgebraicStorageKey, pending: &mut Vec<AlgebraicStorageKey>) {
            if let Some(data) = Arc::get_mut(&mut key.0)
                && let Node::List(children) =
                    std::mem::replace(&mut data.node, Node::Atom(Atom::Tag(0)))
            {
                pending.extend(children);
            }
        }
        let mut pending = Vec::new();
        take(self, &mut pending);
        while let Some(mut key) = pending.pop() {
            take(&mut key, &mut pending);
        }
    }
}
/// One shallow node comparison: equal atoms, or the same child allocations.
fn shallow_equal(left: &Node, right: &Node) -> bool {
    match (left, right) {
        (Node::Atom(left), Node::Atom(right)) => left == right,
        (Node::List(left), Node::List(right)) => {
            left.len() == right.len()
                && left
                    .iter()
                    .zip(right)
                    .all(|(left, right)| Arc::ptr_eq(&left.0, &right.0))
        }
        _ => false,
    }
}

/// The canonical nodes of one epoch, by fingerprint. Epochs come from a
/// process-wide counter, so keys interned on another thread or before a
/// clear are never mistaken for canonical keys of this one.
struct Interner {
    epoch: u64,
    nodes: crate::id_hash::U64Map<Vec<AlgebraicStorageKey>>,
}

impl Default for Interner {
    fn default() -> Self {
        static NEXT_EPOCH: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);
        Self {
            epoch: NEXT_EPOCH.fetch_add(1, std::sync::atomic::Ordering::Relaxed),
            nodes: Default::default(),
        }
    }
}

thread_local! {
    static INTERNED: std::cell::RefCell<Interner> = Default::default();
    static KEYS: std::cell::RefCell<crate::id_hash::U64Map<AlgebraicStorageKey>> = Default::default();
    static FIELD_KEYS: std::cell::RefCell<crate::id_hash::U64Map<AlgebraicStorageKey>> = Default::default();
    static VARIABLE_KEYS: std::cell::RefCell<std::collections::HashMap<(AlgebraicType, Variable), AlgebraicStorageKey>> = Default::default();
}
pub(super) fn clear_session_key_memos() {
    KEYS.with(|keys| keys.borrow_mut().clear());
    FIELD_KEYS.with(|keys| keys.borrow_mut().clear());
    VARIABLE_KEYS.with(|keys| keys.borrow_mut().clear());
    let previous = INTERNED.with(|interned| std::mem::take(&mut *interned.borrow_mut()));
    drop(previous);
}
fn dependencies(root: &KernelTerm) -> Vec<&KernelTerm> {
    let children: Vec<&KernelTerm> = match root.node() {
        KernelTermNode::Constructor(c) => c.fields.iter().collect(),
        KernelTermNode::AlgebraicCall(c) => c.arguments.iter().collect(),
        KernelTermNode::AlgebraicIf { arguments } => arguments[1..].iter().collect(),
        KernelTermNode::Match(m) => m
            .arguments
            .iter()
            .chain(m.arms.iter().flat_map(|arm| &arm.bindings))
            .collect(),
        _ => Vec::new(),
    };
    children
        .into_iter()
        .filter_map(|child| match child.node() {
            KernelTermNode::ProgramParameter { operand } => Some(operand),
            _ => matches!(child.ty(), KernelType::Algebraic(_)).then_some(child),
        })
        .collect()
}
pub(in crate::kernel) fn for_root(source: &KernelTerm) -> AlgebraicStorageKey {
    KEYS.with(|keys| {
        let mut pending = vec![(source, false)];
        while let Some((root, finish)) = pending.pop() {
            if keys.borrow().contains_key(&root.id()) {
                continue;
            }
            if !finish {
                pending.push((root, true));
                pending.extend(
                    dependencies(root)
                        .into_iter()
                        .rev()
                        .map(|child| (child, false)),
                );
            } else {
                let key = AlgebraicStorageKey::shared(root);
                keys.borrow_mut().insert(root.id(), key);
            }
        }
        keys.borrow()
            .get(&source.id())
            .expect("algebraic storage key")
            .clone()
    })
}
