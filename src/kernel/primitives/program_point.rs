//! The program point: a node a proof path reached.
//!
//! A [`ProgramPoint`] carries the memory state there and its place on the
//! path: an identity minted at each memory transition, linked to the point or
//! points it was reached from. SymbolicMemory states are interned by content, so two
//! paths that reach equal memory share one state; their points are still two.
//!
//! Surface records the name of each point it records a state at
//! (`RecordedStates::point_name`).

use std::sync::{Arc, Weak};

use crate::kernel::MachineIntegerType;
use crate::persistent::{PersistentMap, PersistentSet};

mod touches;

use super::cell_version_intervals::CellVersionIntervals;
#[cfg(test)]
use super::intern_memory;
use super::{
    Address, AddressBase, AddressOffset, LoadKind, MemoryDerivation, MemoryRange, ProgramType,
    ProgramValue, SharedMemory, StoredMemoryValue, SymbolicMemory, intern_memory_ref,
};
use crate::kernel::{OffsetTree, OffsetView};

/// The identity of one point an execution path reached.
///
/// The high word is the token of the point's numbering and the low word its
/// sequence in that numbering, counting from one. A fresh arena and each
/// verified function start a numbering under a new token, and a restored
/// capture continues the count it shares, so an id is unique within the
/// process and never zero (an optional id is one word).
///
/// The token is an allocation counter that depends on how many sessions and
/// functions ran before; the sequence depends only on the current
/// function's own work, not on the functions verified before it.
/// Hashing writes the sequence alone and ordering compares it first, so
/// every hash and order over points (a load's content key among them) is
/// the same in every run that reaches the point. Equality compares the
/// whole id. No decision may depend on comparing two ids other than for
/// equality; ordering is provided solely for exact fact keys.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ProgramPointId(std::num::NonZeroU64);

impl ProgramPointId {
    fn fresh() -> Self {
        let (token, sequence) = super::next_program_point_sequence();
        Self(
            std::num::NonZeroU64::new(u64::from(token) << 32 | u64::from(sequence))
                .expect("a point sequence counts from one"),
        )
    }

    /// The point's sequence within its arena.
    fn sequence(self) -> u32 {
        self.0.get() as u32
    }

    /// The arena token the point was made under.
    fn token(self) -> u32 {
        (self.0.get() >> 32) as u32
    }

    /// The whole id, hashed whole, for a table that outlives one function
    /// and only looks points up. The id's own hash writes the sequence
    /// alone, which each function restarts, so such a table would hold one
    /// colliding id per function verified before.
    pub(in crate::kernel) fn exact_key(self) -> ExactPointKey {
        ExactPointKey(self.0.get())
    }
}

/// A [`ProgramPointId`] keyed by its whole value ([`ProgramPointId::exact_key`]).
/// Its hash depends on the token, so no order or content key may use it.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub(in crate::kernel) struct ExactPointKey(u64);

impl std::hash::Hash for ProgramPointId {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        state.write_u32(self.sequence());
    }
}

impl PartialOrd for ProgramPointId {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for ProgramPointId {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.sequence()
            .cmp(&other.sequence())
            .then_with(|| self.token().cmp(&other.token()))
    }
}

/// The steps a path took between two points, newest first: each recorded
/// memory step and the memory it produced.
///
/// A step is added where it is recorded ([`super::record_memory_derivation`])
/// to the log of the memory value the path is executing, so the log follows
/// the path that ran even when the arena shares the resulting content with
/// another path. The point a state reaches next takes the log.
pub(crate) struct StepLog {
    step: Arc<MemoryDerivation>,
    produced: SharedMemory,
    previous: Option<Arc<StepLog>>,
    named_cells_origin: Option<NamedCellsOrigin>,
    first_base: SharedMemory,
    contiguous: bool,
    preserves_external_storage: bool,
    preserves_external_arrays: bool,
}

/// The exact source of a suffix that only names existing cells. The log
/// retains the earlier steps, so their identity is available without walking.
#[derive(Clone)]
struct NamedCellsOrigin {
    memory: (u32, u32),
    previous: Option<Weak<StepLog>>,
}

impl NamedCellsOrigin {
    fn of(memory: &SharedMemory, steps: Option<&Arc<StepLog>>) -> Self {
        if let Some(steps) = steps
            && steps.produced.arena_id() == memory.arena_id()
            && let Some(origin) = &steps.named_cells_origin
        {
            return origin.clone();
        }
        Self {
            memory: memory.arena_id(),
            previous: steps.map(Arc::downgrade),
        }
    }
}

impl StepLog {
    /// `previous` with `step`, which produced `produced`, added as newest.
    pub(crate) fn push(
        previous: Option<Arc<Self>>,
        step: Arc<MemoryDerivation>,
        produced: SharedMemory,
        names_existing_cells: bool,
    ) -> Arc<Self> {
        let named_cells_origin =
            names_existing_cells.then(|| NamedCellsOrigin::of(step.base(), previous.as_ref()));
        let (first_base, contiguous) = previous.as_ref().map_or_else(
            || (step.base().clone(), true),
            |prefix| {
                (
                    prefix.first_base.clone(),
                    prefix.contiguous && prefix.produced.arena_id() == step.base().arena_id(),
                )
            },
        );
        let step_preserves_external_storage =
            step_preserves_external_storage(&step, names_existing_cells);
        let preserves_external_storage = step_preserves_external_storage
            && previous
                .as_ref()
                .is_none_or(|old| old.preserves_external_storage);
        let preserves_external_arrays = previous
            .as_ref()
            .is_none_or(|old| old.preserves_external_arrays)
            && (step_preserves_external_storage
                || matches!(step.as_ref(), MemoryDerivation::CallHavoc { mutable_ranges, .. }
                if mutable_ranges.iter().all(|range| {
                    crate::instrumentation::record_deterministic_work(1);
                    indexed_local(&range.base().base)
                })));
        Arc::new(Self {
            step,
            produced,
            previous,
            named_cells_origin,
            first_base,
            contiguous,
            preserves_external_storage,
            preserves_external_arrays,
        })
    }

    /// Whether the replacement extends this view with naming alone. Even a
    /// real store that restores the same contents has a different log prefix.
    pub(super) fn materializes_from(
        source: &SharedMemory,
        source_steps: Option<&Arc<Self>>,
        replacement: &SharedMemory,
        replacement_steps: Option<&Arc<Self>>,
    ) -> bool {
        if source.arena_id() == replacement.arena_id()
            && source_steps.map(Arc::as_ptr) == replacement_steps.map(Arc::as_ptr)
        {
            return true;
        }
        let Some(steps) = replacement_steps else {
            return false;
        };
        let Some(origin) = &steps.named_cells_origin else {
            return false;
        };
        let before = NamedCellsOrigin::of(source, source_steps);
        steps.produced.arena_id() == replacement.arena_id()
            && origin.memory == before.memory
            && origin.previous.as_ref().map(Weak::as_ptr)
                == before.previous.as_ref().map(Weak::as_ptr)
    }

    /// The steps, newest first, each with the memory it produced.
    #[cfg_attr(not(test), allow(dead_code))]
    pub(crate) fn newest_first(&self) -> impl Iterator<Item = (&MemoryDerivation, &SharedMemory)> {
        std::iter::successors(Some(self), |log| log.previous.as_deref())
            .map(|log| (log.step.as_ref(), &log.produced))
    }
}

/// Whether one recorded step leaves all caller-supplied storage unchanged.
/// `names_existing_cells` says the step only named cells the view already
/// held.
fn step_preserves_external_storage(step: &MemoryDerivation, names_existing_cells: bool) -> bool {
    match step {
        MemoryDerivation::Store { pointer, .. }
        | MemoryDerivation::RepresentationWrite { pointer, .. } => indexed_local(&pointer.base),
        // A declaration makes fresh storage: a local, or the
        // temporary a call result is built in.
        MemoryDerivation::BlockDeclared { block, .. } => {
            indexed_local(block) || matches!(block, AddressBase::Temporary(_))
        }
        MemoryDerivation::LocalLifetimeEnded { block, .. } => indexed_local(block),
        // Pending and resolved fresh allocations leave existing objects alone.
        MemoryDerivation::HeapAllocationPending { .. }
        | MemoryDerivation::HeapAllocationFailed { .. }
        | MemoryDerivation::HeapAllocated { .. } => true,
        // The call's write effect is recorded separately. The return
        // clause supplies initialization evidence for the typed cell.
        MemoryDerivation::ObjectInitializationRecorded { .. } => true,
        MemoryDerivation::LoopHavoc {
            mutable_ranges: Some(ranges),
            ..
        } => ranges.iter().all(|range| {
            crate::instrumentation::record_deterministic_work(1);
            indexed_local(&range.base().base)
        }),
        _ => names_existing_cells,
    }
}

impl std::fmt::Debug for PointNode {
    /// The point's identity and its neighbours' ids, never their contents.
    /// Each predecessor holds its own predecessors and memory, and a join's
    /// two arms share their ancestors, so printing them in full repeats every
    /// ancestor once per path to it: one memory fact's rendering in
    /// `examples/string-get-size` reached 9 GB.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let ids = |links: &[PathLink]| links.iter().map(PathLink::id).collect::<Vec<_>>();
        f.debug_struct("PointNode")
            .field("id", &self.id)
            .field("depth", &self.depth)
            .field("predecessors", &ids(&self.predecessors))
            .field(
                "split",
                &self
                    .split
                    .as_ref()
                    .map(|link| ids(std::slice::from_ref(link))),
            )
            .finish_non_exhaustive()
    }
}

impl std::fmt::Debug for StepLog {
    /// A count, not the steps: a log can be long and its memories large.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let count = std::iter::successors(Some(self), |log| log.previous.as_deref()).count();
        write!(f, "StepLog({count} steps)")
    }
}

impl Drop for StepLog {
    /// Drop a long log one step at a time.
    fn drop(&mut self) {
        let mut previous = self.previous.take();
        while let Some(log) = previous {
            previous = match Arc::try_unwrap(log) {
                Ok(mut log) => log.previous.take(),
                Err(_) => None,
            };
        }
    }
}

type PointReadObjects = PersistentMap<AddressBase, PointReadObject>;
type PointReadCells = PersistentMap<i64, PointReadWrite>;

#[derive(Clone, Debug)]
struct PointReadIndex {
    /// A wholesale barrier ends the shared index lineage.
    generation: ProgramPointId,
    blocks: PointReadObjects,
}

impl PointReadIndex {
    fn empty(generation: ProgramPointId) -> Self {
        Self {
            generation,
            blocks: PointReadObjects::default(),
        }
    }
}

#[derive(Clone, Debug)]
struct PointReadObject {
    /// A whole-object removal can discard an arbitrarily large map. A later
    /// write creates a new lineage so the join need not diff those maps.
    generation: ProgramPointId,
    origin: Option<(AddressBase, AddressOffset)>,
    cells: PointReadCells,
}

impl PartialEq for PointReadObject {
    fn eq(&self, other: &Self) -> bool {
        self.generation == other.generation
            && self.origin == other.origin
            && self.cells.shares_root_with(&other.cells)
    }
}

#[derive(Clone, Debug)]
struct PointReadWrite {
    end: i64,
    version: ProgramPointId,
    source: Arc<MemoryDerivation>,
    /// Where `source` stands in the version point's own step log, counted
    /// from its newest step.
    step: u32,
}

impl PartialEq for PointReadWrite {
    fn eq(&self, other: &Self) -> bool {
        self.end == other.end
            && self.version == other.version
            && Arc::ptr_eq(&self.source, &other.source)
    }
}

pub(super) struct PointNode {
    id: ProgramPointId,
    /// The number of points before this one on its longest path from the
    /// path's start: one more than its deepest predecessor. A walk back
    /// toward an ancestor stops once it reaches the ancestor's depth.
    depth: u32,
    function_entry: bool,
    /// Whether this is a contract call's effect point
    /// ([`PointTransition::CallEffect`]).
    call_effect: bool,
    /// The memory state the path had here.
    memory: SharedMemory,
    /// The steps the path took from its predecessor to here, newest first;
    /// none when it reached here without a recorded step.
    steps: Option<Arc<StepLog>>,
    /// The points this one was reached from on its path: one after an
    /// ordinary transition, two after a branch join, none at the start.
    predecessors: Box<[PathLink]>,
    /// For a branch join, the point where its arms split.
    split: Option<PathLink>,
    /// Disjoint typed cells, keyed by storage and byte start. The
    /// predecessor chain owns the version points.
    point_read_index: PointReadIndex,
    /// When each cell was last possibly changed on the path here.
    touch_index: touches::TouchIndex,
    /// Earliest recorded view in a suffix of effects disjoint from parameter
    /// storage. Read selection can start here.
    external_read_start: Option<ReadVersionPoint>,
    /// Array version carried across this point's checked call. The ordinary
    /// local suffix can reach this point without crossing the call for scalars.
    array_version_after_call: Option<ReadVersionPoint>,
    array_block_versions: Option<ArrayBlockVersions>,
    external_entry_writes: Option<ExternalEntryWrites>,
    /// Writes recorded at this point whose steps lie on no path to it: at a
    /// loop's exit, what its iterations wrote; after a thread create, what
    /// the worker wrote of the creator's memory.
    point_writes: Option<PointWrites>,
}

/// Writes made by steps on no path to the point holding them.
pub(crate) struct PointWrites {
    /// For a loop's iterations, the head point whose step stands for them;
    /// `None` for writes that hold for every region through the point.
    pub(crate) loop_head: Option<ProgramPointId>,
    /// `None` when some path back to the head does not record its writes.
    ///
    /// Held behind a trait object: a point that holds writes that hold
    /// memories that hold points is a type whose thread-safety the compiler
    /// would otherwise prove by unbounded recursion.
    writes: Option<Arc<dyn std::any::Any + Send + Sync>>,
}

impl std::fmt::Debug for PointWrites {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("PointWrites")
            .field("loop_head", &self.loop_head)
            .field("writes", &self.writes())
            .finish()
    }
}

impl PointWrites {
    /// What a loop's iterations wrote, for the loop whose head is `head`.
    pub(crate) fn loop_iterations(
        head: ProgramPointId,
        writes: Option<Arc<crate::kernel::RecordedWrites>>,
    ) -> Self {
        Self {
            loop_head: Some(head),
            writes: writes.map(|writes| writes as Arc<dyn std::any::Any + Send + Sync>),
        }
    }

    /// Writes every region through the point made.
    pub(crate) fn unconditional(writes: Arc<crate::kernel::RecordedWrites>) -> Self {
        Self {
            loop_head: None,
            writes: Some(writes),
        }
    }

    /// The writes, when every path they stand for recorded them.
    pub(crate) fn writes(&self) -> Option<&crate::kernel::RecordedWrites> {
        self.writes.as_deref().map(|writes| {
            writes
                .downcast_ref()
                .expect("loop iterations hold recorded writes")
        })
    }
}

#[derive(Clone, Debug)]
struct ReadVersionPoint {
    point: ProgramPointId,
    view: IndexedView,
    memory: SharedMemory,
}

impl ReadVersionPoint {
    /// The anchor's node as a read point. The anchor's view is a verified
    /// view of that node's state, so the point reads the node's recorded
    /// state; the view stays in the anchor for the checks that need it.
    fn read(&self, read: ReadSelection) -> Option<ProgramPoint> {
        let node = session_nodes::node(self.point)?;
        Some(ProgramPoint::of_node(&node, read))
    }
}

/// The bytes of caller-supplied storage written since function entry, when
/// every effect since entry either left that storage alone or wrote a
/// fixed-width cell at a fixed displacement from one parameter origin. A
/// read from that origin of bytes none of those writes reached still holds
/// its entry value, so it keeps the entry version whatever else was written.
#[derive(Clone, Debug)]
struct ExternalEntryWrites {
    entry: ProgramPointId,
    /// The view the first step after entry started from.
    entry_view: SharedMemory,
    /// The one origin all writes since entry used; none before the first.
    origin: Option<(AddressBase, AddressOffset)>,
    written: PersistentSet<i64>,
    /// The point whose effect last changed `written` or `origin`, or the
    /// entry. Two arms with one generation hold one record.
    generation: ProgramPointId,
}

impl ExternalEntryWrites {
    /// The record at `from`: its own, or a fresh one when `from` is the
    /// function entry. `source` is the view the next step starts from.
    fn at(from: &PathLink, source: &SharedMemory) -> Option<Self> {
        if !from.matches_indexed_view(source) {
            return None;
        }
        let node = from.node()?;
        if node.function_entry {
            return Some(Self {
                entry: node.id,
                entry_view: source.clone(),
                origin: None,
                written: PersistentSet::default(),
                generation: node.id,
            });
        }
        node.external_entry_writes.clone()
    }

    fn after(
        predecessors: &[PathLink],
        steps: Option<&StepLog>,
        memory: &SharedMemory,
        id: ProgramPointId,
        transition: PointTransition,
    ) -> Option<Self> {
        let [from] = predecessors else {
            return None;
        };
        let source = match steps {
            Some(log)
                if log.contiguous
                    && log.produced.arena_id() == memory.arena_id()
                    && (transition != PointTransition::Provisional || log.previous.is_none()) =>
            {
                &log.first_base
            }
            Some(_) => return None,
            None => memory,
        };
        let mut record = Self::at(from, source)?;
        if let Some(log) = steps {
            if log.previous.is_none() {
                record.record(log, id)?;
            } else {
                let effects = std::iter::successors(Some(log), |log| log.previous.as_deref())
                    .collect::<Vec<_>>();
                for effect in effects.into_iter().rev() {
                    record.record(effect, id)?;
                }
            }
        }
        Some(record)
    }

    fn record(&mut self, effect: &StepLog, id: ProgramPointId) -> Option<()> {
        crate::instrumentation::record_deterministic_work(1);
        let step = effect.step.as_ref();
        if step_preserves_external_storage(step, effect.named_cells_origin.is_some()) {
            return Some(());
        }
        let (MemoryDerivation::Store { pointer, .. }
        | MemoryDerivation::RepresentationWrite { pointer, .. }) = step
        else {
            return None;
        };
        if !external_storage(&pointer.base) {
            return None;
        }
        let width = i64::from(step.single_write_extent()?.1.bytes()?);
        if !(1..=super::MAX_SCALAR_ACCESS_BYTES).contains(&width) {
            return None;
        }
        let (anchor, start) = read_displacement(&pointer.offset)?;
        let origin = read_origin(pointer, anchor)?;
        match &self.origin {
            Some(known) if *known != origin => return None,
            Some(_) => {}
            None => self.origin = Some(origin),
        }
        for byte in start..start.checked_add(width)? {
            crate::instrumentation::record_deterministic_work(1);
            self.written = self.written.with_value(byte);
        }
        self.generation = id;
        Some(())
    }

    /// Keep the record only when every arm holds the same one.
    fn joining(points: &[ProgramPoint]) -> Option<Self> {
        let at = |point: &ProgramPoint| Self::at(&point.path, &point.seen_memory());
        let (first, rest) = points.split_first()?;
        let record = at(first)?;
        for point in rest {
            crate::instrumentation::record_deterministic_work(1);
            let other = at(point)?;
            if record.entry != other.entry || record.generation != other.generation {
                return None;
            }
        }
        Some(record)
    }

    /// The entry read of `bytes` at `pointer`, when no recorded write since
    /// entry reached them.
    fn unwritten_entry_read(
        &self,
        pointer: &Address,
        bytes: u32,
        allow_materialized_entry: bool,
    ) -> Option<ProgramPoint> {
        if !external_storage(&pointer.base) {
            return None;
        }
        let (anchor, start) = read_displacement(&pointer.offset)?;
        if self
            .origin
            .as_ref()
            .is_some_and(|origin| Some(origin) != read_origin(pointer, anchor).as_ref())
        {
            return None;
        }
        for byte in start..start.checked_add(i64::from(bytes))? {
            crate::instrumentation::record_deterministic_work(1);
            if self.written.contains(&byte) {
                return None;
            }
        }
        let entry = session_nodes::node(self.entry)?;
        if entry.memory.memory() != &SymbolicMemory::default()
            || (!allow_materialized_entry && self.entry_view.memory() != &SymbolicMemory::default())
        {
            return None;
        }
        Some(ProgramPoint::of_node(&entry, ReadSelection::Entry))
    }
}

#[derive(Clone, Debug)]
struct ArrayBlockVersions {
    /// A fresh lineage after an unclassified effect prevents a join from
    /// diffing maps with no shared base.
    generation: ProgramPointId,
    static_entry: Option<ReadVersionPoint>,
    writes: PersistentMap<AddressBase, ArrayBlockWrite>,
}

#[derive(Clone, Debug)]
struct ArrayBlockWrite {
    point: ProgramPointId,
    /// Bytes written since the entry anchor. None means this block had an
    /// effect without a known footprint, or diverging branch versions.
    static_writes: Option<StaticPointWrites>,
}

#[derive(Clone, Debug, Default)]
struct StaticPointWrites {
    stores: PersistentSet<i64>,
    calls: CellVersionIntervals<()>,
}

impl PartialEq for ArrayBlockWrite {
    fn eq(&self, other: &Self) -> bool {
        self.point == other.point
    }
}

impl ArrayBlockVersions {
    fn at_verified_view(path: &PathLink, memory: &SharedMemory) -> Option<Self> {
        let node = path.node()?;
        if !node.function_entry {
            return node.array_block_versions.clone();
        }
        Some(Self {
            generation: node.id,
            static_entry: Some(ReadVersionPoint {
                point: node.id,
                view: path.1.clone(),
                memory: memory.clone(),
            }),
            writes: PersistentMap::default(),
        })
    }

    /// Walk only changed keys between maps with the same lineage. An array
    /// with different versions on different arms receives the join's version.
    fn joining(points: &[ProgramPoint], joined: ProgramPointId) -> Option<Self> {
        let versions_at = |point: &ProgramPoint| {
            if !point.path.matches_indexed_view(&point.seen_memory()) {
                return None;
            }
            Self::at_verified_view(&point.path, &point.seen_memory())
        };
        let (first, rest) = points.split_first()?;
        let base = versions_at(first)?;
        let mut result = base.clone();
        for point in rest {
            crate::instrumentation::record_deterministic_work(1);
            let other = versions_at(point)?;
            if other.generation != base.generation {
                return None;
            }
            for (block, left, right) in base.writes.diff(&other.writes) {
                if block.is_static_storage_block()
                    || (left.is_some() && right.is_some() && result.writes.get(block).is_some())
                {
                    result.writes.insert(
                        block.clone(),
                        ArrayBlockWrite {
                            point: joined,
                            static_writes: None,
                        },
                    );
                } else {
                    // An automatic or heap object must exist on every
                    // arm. Its entry cannot stand for another lifetime.
                    result.writes.remove(block);
                }
            }
        }
        Some(result)
    }

    fn after(
        predecessors: &[PathLink],
        steps: Option<&StepLog>,
        memory: &SharedMemory,
        id: ProgramPointId,
        transition: PointTransition,
    ) -> Option<Self> {
        let [from] = predecessors else {
            return None;
        };
        let source = match steps {
            Some(log)
                if log.contiguous
                    && log.produced.arena_id() == memory.arena_id()
                    && (transition != PointTransition::Provisional || log.previous.is_none()) =>
            {
                &log.first_base
            }
            Some(_) => return None,
            None => memory,
        };
        if !from.matches_indexed_view(source) {
            return None;
        }
        let mut versions = Self::at_verified_view(from, source).unwrap_or_else(|| Self {
            generation: id,
            static_entry: None,
            writes: PersistentMap::default(),
        });
        if let Some(log) = steps {
            if log.previous.is_none() {
                versions.record(&log.step, id)?;
            } else {
                let effects =
                    std::iter::successors(steps, |log| log.previous.as_deref()).collect::<Vec<_>>();
                for effect in effects.into_iter().rev() {
                    versions.record(&effect.step, id)?;
                }
            }
        }
        (versions.static_entry.is_some() || !versions.writes.is_empty()).then_some(versions)
    }

    fn record(&mut self, step: &MemoryDerivation, point: ProgramPointId) -> Option<()> {
        use crate::kernel::resource_tracker::step_effect::{
            BlockSeparation, BlockVersionEffect, block_version_effect,
        };

        crate::instrumentation::record_deterministic_work(1);
        let effect = block_version_effect(step);
        if let BlockVersionEffect::Object(block, BlockSeparation::ReleaseOfDistinctBlock) = effect
            && (indexed_local(block) || matches!(block, AddressBase::Heap(_)))
        {
            self.writes.remove(block);
            return Some(());
        }
        let mut record_object = |block: &AddressBase, range: Option<&MemoryRange>| {
            if indexed_array_object(block) {
                let static_writes = self.static_entry.as_ref().and_then(|_| {
                    let mut written = match self.writes.get(block) {
                        Some(prior) => prior.static_writes.clone()?,
                        None => StaticPointWrites::default(),
                    };
                    if let Some(range) = range {
                        if !matches!(step, MemoryDerivation::CallHavoc { .. }) {
                            return None;
                        }
                        let (span, _) = super::static_call_range(range)?;
                        written.calls.write(span, ());
                    } else {
                        let (pointer, extent) = step.single_write_extent()?;
                        let span = super::static_cell_byte_span(pointer, extent.bytes()?)?;
                        for byte in span {
                            crate::instrumentation::record_deterministic_work(1);
                            written.stores = written.stores.with_value(byte);
                        }
                    }
                    Some(written)
                });
                self.writes.insert(
                    block.clone(),
                    ArrayBlockWrite {
                        point,
                        static_writes,
                    },
                );
                true
            } else {
                matches!(block, AddressBase::Temporary(_))
            }
        };
        match effect {
            BlockVersionEffect::Object(block, _) if record_object(block, None) => Some(()),
            BlockVersionEffect::WriteSet(ranges)
                if ranges.iter().all(|range| {
                    crate::instrumentation::record_deterministic_work(1);
                    record_object(&range.base().base, Some(range))
                }) =>
            {
                Some(())
            }
            BlockVersionEffect::Unchanged => Some(()),
            _ => None,
        }
    }
}

/// The session's path graph: every node a path reached in the current
/// verification session, owned here until the session ends or a reusable
/// session restores an earlier capture (`design/point-named-reads.md`,
/// "Step 4: the path-graph context"). Nodes are registered when built, and
/// the table is their only owner: a link, and a node's predecessors and
/// split, name a node by id and reach it through the table.
pub(in crate::kernel) mod session_nodes {
    use super::{ExactPointKey, PointNode, ProgramPointId};
    use std::cell::RefCell;
    use std::sync::Arc;

    /// The nodes in the order they were built, and each one's position by
    /// its id.
    #[derive(Clone, Default)]
    pub(in crate::kernel) struct PointNodes(
        Vec<Arc<PointNode>>,
        std::collections::HashMap<ExactPointKey, usize, crate::id_hash::U64BuildHasher>,
    );

    thread_local! {
        static NODES: RefCell<PointNodes> = RefCell::new(PointNodes::default());
    }

    pub(super) fn register(node: Arc<PointNode>) {
        NODES.with(|nodes| {
            let mut nodes = nodes.borrow_mut();
            let position = nodes.0.len();
            nodes.1.insert(node.id.exact_key(), position);
            nodes.0.push(node);
        });
    }

    /// The node `id` names in this session: one indexed lookup. `None` for an
    /// id this session did not build, or built after a restored capture.
    pub(in crate::kernel::primitives) fn node(id: ProgramPointId) -> Option<Arc<PointNode>> {
        #[cfg(test)]
        LOOKUPS.with(|lookups| lookups.set(lookups.get() + 1));
        NODES.with(|nodes| {
            let nodes = nodes.borrow();
            nodes
                .1
                .get(&id.exact_key())
                .map(|&position| nodes.0[position].clone())
        })
    }

    /// Empties the table for a fresh session.
    pub(in crate::kernel) fn clear() {
        let released = NODES.with(|nodes| std::mem::take(&mut *nodes.borrow_mut()));
        drop(released);
    }

    /// The table as it stands, for a session capture: one handle per node.
    pub(in crate::kernel) fn capture() -> PointNodes {
        NODES.with(|nodes| nodes.borrow().clone())
    }

    /// Reinstalls a capture; nodes built since are released.
    pub(in crate::kernel) fn restore(captured: &PointNodes) {
        let released =
            NODES.with(|nodes| std::mem::replace(&mut *nodes.borrow_mut(), captured.clone()));
        drop(released);
    }

    #[cfg(test)]
    pub(in crate::kernel) fn len() -> usize {
        NODES.with(|nodes| nodes.borrow().0.len())
    }

    #[cfg(test)]
    thread_local! {
        static LOOKUPS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    }

    /// How many lookups `operation` made on this thread: a test's count of
    /// table reads, which deterministic work does not charge.
    #[cfg(test)]
    pub(in crate::kernel) fn lookups_in<R>(operation: impl FnOnce() -> R) -> (R, usize) {
        let before = LOOKUPS.with(std::cell::Cell::get);
        let result = operation();
        (result, LOOKUPS.with(std::cell::Cell::get) - before)
    }
}

/// Where on its path a point is: its identity and the points it was reached
/// from, or none for a point built from a bare memory or a state before its
/// first memory transition. An [`super::ExecutionState`] carries the one for
/// the point it stands at. The point is named by id and looked up in the
/// session's node table ([`session_nodes`]), so a link holds no node and a
/// state holding reads named at its own point makes no cycle.
///
/// It is not part of a state's equality, hashing or order: two states are
/// equal when they hold the same things, wherever each was reached.
#[derive(Clone, Default)]
pub struct PathLink(Option<ProgramPointId>, IndexedView, EntrySetup);

/// Whether a link stands at a function entry whose setup is still being
/// built: the by-value input objects, the loadable cells and the entry
/// binder's locals. Setup names the entry's contents; it takes no step of
/// the function, so a transition from such a link stays at the entry point
/// and views the memory it produced (`design/point-named-reads.md`, F2).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
enum EntrySetup {
    #[default]
    Closed,
    Open,
}

impl std::fmt::Debug for PathLink {
    /// The linked point's id and the link's view: bounded, unlike the node
    /// it links to ([`PointNode`]'s `Debug`).
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match &self.0 {
            Some(id) => write!(f, "PathLink({id:?}, {:?}, {:?})", self.1, self.2),
            None => write!(f, "PathLink(None, {:?}, {:?})", self.1, self.2),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum PointTransition {
    FunctionEntry,
    Execution,
    /// The state of a contract call after its value effects, before the
    /// effects on initialization, liveness and allocation that reach its
    /// exit: `call(f, j).effect`, a migration measure until reads are named
    /// by the write that made their value.
    CallEffect,
    Provisional,
    LoopHead,
}

/// Which view may use the execution point's versions. Proof-local views may
/// differ between copies of a path, so this is held on the link, not the node.
#[derive(Clone, Debug, Default, Eq, Hash, PartialEq)]
enum IndexedView {
    #[default]
    Recorded,
    Materialized((u32, u32)),
    Unverified,
}

/// One more than the deepest of `predecessors`, or zero at a path's start.
fn path_depth(predecessors: &[PathLink]) -> u32 {
    predecessors
        .iter()
        .filter_map(|link| link.node())
        .map(|node| node.depth + 1)
        .max()
        .unwrap_or(0)
}

impl PathLink {
    /// Visits every recorded step on the path from `from` to this point,
    /// newest first, until `visit` returns false: the memory history between
    /// two points. `Some(true)` when every step was visited, `Some(false)`
    /// when `visit` stopped, and `None` when this point is not reached from
    /// `from` through single predecessors (another path, or a branch join).
    pub(crate) fn visit_steps_since(
        &self,
        from: &PathLink,
        mut visit: impl FnMut(&MemoryDerivation) -> bool,
    ) -> Option<bool> {
        let target = from.id()?;
        let target_depth = from.node()?.depth;
        let mut link = self.clone();
        loop {
            crate::instrumentation::record_deterministic_work(1);
            if link.id() == Some(target) {
                return Some(true);
            }
            let node = link.node()?;
            // An ancestor is never as deep as its descendant: past its depth
            // the walk cannot meet it.
            if node.depth <= target_depth {
                return None;
            }
            let [predecessor] = &*node.predecessors else {
                return None;
            };
            // The steps from the predecessor to this point: a log can carry
            // older steps before them, which end where the predecessor's
            // memory begins.
            let start = predecessor.node().map(|node| node.memory.arena_id());
            let mut steps = node.steps.as_deref();
            while let Some(log) = steps {
                crate::instrumentation::record_deterministic_work(1);
                if !visit(&log.step) {
                    return Some(false);
                }
                if Some(log.step.base().arena_id()) == start {
                    break;
                }
                steps = log.previous.as_deref();
            }
            link = predecessor.clone();
        }
    }

    /// The points before this one on its path, newest first, back to the
    /// first for which `named` holds, which is left out; a branch join ends
    /// the walk after it, as does the path's start. Costs the points walked.
    pub(crate) fn points_back_to_named(
        &self,
        named: impl Fn(ProgramPointId) -> bool,
    ) -> Vec<ProgramPointId> {
        let mut points = Vec::new();
        let mut link = self.clone();
        loop {
            crate::instrumentation::record_deterministic_work(1);
            let Some(node) = link.node() else {
                return points;
            };
            let [predecessor] = &*node.predecessors else {
                return points;
            };
            let Some(id) = predecessor.id() else {
                return points;
            };
            if named(id) {
                return points;
            }
            points.push(id);
            link = predecessor.clone();
        }
    }

    /// Visits every recorded step on every path from `from` to this point,
    /// each point once: the memory history of a region whose paths may
    /// branch and join. Each step is visited with the point it reached, and
    /// a loop exit's record of its iterations with `iterations`. `None` when
    /// some path into this point does not start at `from`.
    pub(crate) fn visit_region_steps_since(
        &self,
        from: &PathLink,
        mut visit: impl FnMut(ProgramPointId, &MemoryDerivation),
        mut point_writes: impl FnMut(&PointWrites),
    ) -> Option<()> {
        let target = from.id()?;
        let target_depth = from.node()?.depth;
        let mut seen = std::collections::HashSet::new();
        let mut pending = vec![self.clone()];
        while let Some(link) = pending.pop() {
            crate::instrumentation::record_deterministic_work(1);
            if link.id() == Some(target) {
                continue;
            }
            let node = link.node()?;
            if node.depth <= target_depth || node.predecessors.is_empty() {
                return None;
            }
            if !seen.insert(node.id) {
                continue;
            }
            if let Some(record) = &node.point_writes {
                point_writes(record);
            }
            let starts: Vec<_> = node
                .predecessors
                .iter()
                .filter_map(|predecessor| predecessor.node())
                .map(|node| node.memory.arena_id())
                .collect();
            let mut steps = node.steps.as_deref();
            while let Some(log) = steps {
                crate::instrumentation::record_deterministic_work(1);
                visit(node.id, &log.step);
                if starts.contains(&log.step.base().arena_id()) {
                    break;
                }
                steps = log.previous.as_deref();
            }
            pending.extend(node.predecessors.iter().cloned());
        }
        Some(())
    }

    pub(in crate::kernel) fn matches_indexed_view(&self, memory: &SharedMemory) -> bool {
        match self.1 {
            IndexedView::Recorded => self
                .node()
                .is_some_and(|node| node.memory.arena_id() == memory.arena_id()),
            IndexedView::Materialized(view) => view == memory.arena_id(),
            IndexedView::Unverified => false,
        }
    }

    /// Bind the memory view being constructed for an entry root. There are
    /// no preceding execution versions to carry into this view.
    pub(super) fn with_entry_view(mut self, view: &SharedMemory) -> Self {
        assert!(
            self.node()
                .is_some_and(|point| { point.predecessors.is_empty() && point.steps.is_none() })
        );
        self.1 = IndexedView::Materialized(view.arena_id());
        self
    }

    pub(super) fn with_materialized_view(
        mut self,
        source: &SharedMemory,
        view: &SharedMemory,
        verified: bool,
    ) -> Self {
        if !verified || !self.matches_indexed_view(source) {
            self.1 = IndexedView::Unverified;
        } else if source.arena_id() != view.arena_id() {
            self.1 = IndexedView::Materialized(view.arena_id());
            // A verified materialization names more cells of the same
            // state: it is that point's state too.
            if let Some(id) = self.0 {
                super::record_memory_occurrence(view, id);
            }
        }
        self
    }

    /// The point of a proposition built only to look a fact up by its
    /// memory: lookups compare no point, so it needs none. It goes when
    /// fact indexes are keyed by point.
    pub(crate) fn lookup_key() -> Self {
        Self::default()
    }

    /// A function entry whose setup is still being built: until
    /// [`Self::closing_entry_setup`], every transition from it is a view of
    /// the entry point ([`EntrySetup`]).
    pub(super) fn function_entry_setup(memory: SharedMemory) -> Self {
        let mut link = Self::function_entry(memory);
        link.2 = EntrySetup::Open;
        link
    }

    /// This link with its function entry's setup finished: the next
    /// transition is the function's first step.
    /// This link with its function entry's setup finished: the next
    /// transition is the function's first step.
    pub(super) fn closing_entry_setup(mut self) -> Self {
        assert!(self.is_entry_setup(), "only an open entry setup closes");
        self.2 = EntrySetup::Closed;
        self
    }

    /// The entry point recording `memory` as its state: the globals' and
    /// string literals' contents, so a read named at the entry point reads
    /// what setup stored there. The node keeps its identity, which reads
    /// setup already named carry, and setup stays open. Input objects and
    /// symbolic loadable cells come after: each holds its own read at the
    /// entry point, which this memory must not hold.
    pub(super) fn recording_entry_memory(self, memory: SharedMemory) -> Self {
        assert!(
            self.is_entry_setup(),
            "only an open entry setup records its memory"
        );
        let id = self.0.expect("an entry setup stands at its entry point");
        let mut link = Self::reached_from_as(
            id,
            memory,
            None,
            Box::new([]),
            None,
            PointTransition::FunctionEntry,
            None,
        );
        link.2 = EntrySetup::Open;
        link
    }

    pub(crate) fn is_entry_setup(&self) -> bool {
        self.2 == EntrySetup::Open
    }

    /// The entry point viewing `memory`, when this link is at an entry whose
    /// setup is open: setup names the entry's contents and reaches no point.
    fn entry_setup_view(&self, memory: &SharedMemory) -> Option<Self> {
        (self.2 == EntrySetup::Open).then(|| self.clone().with_entry_view(memory))
    }

    pub(super) fn function_entry(memory: SharedMemory) -> Self {
        Self::reached_from(
            memory,
            None,
            Box::new([]),
            None,
            PointTransition::FunctionEntry,
            None,
        )
    }

    /// A new point reached from this one by `steps`, where the path has
    /// `memory`.
    ///
    /// A path that has no point yet begins where its first step began: a
    /// state set up by steps before it first stands at a point (an entry
    /// state whose precondition observed cells) gets a point at the memory
    /// before them, so a walk back can cross them as it crosses any step.
    ///
    /// Steps that only name cells of the state this link views reach no new
    /// point ([`Self::observed_view`]).
    pub(crate) fn after(&self, memory: SharedMemory, steps: Option<Arc<StepLog>>) -> Self {
        if let Some(view) = self.entry_setup_view(&memory) {
            return view;
        }
        if let Some(view) = self.observed_view(&memory, steps.as_deref()) {
            return view;
        }
        self.at_new_point(memory, steps)
    }

    /// Where a state stands after a transition to `memory` that staged
    /// `steps`: here, when it staged none and `memory` is this point's own
    /// memory or its verified view; otherwise the point the steps reach
    /// ([`Self::after`]). A transition that writes nothing reaches no new
    /// point, so reads after it keep this point's names. Memories are
    /// compared by interned identity, never by content.
    pub(crate) fn continued(&self, memory: SharedMemory, steps: Option<Arc<StepLog>>) -> Self {
        if steps.is_none() && self.stands_at(&memory) {
            return self.clone();
        }
        self.after(memory, steps)
    }

    /// Whether `memory` is, by interned identity, the memory this link's
    /// point recorded or the view it carries.
    fn stands_at(&self, memory: &SharedMemory) -> bool {
        self.node()
            .is_some_and(|node| node.memory.arena_id() == memory.arena_id())
            || self.matches_indexed_view(memory)
    }

    /// [`Self::after`], at a new point even when the steps only observe: a
    /// contract call's exit, which follows its effect point.
    pub(crate) fn at_new_point(&self, memory: SharedMemory, steps: Option<Arc<StepLog>>) -> Self {
        self.after_with_index(memory, steps, PointTransition::Execution)
    }

    /// [`Self::after`], as a contract call's effect point.
    pub(crate) fn after_call_effect(
        &self,
        memory: SharedMemory,
        steps: Option<Arc<StepLog>>,
    ) -> Self {
        self.after_with_index(memory, steps, PointTransition::CallEffect)
    }

    /// Whether this is a contract call's effect point.
    pub(crate) fn is_call_effect(&self) -> bool {
        self.node().is_some_and(|node| node.call_effect)
    }

    pub(super) fn after_loop_head(
        &self,
        memory: SharedMemory,
        steps: Option<Arc<StepLog>>,
    ) -> Self {
        self.after_with_index(memory, steps, PointTransition::LoopHead)
    }

    fn after_with_index(
        &self,
        memory: SharedMemory,
        steps: Option<Arc<StepLog>>,
        transition: PointTransition,
    ) -> Self {
        if let Some(view) = self.entry_setup_view(&memory) {
            return view;
        }
        let from = match (&self.0, &steps) {
            (None, Some(log)) => Self::reached_from(
                log.first_base.clone(),
                None,
                Box::new([]),
                None,
                PointTransition::Provisional,
                None,
            ),
            _ => self.clone(),
        };
        Self::reached_from(memory, steps, Box::new([from]), None, transition, None)
    }

    /// This point, viewed at `memory`, when `steps` only name cells of the
    /// state this link already views, each read where that state holds it:
    /// an observation changes no byte, so it is no new point. A run seeded
    /// from another state is a write, and reaches a point. The state stands at this point's node, holding more
    /// of its cells, as a proof-only materialization does. One look at the
    /// log's origin; nothing is walked.
    ///
    /// Only [`Self::after`] folds: a call's effect point and exit, and a
    /// loop head, are points of their own, whatever they write.
    fn observed_view(&self, memory: &SharedMemory, steps: Option<&StepLog>) -> Option<Self> {
        self.node()?;
        let log = steps?;
        let origin = log.named_cells_origin.as_ref()?;
        let folds = origin.previous.is_none()
            && origin.memory == log.first_base.arena_id()
            && log.produced.arena_id() == memory.arena_id()
            && self.matches_indexed_view(&log.first_base);
        folds.then(|| {
            self.clone()
                .with_materialized_view(&log.first_base, memory, true)
        })
    }

    /// The point after writes whose steps lie elsewhere: the same memory,
    /// reached from this point.
    pub(super) fn after_point_writes(&self, writes: PointWrites) -> Self {
        let Some(node) = self.node() else {
            return self.clone();
        };
        Self::reached_from(
            node.memory.clone(),
            None,
            Box::new([self.clone()]),
            None,
            PointTransition::Execution,
            Some(writes),
        )
    }

    /// The head point of the loop whose head step this point's log holds
    /// last, when it holds one: the point a loop's iterations return to.
    pub(crate) fn loop_head(&self) -> Option<ProgramPointId> {
        let node = self.node()?;
        let log = node.steps.as_deref()?;
        matches!(*log.step, MemoryDerivation::LoopHavoc { .. }).then_some(node.id)
    }

    /// A new point where two arms that split at `split` rejoin with
    /// `memory`.
    pub(crate) fn joining(
        left: ProgramPoint,
        right: ProgramPoint,
        split: &Self,
        memory: SharedMemory,
    ) -> Self {
        Self::joining_points(&[left, right], Some(split), memory)
    }

    pub(super) fn joining_points(
        points: &[ProgramPoint],
        split: Option<&Self>,
        memory: SharedMemory,
    ) -> Self {
        let predecessors = points
            .iter()
            .map(|point| point.path.clone())
            .collect::<Box<[_]>>();
        let id = ProgramPointId::fresh();
        let point_read_index =
            join_point_read_indexes(points).unwrap_or_else(|| PointReadIndex::empty(id));
        let external_read_start = joined_external_entry(points).or_else(|| {
            // A single exit still has a successor point of its own. When it
            // carries the predecessor's certified view, the join adds no
            // effect that could change the version of caller storage.
            let [predecessor] = points else { return None };
            if predecessor.seen_memory_arena_id() != memory.arena_id()
                || !predecessor.has_certified_read_view()
            {
                return None;
            }
            predecessor
                .parameter_read_anchor(&AddressBase::ExternalArgument)
                .or_else(|| predecessor.as_read_anchor())
        });
        let node = Arc::new(PointNode {
            id,
            touch_index: {
                let touch = touches::Touch::at(id, path_depth(&predecessors));
                // An arm without a recorded view restarts history.
                match points
                    .iter()
                    .map(ProgramPoint::recorded_touch_index)
                    .collect::<Option<Vec<_>>>()
                {
                    Some(arms) => {
                        touches::TouchIndex::joining(&arms.iter().collect::<Vec<_>>(), &touch)
                    }
                    None => touches::TouchIndex::starting(&touch),
                }
            },
            depth: path_depth(&predecessors),
            function_entry: false,
            call_effect: false,
            memory,
            steps: None,
            predecessors,
            split: split.filter(|point| point.0.is_some()).cloned(),
            point_read_index,
            external_read_start,
            array_version_after_call: None,
            array_block_versions: ArrayBlockVersions::joining(points, id),
            external_entry_writes: ExternalEntryWrites::joining(points),
            point_writes: None,
        });
        session_nodes::register(node);
        Self(Some(id), IndexedView::Recorded, EntrySetup::Closed)
    }

    fn reached_from(
        memory: SharedMemory,
        steps: Option<Arc<StepLog>>,
        predecessors: Box<[PathLink]>,
        split: Option<PathLink>,
        transition: PointTransition,
        point_writes: Option<PointWrites>,
    ) -> Self {
        Self::reached_from_as(
            ProgramPointId::fresh(),
            memory,
            steps,
            predecessors,
            split,
            transition,
            point_writes,
        )
    }

    /// [`Self::reached_from`] building the node `id` names. Only a closing
    /// entry setup passes an id it already holds: its node is built once,
    /// from the finished setup state, and replaces the provisional one.
    fn reached_from_as(
        id: ProgramPointId,
        memory: SharedMemory,
        steps: Option<Arc<StepLog>>,
        predecessors: Box<[PathLink]>,
        split: Option<PathLink>,
        transition: PointTransition,
        point_writes: Option<PointWrites>,
    ) -> Self {
        let predecessors = predecessors
            .into_vec()
            .into_iter()
            .filter(|point| point.0.is_some())
            .collect::<Box<[_]>>();
        let external_read_start = external_read_start(&predecessors, steps.as_deref(), &memory);
        let array_version_after_call =
            array_version_across_call(&predecessors, steps.as_deref(), &memory);
        let node = Arc::new({
            let point_read_index =
                point_read_index(&predecessors, steps.as_deref(), &memory, id, transition);
            let depth = path_depth(&predecessors);
            // A loop's iteration writes come before its head point, whose
            // step already stands for them, so recording them at an exit
            // changes nothing a later read is named at.
            let replayable =
                touch_history_replayable(&predecessors, steps.as_deref(), &memory, transition);
            let touch_index = touches::after_steps(
                &predecessors,
                steps.as_deref(),
                &touches::Touch::at(id, depth),
                replayable,
            );
            let array_block_versions =
                ArrayBlockVersions::after(&predecessors, steps.as_deref(), &memory, id, transition);
            let external_entry_writes = ExternalEntryWrites::after(
                &predecessors,
                steps.as_deref(),
                &memory,
                id,
                transition,
            );
            PointNode {
                id,
                touch_index,
                depth,
                function_entry: transition == PointTransition::FunctionEntry,
                call_effect: transition == PointTransition::CallEffect,
                memory,
                steps,
                predecessors,
                split: split.filter(|point| point.0.is_some()),
                point_read_index,
                external_read_start,
                array_version_after_call,
                array_block_versions,
                external_entry_writes,
                point_writes,
            }
        });
        let id = node.id;
        super::record_memory_occurrence(&node.memory, id);
        session_nodes::register(node);
        Self(Some(id), IndexedView::Recorded, EntrySetup::Closed)
    }

    /// The steps the path took from its predecessor to this point.
    pub(crate) fn steps(&self) -> Option<Arc<StepLog>> {
        self.node()?.steps.clone()
    }

    /// For a branch join, the point where its arms split.
    #[cfg_attr(not(test), allow(dead_code))]
    pub(crate) fn split(&self) -> Option<Self> {
        self.node()?.split.clone()
    }

    /// The memory state the path had at this point.
    #[cfg_attr(not(test), allow(dead_code))]
    pub(crate) fn memory(&self) -> Option<SharedMemory> {
        self.node().map(|node| node.memory.clone())
    }

    /// The memory a fact at this point quotes for `memory`: the state this
    /// point recorded when `memory` is that state or a verified view of it,
    /// which names more cells of the same state (`docs/internals/memory-dag.md`);
    /// `memory` itself otherwise. One node lookup and one occurrence lookup.
    pub(crate) fn state_memory(&self, memory: &SymbolicMemory) -> SymbolicMemory {
        crate::instrumentation::record_deterministic_work(1);
        let Some(node) = self.node() else {
            return memory.clone();
        };
        let shared = intern_memory_ref(memory);
        if shared == node.memory {
            return memory.clone();
        }
        match shared.occurrence() {
            Some(occurrence) if occurrence.id == node.id => node.memory.memory().clone(),
            _ => memory.clone(),
        }
    }

    /// The points this one was reached from.
    #[cfg_attr(not(test), allow(dead_code))]
    pub(crate) fn predecessors(&self) -> Box<[Self]> {
        self.node()
            .map(|node| node.predecessors.clone())
            .unwrap_or_default()
    }

    pub(crate) fn id(&self) -> Option<ProgramPointId> {
        self.0
    }

    /// The node this link names, looked up in the session's table
    /// ([`session_nodes`]): one indexed lookup and a refcount, no borrow
    /// held, since a walk can call back into code that builds points.
    fn node(&self) -> Option<Arc<PointNode>> {
        session_nodes::node(self.0?)
    }

    /// The identities of the points this one was reached from.
    #[cfg_attr(not(test), allow(dead_code))]
    pub(crate) fn predecessor_ids(&self) -> Vec<ProgramPointId> {
        self.node()
            .map(|node| node.predecessors.iter().filter_map(Self::id).collect())
            .unwrap_or_default()
    }
}

// Two automatic blocks with different identities are structurally disjoint.
fn indexed_local(block: &AddressBase) -> bool {
    matches!(block, AddressBase::AutomaticLocal { .. })
        || matches!(block, AddressBase::Concrete(_) if block.is_local_block())
}

fn indexed_array_object(block: &AddressBase) -> bool {
    block.is_static_storage_block() || indexed_local(block) || matches!(block, AddressBase::Heap(_))
}

/// Parameter addresses can alias across differently written bases. Keep one
/// parameter base and one symbolic offset origin in the shared parameter bucket.
fn external_storage(block: &AddressBase) -> bool {
    matches!(
        block,
        AddressBase::ExternalArgument | AddressBase::ExternalObject(_)
    )
}

fn read_bucket(block: &AddressBase) -> Option<&AddressBase> {
    if external_storage(block) {
        Some(&AddressBase::ExternalArgument)
    } else if indexed_local(block) || matches!(block, AddressBase::Heap(_)) {
        Some(block)
    } else {
        None
    }
}

/// The bounded address shape only. No arithmetic or alias fact is consulted.
/// Symbolic offsets share a bucket only while they use the same origin.
fn read_displacement(offset: &AddressOffset) -> Option<(Option<&AddressOffset>, i64)> {
    match offset.view() {
        OffsetView::Constant(start) => Some((None, start)),
        OffsetView::Add(origin, delta)
            if origin.is_shallow()
                && let OffsetView::Constant(delta) = delta.view() =>
        {
            Some((Some(origin), delta))
        }
        OffsetView::Add(delta, origin)
            if origin.is_shallow()
                && let OffsetView::Constant(delta) = delta.view() =>
        {
            Some((Some(origin), delta))
        }
        _ if offset.is_shallow() => Some((Some(offset), 0)),
        _ => None,
    }
}

fn read_origin(
    pointer: &Address,
    anchor: Option<&AddressOffset>,
) -> Option<(AddressBase, AddressOffset)> {
    if anchor.is_some() || external_storage(&pointer.base) {
        Some((
            pointer.base.clone(),
            anchor.cloned().unwrap_or(AddressOffset::constant(0)),
        ))
    } else {
        None
    }
}

/// Intersect the versions carried by each checked incoming point. Diff each
/// arm against the first arm, so an earlier removal is not revisited for
/// every later arm.
fn join_point_read_indexes(points: &[ProgramPoint]) -> Option<PointReadIndex> {
    fn index(point: &ProgramPoint) -> Option<PointReadIndex> {
        let node = point.path.node()?;
        point
            .path
            .matches_indexed_view(&point.seen_memory())
            .then(|| node.point_read_index.clone())
    }

    let (first, rest) = points.split_first()?;
    let base = index(first)?;
    let mut result = base.clone();
    for point in rest {
        let other = index(point)?;
        if other.generation != base.generation {
            return None;
        }
        for (key, left, right) in base.blocks.diff(&other.blocks) {
            let (Some(left), Some(right), Some(mut kept)) =
                (left, right, result.blocks.get(key).cloned())
            else {
                result.blocks.remove(key);
                continue;
            };
            if left.generation != right.generation || left.origin != right.origin {
                result.blocks.remove(key);
                continue;
            }
            for (start, _, _) in left.cells.diff(&right.cells) {
                kept.cells.remove(start);
            }
            if kept.cells.is_empty() {
                result.blocks.remove(key);
            } else {
                result.blocks.insert(key.clone(), kept);
            }
        }
    }
    Some(result)
}

fn external_read_start(
    predecessors: &[PathLink],
    steps: Option<&StepLog>,
    memory: &SharedMemory,
) -> Option<ReadVersionPoint> {
    let [from @ PathLink(Some(_), view, _)] = predecessors else {
        return None;
    };
    let point = from.node()?;
    let source = match steps {
        Some(log)
            if log.contiguous
                && log.preserves_external_storage
                && log.produced.arena_id() == memory.arena_id() =>
        {
            &log.first_base
        }
        Some(_) => return None,
        None => memory,
    };
    if !from.matches_indexed_view(source) {
        return None;
    }
    point.external_read_start.clone().or_else(|| {
        Some(ReadVersionPoint {
            point: point.id,
            view: view.clone(),
            memory: source.clone(),
        })
    })
}

/// Every write in a checked call confined to automatic objects is disjoint
/// from arrays supplied by parameters. The log summarizes those calls and
/// local effects when it records them, including within a transition batch.
fn array_version_across_call(
    predecessors: &[PathLink],
    steps: Option<&StepLog>,
    memory: &SharedMemory,
) -> Option<ReadVersionPoint> {
    let [from] = predecessors else { return None };
    let log = steps?;
    if !log.contiguous
        || !log.preserves_external_arrays
        || log.preserves_external_storage
        || log.produced.arena_id() != memory.arena_id()
    {
        return None;
    }
    external_array_anchor(from, &log.first_base)
}

/// An external array can start at function entry or at a write into the
/// shared caller storage. A named external object can only use entry here.
fn is_external_array_origin(node: &PointNode) -> bool {
    node.function_entry
        || node.steps.as_ref().is_some_and(|log| {
            log.contiguous
                && log.produced.arena_id() == node.memory.arena_id()
                && matches!(
                    log.step.as_ref(),
                    MemoryDerivation::Store { pointer, .. }
                        if pointer.base == AddressBase::ExternalArgument
                )
        })
}

/// The local suffix can end at an origin or at a call that carries one.
fn external_array_anchor(path: &PathLink, memory: &SharedMemory) -> Option<ReadVersionPoint> {
    if !path.matches_indexed_view(memory) {
        return None;
    }
    let node = path.node()?;
    if is_external_array_origin(&node) {
        return Some(ReadVersionPoint {
            point: node.id,
            view: path.1.clone(),
            memory: memory.clone(),
        });
    }
    if let Some(anchor) = &node.external_read_start {
        let origin = session_nodes::node(anchor.point)?;
        return if is_external_array_origin(&origin) {
            Some(anchor.clone())
        } else {
            origin.array_version_after_call.clone()
        };
    }
    node.array_version_after_call.clone()
}

/// Retain the common entry only when every incoming path proves that it
/// preserved external storage. The incoming points already own the anchors.
fn joined_external_entry(points: &[ProgramPoint]) -> Option<ReadVersionPoint> {
    let (first, rest) = points.split_first()?;
    let entry = external_array_anchor(&first.path, &first.seen_memory())?;
    if !session_nodes::node(entry.point)?.function_entry {
        return None;
    }
    for point in rest {
        crate::instrumentation::record_deterministic_work(1);
        let other = external_array_anchor(&point.path, &point.seen_memory())?;
        if entry.point != other.point || entry.memory.arena_id() != other.memory.arena_id() {
            return None;
        }
    }
    Some(entry)
}

/// Whether a point's steps lead from its one predecessor's memory to its own,
/// so the predecessor's history of changes continues through them.
fn touch_history_replayable(
    predecessors: &[PathLink],
    steps: Option<&StepLog>,
    memory: &SharedMemory,
    transition: PointTransition,
) -> bool {
    let [from @ PathLink(Some(_), _, _)] = predecessors else {
        return false;
    };
    let Some(step) = steps else {
        return from.matches_indexed_view(memory);
    };
    !(transition == PointTransition::Provisional && step.previous.is_some())
        && step.contiguous
        && from.matches_indexed_view(&step.first_base)
        && step.produced.arena_id() == memory.arena_id()
}

/// Apply the explicit effects once, when execution seals the point. A read
/// of a provisional point may index a single effect but never replays a batch.
fn point_read_index(
    predecessors: &[PathLink],
    steps: Option<&StepLog>,
    memory: &SharedMemory,
    id: ProgramPointId,
    transition: PointTransition,
) -> PointReadIndex {
    let [from] = predecessors else {
        return PointReadIndex::empty(id);
    };
    let Some(before) = from.node() else {
        return PointReadIndex::empty(id);
    };
    let Some(step) = steps else {
        return if from.matches_indexed_view(memory) {
            before.point_read_index.clone()
        } else {
            PointReadIndex::empty(id)
        };
    };
    if (transition == PointTransition::Provisional && step.previous.is_some())
        || !step.contiguous
        || !from.matches_indexed_view(&step.first_base)
        || step.produced.arena_id() != memory.arena_id()
    {
        return PointReadIndex::empty(id);
    }
    let mut index = before.point_read_index.clone();
    let record_writes = transition != PointTransition::LoopHead;
    if step.previous.is_none() {
        record_point_read_effect(&mut index, &step.step, 0, id, record_writes);
    } else {
        let effects =
            std::iter::successors(Some(step), |step| step.previous.as_deref()).collect::<Vec<_>>();
        for (position, effect) in effects.into_iter().enumerate().rev() {
            let position = u32::try_from(position).expect("a point's step log fits a u32");
            record_point_read_effect(&mut index, &effect.step, position, id, record_writes);
        }
    }
    index
}

fn record_point_read_effect(
    index: &mut PointReadIndex,
    step: &Arc<MemoryDerivation>,
    position: u32,
    id: ProgramPointId,
    record_writes: bool,
) {
    crate::instrumentation::record_deterministic_work(1);
    match step.as_ref() {
        MemoryDerivation::Store { pointer, .. }
        | MemoryDerivation::RepresentationWrite { pointer, .. }
        | MemoryDerivation::ObjectInitializationRecorded {
            pointer,
            call_output: Some(_),
            ..
        } if read_bucket(&pointer.base).is_some() => {
            let bucket = read_bucket(&pointer.base).expect("indexed write bucket");
            // A symbolic-size write can overlap other fields of the object
            // even when its modeled carrier width does not.
            if indexed_local(&pointer.base)
                && step
                    .single_write_extent()
                    .is_some_and(|(_, extent)| extent.bytes().is_none())
            {
                index.blocks.remove(bucket);
            }
            let output_width = match step.as_ref() {
                MemoryDerivation::ObjectInitializationRecorded { bytes, .. } => Some(*bytes),
                _ => None,
            };
            let width = i64::from(
                output_width
                    .unwrap_or_else(|| step.single_write().expect("single checked write").1),
            );
            let Some((anchor, start)) = read_displacement(&pointer.offset) else {
                index.blocks.remove(bucket);
                return;
            };
            let Some(end) = start
                .checked_add(width)
                .filter(|_| (1..=super::MAX_SCALAR_ACCESS_BYTES).contains(&width))
            else {
                index.blocks.remove(bucket);
                return;
            };
            let origin = read_origin(pointer, anchor);
            let mut block = index
                .blocks
                .get(bucket)
                .filter(|block| block.origin == origin)
                .cloned()
                .unwrap_or_else(|| PointReadObject {
                    generation: id,
                    origin,
                    cells: PointReadCells::default(),
                });
            clear_overlapping_cells(&mut block.cells, start, end);
            if record_writes
                && (output_width.is_some()
                    || matches!(step.as_ref(), MemoryDerivation::Store { value, .. }
                    if {
                        let ty = value.program_type();
                        (MachineIntegerType::from_program_type(ty).is_some()
                            && !value.is_pointer_integer())
                            || ty == ProgramType::Bool
                            || ty.is_pointer()
                            || (indexed_local(&pointer.base) && matches!(ty, ProgramType::Parameter(_)))
                    }))
            {
                block.cells.insert(
                    start,
                    PointReadWrite {
                        end,
                        version: id,
                        source: step.clone(),
                        step: position,
                    },
                );
            }
            if block.cells.is_empty() {
                index.blocks.remove(bucket);
            } else {
                index.blocks.insert(bucket.clone(), block);
            }
        }
        MemoryDerivation::CellsForgotten { .. }
        | MemoryDerivation::CellObserved { .. }
        | MemoryDerivation::BlockDeclared { .. }
        | MemoryDerivation::HeapAllocated { .. }
        | MemoryDerivation::HeapAllocationPending { .. }
        | MemoryDerivation::HeapAllocationFailed { .. }
        | MemoryDerivation::ContractAllocationClaimsChanged { .. }
        | MemoryDerivation::ObjectInitializationRecorded { .. } => {}
        MemoryDerivation::CallHavoc { mutable_ranges, .. }
        | MemoryDerivation::LoopHavoc {
            mutable_ranges: Some(mutable_ranges),
            ..
        } => {
            retain_outside_named_write_objects(index, mutable_ranges, id);
        }
        MemoryDerivation::LocalLifetimeEnded { block, .. } if indexed_local(block) => {
            index.blocks.remove(block);
        }
        MemoryDerivation::HeapFreed {
            allocation_base, ..
        }
        | MemoryDerivation::ContractAllocationRetired {
            allocation_base, ..
        } if read_bucket(&allocation_base.base).is_some() => {
            index
                .blocks
                .remove(read_bucket(&allocation_base.base).expect("indexed lifetime bucket"));
        }
        _ => *index = PointReadIndex::empty(id),
    }
}

/// These object identities are structurally distinct from every indexed
/// automatic object except that exact object. A checked range in such an
/// object can conservatively retire its whole bucket without visiting cells.
fn retain_outside_named_write_objects(
    index: &mut PointReadIndex,
    ranges: &[MemoryRange],
    id: ProgramPointId,
) {
    for range in ranges {
        crate::instrumentation::record_deterministic_work(1);
        let block = &range.base().base;
        if let Some(bucket) = read_bucket(block) {
            index.blocks.remove(bucket);
            continue;
        }
        match block {
            AddressBase::Temporary(_) => {}
            AddressBase::Concrete(_) | AddressBase::StaticObject { .. } => {
                index.blocks.remove(&AddressBase::ExternalArgument);
            }
            _ => {
                *index = PointReadIndex::empty(id);
                return;
            }
        }
    }
}

/// Disjoint intervals have at most one earlier start overlapping the write.
/// Every other hit starts inside the write, so a scalar write removes at most
/// its byte width plus one entry, regardless of the object's size.
fn clear_overlapping_cells(cells: &mut PointReadCells, start: i64, end: i64) {
    if let Some((&earlier, write)) = cells.get_less_than(&start)
        && write.end > start
    {
        cells.remove(&earlier);
    }
    if cells.contains_key(&start) {
        cells.remove(&start);
    }
    while let Some((&later, _)) = cells.get_greater_than(&start)
        && later < end
    {
        cells.remove(&later);
    }
}

fn integer_store_value(step: &MemoryDerivation) -> Option<&StoredMemoryValue> {
    let MemoryDerivation::Store { value, .. } = step else {
        return None;
    };
    (!value.has_pointer_integer_payload()
        && MachineIntegerType::from_program_type(value.program_type()).is_some())
    .then_some(value)
}

fn integer_store_kind(step: &MemoryDerivation) -> Option<LoadKind> {
    // The destination has the cell's outer type. Its source read keeps its
    // own kind, including a slice count's kind.
    match integer_store_value(step)?.program_type() {
        ProgramType::Int64 | ProgramType::UInt64 => Some(LoadKind::Bits64),
        ty => LoadKind::of_type(ty),
    }
}

impl PartialEq for PathLink {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}

impl Eq for PathLink {}

impl std::hash::Hash for PathLink {
    fn hash<H: std::hash::Hasher>(&self, _: &mut H) {}
}

impl PartialOrd for PathLink {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for PathLink {
    fn cmp(&self, _: &Self) -> std::cmp::Ordering {
        std::cmp::Ordering::Equal
    }
}

// A program point: a node a proof path reached, which Surface names with
// `at(point, ...)`. A memory read is lowered to its version point, the point
// back to which the recorded steps show the cell unchanged, and holds that
// point.
//
// Every read includes the version point it names in its term key.

/// Where a point's memory is held. A point whose memory is the state its
/// node recorded holds none of its own (`design/point-named-reads.md`, "Plan":
/// a read term holds a point and a cell, and no memory snapshot).
#[derive(Clone)]
enum PointMemory {
    /// A memory the point carries: a view of its node's state, or the
    /// memory of a test point with no node.
    Snapshot(SharedMemory),
    /// The state the point's node recorded, read through the session's node
    /// table. The point holds only that memory's arena identity, so its key
    /// ([`ProgramPoint::read_key`]) and its `Eq`, `Ord` and `Hash` need no
    /// lookup: a kernel term's interned key can outlive the session and
    /// thread whose table holds its node (the interner is process-global).
    /// It holds no memory, so a state can hold reads named at its own node.
    OfPoint((u32, u32)),
}

#[derive(Clone)]
pub struct ProgramPoint {
    memory: PointMemory,
    path: PathLink,
    read: ReadSelection,
}

#[derive(Clone)]
enum ReadSelection {
    /// A state's point, before a read selects its version: a read built
    /// here is named at the version the path selects for its cell.
    Unselected,
    Exact,
    /// Selected for one cell by its last possible write on the observation path.
    CellVersion,
    Entry,
    CallOutput,
    IndexedCell,
    /// Selected by the write at this position in the version point's own
    /// step log, counted from its newest step. The tag holds no step: the
    /// point's node holds it ([`ProgramPoint::indexed_write`]).
    IndexedWrite(u32),
}

impl ReadSelection {
    fn name(&self) -> &'static str {
        match self {
            Self::Unselected => "Unselected",
            Self::Exact => "Exact",
            Self::CellVersion => "CellVersion",
            Self::Entry => "Entry",
            Self::CallOutput => "CallOutput",
            Self::IndexedCell => "IndexedCell",
            Self::IndexedWrite(_) => "IndexedWrite",
        }
    }
}

impl std::fmt::Debug for ProgramPoint {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let mut point = f.debug_struct("ProgramPoint");
        if let Some(version) = self.read_version_id() {
            point.field("version", &version);
        } else {
            // The memory's arena identity, not its cells: a memory can hold
            // every cell of a large program state.
            point
                .field("memory", &self.seen_memory_arena_id())
                .field("path", &self.path);
        }
        point.field("read", &self.read.name()).finish()
    }
}

/// Identity of a read, separate from the memory view retained for checking.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(in crate::kernel) enum ReadKey {
    Point(ProgramPointId),
    /// A rewritten or unverified view has no evidence it still names the
    /// recorded bytes. Keep its explicit view in the key.
    View(ProgramPointId, (u32, u32)),
}

/// A view's arena id is its arena token, an allocation counter, and its
/// dense id within the arena. Hashing omits the token, as
/// [`ProgramPointId`]'s does, so the hash is the same in every run.
impl std::hash::Hash for ReadKey {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        std::mem::discriminant(self).hash(state);
        match self {
            Self::Point(id) => id.hash(state),
            Self::View(id, (_, view)) => {
                id.hash(state);
                view.hash(state);
            }
        }
    }
}

/// A point's written-read identity ([`ProgramPoint::written_read_key`]).
/// Equality compares the arena ids whole. Hashing omits each arena token, an
/// allocation counter that advances at every session and function, as
/// [`ReadKey`]'s and [`ProgramPointId`]'s hashes do: a term's content
/// fingerprint hashes this key, and must not depend on which sessions ran
/// before it.
#[derive(Eq, PartialEq)]
pub(in crate::kernel) struct WrittenReadKey<'a> {
    seen: (u32, u32),
    point: Option<ProgramPointId>,
    view: &'a IndexedView,
    read: std::mem::Discriminant<ReadSelection>,
    write: Option<u32>,
}

impl std::hash::Hash for WrittenReadKey<'_> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.seen.1.hash(state);
        self.point.hash(state);
        std::mem::discriminant(self.view).hash(state);
        if let IndexedView::Materialized((_, view)) = self.view {
            view.hash(state);
        }
        self.read.hash(state);
        self.write.hash(state);
    }
}

/// Identity of a point that selects no version: where it is on its path and
/// which view of that place's state it sees, as a read's key says (step 4f).
/// Only a test point with no path is identified by the memory it holds.
#[derive(Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
enum UnselectedKey<'a> {
    At(ReadKey),
    Detached(&'a SharedMemory),
}

impl PartialEq for ProgramPoint {
    fn eq(&self, other: &Self) -> bool {
        match (self.read_version_id(), other.read_version_id()) {
            (None, None) => self.unselected_key() == other.unselected_key(),
            (Some(_), Some(_)) => self.read_key() == other.read_key(),
            // A point that names a read is never a state's unselected point.
            _ => false,
        }
    }
}

impl Eq for ProgramPoint {}

impl std::hash::Hash for ProgramPoint {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        if self.read_version_id().is_some() {
            self.read_key().hash(state);
        } else {
            self.unselected_key().hash(state);
        }
    }
}

impl PartialOrd for ProgramPoint {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for ProgramPoint {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        match (self.read_version_id(), other.read_version_id()) {
            (None, None) => self.unselected_key().cmp(&other.unselected_key()),
            (None, Some(_)) => std::cmp::Ordering::Less,
            (Some(_), None) => std::cmp::Ordering::Greater,
            (Some(_), Some(_)) => self.read_key().cmp(&other.read_key()),
        }
    }
}

impl ProgramPoint {
    /// The point `node` recorded, read with `read`.
    fn of_node(node: &PointNode, read: ReadSelection) -> Self {
        Self {
            memory: PointMemory::OfPoint(node.memory.arena_id()),
            path: PathLink(Some(node.id), IndexedView::Recorded, EntrySetup::Closed),
            read,
        }
    }

    /// A test point for a bare memory with no place on a path.
    #[cfg(test)]
    pub fn detached(memory: &SharedMemory) -> Self {
        Self {
            memory: PointMemory::Snapshot(memory.clone()),
            path: PathLink::default(),
            read: ReadSelection::Unselected,
        }
    }

    /// A test point for a bare memory, placed at the first point that held
    /// it, or nowhere when no point did. Production points come from states.
    #[cfg(test)]
    pub fn unplaced(memory: &SharedMemory) -> Self {
        let point = match memory.occurrence() {
            Some(node) => Self {
                memory: PointMemory::Snapshot(memory.clone()),
                path: PathLink(Some(node.id), IndexedView::Recorded, EntrySetup::Closed),
                read: ReadSelection::Unselected,
            }
            .settled(),
            None => Self::starting_at(memory.memory()),
        };
        point.for_exact_read()
    }

    /// [`Self::unplaced`], for tests.
    #[cfg(test)]
    pub fn at(memory: &SharedMemory) -> Self {
        Self::unplaced(memory)
    }

    /// The first point whose state `memory` is, or of which it is a view.
    pub(crate) fn memory_occurrence_id(memory: &SharedMemory) -> Option<ProgramPointId> {
        memory.occurrence().map(|node| node.id)
    }

    /// The point this point's memory is the state at: its own path's point.
    /// `None` for a point with no path.
    pub(crate) fn memory_point_id(&self) -> Option<ProgramPointId> {
        self.path.id()
    }

    fn memory_node(&self) -> Option<Arc<PointNode>> {
        self.path.node()
    }

    /// The point on a path a read through this point was made at: the
    /// point's own path. `None` for a point with no path.
    pub(crate) fn read_site(&self) -> Option<PathLink> {
        self.path.id().is_some().then(|| self.path.clone())
    }

    /// A memory-only point for a bare `SymbolicMemory` value. Only tests
    /// still build one; they move to real points or are deleted, and then
    /// this goes.
    #[cfg(test)]
    pub(crate) fn of_memory(memory: &SymbolicMemory) -> Self {
        Self::at(&intern_memory(memory.clone()))
    }

    /// The first point of a new path, standing at `memory`: a place no other
    /// point leads to, such as the memory a pure theorem quantifies over. Unlike
    /// [`ProgramPoint::of_memory`], the point has a place on a path, so reads
    /// there can be followed back along it.
    pub(crate) fn starting_at(memory: &SymbolicMemory) -> Self {
        let shared = intern_memory_ref(memory);
        let path = PathLink::default().after(shared.clone(), memory.pending_steps.clone());
        Self {
            memory: PointMemory::Snapshot(shared),
            path,
            read: ReadSelection::Unselected,
        }
        .settled()
    }

    /// The point a fact places `memory` at: the state at `path`, as a
    /// fact that quotes a memory and its point says it is.
    pub(crate) fn of_fact(memory: &SymbolicMemory, path: &PathLink) -> Self {
        Self {
            memory: PointMemory::Snapshot(intern_memory_ref(memory)),
            path: path.clone(),
            read: ReadSelection::Unselected,
        }
        .settled()
    }

    /// The point a state stands at on its path.
    #[cfg_attr(not(test), allow(dead_code))]
    /// The point a state with `memory` stands at, `path` being the last
    /// point it reached. Steps the state has taken since, still in the
    /// memory's log, are a point of their own after that one, so the point
    /// handed out holds the memory it names. The log determines the
    /// successor even when the steps return to the predecessor's contents.
    pub(super) fn of_state(memory: &SymbolicMemory, path: &PathLink) -> Self {
        assert!(
            memory.pending_steps.is_none(),
            "a state with staged steps is read before its atomic region completes"
        );
        Self {
            memory: PointMemory::Snapshot(intern_memory_ref(memory)),
            path: path.clone(),
            read: ReadSelection::Unselected,
        }
        .settled()
    }

    /// The memory this point sees: its own snapshot, or the state its node
    /// recorded, by value: no caller borrows the memory from the point, so the
    /// point need not hold it. Every use of a point's or a read's memory goes
    /// through here (`design/point-named-reads.md`, plan step 2); its callers
    /// are the work list for moving reads off their memory.
    pub(crate) fn seen_memory(&self) -> SharedMemory {
        match &self.memory {
            PointMemory::Snapshot(memory) => memory.clone(),
            PointMemory::OfPoint(_) => self
                .path
                .node()
                .expect("a recorded point's node is in this session's table")
                .memory
                .clone(),
        }
    }

    /// The arena identity of the memory this point sees, held on the point:
    /// no lookup, so keys and comparisons can use it outside the session.
    fn seen_memory_arena_id(&self) -> (u32, u32) {
        match &self.memory {
            PointMemory::Snapshot(memory) => memory.arena_id(),
            PointMemory::OfPoint(arena_id) => *arena_id,
        }
    }

    /// Whether this point holds no memory of its own: its memory is the
    /// state its node recorded, read through the node.
    #[cfg(test)]
    pub(crate) fn is_point_only(&self) -> bool {
        matches!(self.memory, PointMemory::OfPoint(_))
    }

    /// This point with no memory of its own wherever its memory is the state
    /// its node recorded. Every point is built through here.
    fn settled(mut self) -> Self {
        if let PointMemory::Snapshot(memory) = &self.memory
            && matches!(self.path.1, IndexedView::Recorded)
            && let Some(node) = self.path.node()
            && node.memory.arena_id() == memory.arena_id()
        {
            self.memory = PointMemory::OfPoint(node.memory.arena_id());
        }
        self
    }

    /// This point with its memory's values renamed: the same place on the
    /// path, its memory spelled with substituted variables.
    pub(crate) fn with_renamed_memory(&self, memory: SharedMemory) -> Self {
        Self {
            memory: PointMemory::Snapshot(memory),
            path: self.path.clone(),
            read: self.read.clone(),
        }
        .settled()
    }

    /// Where on its path this point is.
    pub(crate) fn path_link(&self) -> &PathLink {
        &self.path
    }

    /// [`PathLink::continued`] from this point, which also stands at the
    /// memory it sees.
    pub(crate) fn continued(&self, memory: SharedMemory, steps: Option<Arc<StepLog>>) -> PathLink {
        if steps.is_none() && self.seen_memory_arena_id() == memory.arena_id() {
            return self.path.clone();
        }
        self.path.continued(memory, steps)
    }

    /// This point's identity on its path, or none for a point built from a
    /// bare memory state.
    #[cfg_attr(not(test), allow(dead_code))]
    pub(crate) fn id(&self) -> Option<ProgramPointId> {
        self.path.id()
    }

    /// The point in a read's key, whether selected exactly or as a version.
    pub(crate) fn read_version_id(&self) -> Option<ProgramPointId> {
        if !matches!(self.read, ReadSelection::Unselected) {
            self.id()
        } else {
            None
        }
    }

    /// The key of the read this point names. Every read is named by a
    /// version, selected when its term is built.
    pub(in crate::kernel) fn read_key(&self) -> ReadKey {
        self.read_key_at(
            self.read_version_id()
                .expect("a read is named by a version"),
        )
    }

    /// The identity `Eq`, `Ord` and `Hash` give a point that selects no
    /// version. No table lookup.
    fn unselected_key(&self) -> UnselectedKey<'_> {
        match (self.path.id(), &self.memory) {
            (Some(id), _) => UnselectedKey::At(self.read_key_at(id)),
            (None, PointMemory::Snapshot(memory)) => UnselectedKey::Detached(memory),
            (None, PointMemory::OfPoint(_)) => {
                unreachable!("a recorded point has a path")
            }
        }
    }

    /// The key of the read this point names, or none for a point that
    /// selects no version.
    pub(in crate::kernel) fn selected_read_key(&self) -> Option<ReadKey> {
        self.read_version_id().map(|id| self.read_key_at(id))
    }

    /// A retained read can be raised back into a proof with its producer's
    /// view, place and selection. Two such reads can still name the same value.
    pub(in crate::kernel) fn written_read_key(&self) -> WrittenReadKey<'_> {
        let write = match &self.read {
            ReadSelection::IndexedWrite(step) => Some(*step),
            _ => None,
        };
        WrittenReadKey {
            seen: self.seen_memory_arena_id(),
            point: self.path.id(),
            view: &self.path.1,
            read: std::mem::discriminant(&self.read),
            write,
        }
    }

    /// The key a read application is congruent under: its version's.
    pub(in crate::kernel) fn congruence_read_key(&self) -> ReadKey {
        self.read_key()
    }

    pub(in crate::kernel) fn observation_key(&self) -> ReadKey {
        self.read_key_at(
            self.id()
                .expect("an observation is made at a point on a path"),
        )
    }

    /// The read can be identified by the point alone, including through a
    /// view that only materialized names for bytes the point already held.
    pub(crate) fn has_certified_read_view(&self) -> bool {
        matches!(self.observation_key(), ReadKey::Point(_))
    }

    /// The history of changes this point's recorded view continues, if it
    /// has one.
    fn recorded_touch_index(&self) -> Option<touches::TouchIndex> {
        let node = self.path.node()?;
        self.path
            .matches_indexed_view(&self.seen_memory())
            .then(|| node.touch_index.clone())
    }

    /// The point a `kind` read of `pointer` made at this point is named at:
    /// the version the index selects for the cell at the node where this
    /// point's memory is known to hold, as a C read there is named, else
    /// [`Self::unchanged_since`].
    pub(crate) fn point_for_read(&self, pointer: &Address, kind: LoadKind) -> Option<Self> {
        let node = self.path.node()?;
        let at = Self {
            memory: PointMemory::OfPoint(node.memory.arena_id()),
            path: self.path.clone(),
            read: ReadSelection::Unselected,
        };
        kind.scalar_read_type()
            .and_then(|value_type| at.read_version(pointer, value_type))
            .or_else(|| self.unchanged_since(pointer, kind.byte_width()))
    }

    /// The version of the complete pointer cell, including its upper bytes.
    pub(crate) fn pointer_read_point(&self, pointer: &Address) -> Self {
        self.unchanged_since(pointer, crate::kernel::C_POINTER_BYTE_WIDTH)
            .unwrap_or_else(|| self.clone().for_exact_read())
    }

    /// A read of `bytes` at `pointer` made at the site this read was made at:
    /// the version the touch index names there, or this read's own version
    /// when the site or the width is unknown. Rewriting a read's address
    /// moves it this way rather than walking memory.
    pub(crate) fn reread_at_site(&self, pointer: &Address, bytes: Option<u32>) -> Self {
        let Some((site, node)) = self
            .read_site()
            .and_then(|site| site.node().map(|node| (site, node)))
        else {
            return self.clone();
        };
        let at = Self {
            memory: PointMemory::OfPoint(node.memory.arena_id()),
            path: site,
            read: ReadSelection::Unselected,
        };
        bytes
            .and_then(|bytes| at.unchanged_since(pointer, bytes))
            .unwrap_or_else(|| self.clone())
    }

    /// The version a read of the object pointer cell `cell` made at this
    /// read's site is named at: the one lowering names for that pointer place
    /// there ([`Self::place_read_version`]), so a rewritten read is the read
    /// its rewritten source lowers to. This read's own version when the site
    /// is unknown.
    pub(crate) fn reread_pointer_place_at_site(&self, cell: &Address) -> Self {
        let Some((site, node)) = self
            .read_site()
            .and_then(|site| site.node().map(|node| (site, node)))
        else {
            return self.clone();
        };
        let at = Self {
            memory: PointMemory::OfPoint(node.memory.arena_id()),
            path: site,
            read: ReadSelection::Unselected,
        };
        at.place_read_version(cell, ProgramType::VoidPointer)
            .unwrap_or_else(|| self.clone())
    }

    /// The point a read of `bytes` at `pointer` made at this point is named
    /// at: the newest point at or before the read's site after which nothing
    /// on the path could have changed those bytes. A walked snapshot can
    /// precede a store on the way to its read site. Only a node where the
    /// snapshot is known to hold can supply the cell's version.
    pub(crate) fn unchanged_since(&self, pointer: &Address, bytes: u32) -> Option<Self> {
        let node = self.memory_node()?;
        let stored = Self::stored_cell(pointer);
        let version = node
            .touch_index
            .last_change(stored.as_ref().unwrap_or(pointer), bytes)
            .node()?;
        Some(Self::of_node(&version, ReadSelection::CellVersion))
    }

    /// [`Self::unchanged_since`] for a read of `extent`. A value of an
    /// abstract type has no fixed width, `sizeof(T)` bytes, so it is named
    /// after the last change to any byte of its object: coarser than its own
    /// bytes, never later than they last changed, and one lookup.
    pub(crate) fn unchanged_since_extent(
        &self,
        pointer: &Address,
        extent: crate::kernel::AccessExtent,
    ) -> Option<Self> {
        match extent {
            crate::kernel::AccessExtent::Bytes(bytes) => self.unchanged_since(pointer, bytes),
            crate::kernel::AccessExtent::Object(_) => {
                let stored = Self::stored_cell(pointer);
                self.block_unchanged_since(&stored.as_ref().unwrap_or(pointer).base)
            }
        }
    }

    /// A cell reached through a pointer read is in the object that read's
    /// defining store pointed at: the store's value names the object.
    fn stored_cell(pointer: &Address) -> Option<Address> {
        pointer.as_loaded_value().and_then(|read| {
            let stored = read.point.indexed_pointer_store(&read.defining_address)?;
            let OffsetView::Constant(bytes) = read.displacement.view() else {
                return None;
            };
            Some(stored.address().offset_by_bytes(u32::try_from(bytes).ok()?))
        })
    }

    /// [`Self::unchanged_since`] for every byte of the object `block`: the
    /// newest point after which nothing could have changed any of them.
    pub(crate) fn block_unchanged_since(&self, block: &AddressBase) -> Option<Self> {
        let version = self
            .memory_node()?
            .touch_index
            .last_block_change(block)
            .node()?;
        Some(Self::of_node(&version, ReadSelection::CellVersion))
    }

    fn read_key_at(&self, id: ProgramPointId) -> ReadKey {
        // From the point alone, with no table lookup, so a key held past its
        // node's session still compares ([`PointMemory::OfPoint`]). A
        // snapshot with the recorded view is not its node's state: every
        // point is built through [`Self::settled`], which makes a snapshot
        // of that state `OfPoint`.
        let seen = self.seen_memory_arena_id();
        let recorded = match (&self.memory, &self.path.1) {
            (PointMemory::OfPoint(_), IndexedView::Recorded) => true,
            (PointMemory::Snapshot(_), IndexedView::Recorded) => false,
            (_, IndexedView::Materialized(view)) => *view == seen,
            (_, IndexedView::Unverified) => false,
        };
        if recorded {
            ReadKey::Point(id)
        } else {
            ReadKey::View(id, seen)
        }
    }

    pub(crate) fn names_exact_read(&self, read: &Self) -> bool {
        self.id()
            .is_some_and(|id| self.read_key_at(id) == read.read_key())
    }

    /// Whether this recorded view can name the supplied read. A selected
    /// version admits another certified view of the same point. An
    /// unselected read still has a memory identity in its kernel term.
    pub(crate) fn names_read_view(&self, read: &Self) -> bool {
        if read.read_version_id().is_some() {
            self.names_exact_read(read)
        } else {
            read.id().is_some_and(|id| {
                self.id() == Some(id) && self.seen_memory_arena_id() == read.seen_memory_arena_id()
            })
        }
    }

    /// An exact read keeps the selected point even if another point has equal
    /// memory or supplies the cell's ordinary version.
    pub(crate) fn for_exact_read(mut self) -> Self {
        // Only a test's detached point has no path, and so no point to keep.
        if self.id().is_none() {
            return self;
        }
        self.read = ReadSelection::Exact;
        self
    }

    /// This point selected as an indexed cell read, as an unwritten static
    /// cell's entry version is: for tests that build one cell's load from
    /// two selection kinds of one point.
    #[cfg(test)]
    pub(in crate::kernel) fn for_indexed_cell_read(mut self) -> Self {
        self.read = ReadSelection::IndexedCell;
        self
    }

    pub(crate) fn is_exact_read(&self) -> bool {
        matches!(self.read, ReadSelection::Exact | ReadSelection::CellVersion)
            && self.id().is_some()
    }

    pub(crate) fn is_cell_version(&self) -> bool {
        matches!(self.read, ReadSelection::CellVersion)
    }

    pub(crate) fn is_cell_version_at_function_entry(&self) -> bool {
        self.is_cell_version() && self.path.node().is_some_and(|node| node.function_entry)
    }

    /// Skip the recorded suffix that is already known to leave the entire
    /// parameter storage alone. An unverified view cannot use the suffix.
    pub(in crate::kernel) fn parameter_read_start(&self, block: &AddressBase) -> Self {
        self.parameter_read_anchor(block)
            .and_then(|anchor| anchor.read(ReadSelection::Unselected))
            .unwrap_or_else(|| self.clone())
    }

    /// The recorded start of the suffix that left `block` alone, with the
    /// view it was recorded in. An unverified view cannot use the suffix.
    fn parameter_read_anchor(&self, block: &AddressBase) -> Option<ReadVersionPoint> {
        if !external_storage(block) {
            return None;
        }
        let node = self
            .path
            .node()
            .filter(|_| self.path.matches_indexed_view(&self.seen_memory()))?;
        let anchor = node.external_read_start.as_ref()?;
        session_nodes::node(anchor.point)?;
        Some(anchor.clone())
    }

    /// This point as an anchor: its node, with the view it holds.
    fn as_read_anchor(&self) -> Option<ReadVersionPoint> {
        Some(ReadVersionPoint {
            point: self.path.node()?.id,
            view: self.path.1.clone(),
            memory: self.seen_memory(),
        })
    }

    /// A recorded version for an array in automatic, static, heap, or caller storage.
    pub(crate) fn indexed_array_version(&self, block: &AddressBase) -> Option<Self> {
        if indexed_array_object(block) {
            return self.indexed_block_array_version(block);
        }
        if !external_storage(block) {
            return None;
        }
        let anchor = external_array_anchor(&self.path, &self.seen_memory())?;
        let origin = session_nodes::node(anchor.point)?;
        if !origin.function_entry && *block != AddressBase::ExternalArgument {
            return None;
        }
        Some(Self::of_node(&origin, ReadSelection::Exact))
    }

    fn indexed_block_array_version(&self, block: &AddressBase) -> Option<Self> {
        if !self.path.matches_indexed_view(&self.seen_memory()) {
            return None;
        }
        let current = self.path.node()?;
        if current.function_entry && block.is_static_storage_block() {
            return Some(self.clone().for_exact_read());
        }
        let versions = current.array_block_versions.as_ref()?;
        if let Some(write) = versions.writes.get(block) {
            let version = session_nodes::node(write.point)?;
            return Some(Self::of_node(&version, ReadSelection::Exact));
        }
        if !block.is_static_storage_block() {
            return None;
        }
        versions.static_entry.as_ref()?.read(ReadSelection::Exact)
    }

    /// A scalar supplied by the caller can have a version even when no
    /// store supplies a value. Use the recorded disjoint suffix only when
    /// it reaches a verified function-entry view.
    pub(crate) fn entry_integer_version(&self, pointer: &Address, kind: LoadKind) -> Option<Self> {
        if !kind.is_word32()
            && !matches!(
                kind,
                LoadKind::Int8
                    | LoadKind::UInt8
                    | LoadKind::Int16
                    | LoadKind::UInt16
                    | LoadKind::Bits64
                    | LoadKind::Int128
                    | LoadKind::UInt128
            )
        {
            return None;
        }
        self.external_entry_read(pointer, Some(kind.byte_width()), false)
    }

    pub(crate) fn generic_entry_version(
        &self,
        pointer: &Address,
        parameter: super::TypeParameterName,
    ) -> Option<Self> {
        if parameter.is_enum() {
            return None;
        }
        self.external_entry_read(pointer, None, false)
    }

    /// The entry version of a caller cell of `bytes`, when unknown its width
    /// is `None`: from a suffix that left all caller storage alone, or, for
    /// a known width, from a record of the caller bytes written since entry.
    fn external_entry_read(
        &self,
        pointer: &Address,
        bytes: Option<u32>,
        allow_materialized_entry: bool,
    ) -> Option<Self> {
        if pointer.base != AddressBase::ExternalArgument {
            return None;
        }
        self.external_entry_read_from_suffix(pointer, allow_materialized_entry)
            .or_else(|| {
                let bytes = bytes?;
                if !self.path.matches_indexed_view(&self.seen_memory()) {
                    return None;
                }
                self.path
                    .node()?
                    .external_entry_writes
                    .as_ref()?
                    .unwritten_entry_read(pointer, bytes, allow_materialized_entry)
            })
    }

    fn external_entry_read_from_suffix(
        &self,
        pointer: &Address,
        allow_materialized_entry: bool,
    ) -> Option<Self> {
        let anchor = self
            .parameter_read_anchor(&pointer.base)
            .or_else(|| self.as_read_anchor())?;
        let node = session_nodes::node(anchor.point)?;
        // Entry setup can attach a proof view to the root without executing
        // a write. Its selected reads name the original entry bytes, including
        // when a symbolic index does not pick one of its materialized cells.
        let view_matches = match &anchor.view {
            IndexedView::Recorded => node.memory.arena_id() == anchor.memory.arena_id(),
            IndexedView::Materialized(view) => *view == anchor.memory.arena_id(),
            IndexedView::Unverified => false,
        };
        if !node.function_entry
            || !view_matches
            || node.memory.memory() != &SymbolicMemory::default()
            || (!allow_materialized_entry && anchor.memory.memory() != &SymbolicMemory::default())
        {
            return None;
        }
        Some(Self::of_node(&node, ReadSelection::Entry))
    }

    pub(crate) fn is_entry_read(&self) -> bool {
        matches!(self.read, ReadSelection::Entry)
            && self.path.matches_indexed_view(&self.seen_memory())
    }

    /// A rewritten address keeps this entry only when ordinary lowering can
    /// select it for the new cell too.
    pub(in crate::kernel) fn entry_version_after_rewrite(
        &self,
        pointer: &Address,
        kind: LoadKind,
    ) -> Option<Self> {
        if self.is_entry_read() {
            self.entry_integer_version(pointer, kind)
        } else {
            None
        }
    }

    /// The original entry version that a logical read or a materialized
    /// observation can name even when entry setup attached a proof view.
    pub(crate) fn entry_cell_version(
        &self,
        pointer: &Address,
        value_type: ProgramType,
    ) -> Option<Self> {
        match value_type {
            ProgramType::Int8
            | ProgramType::UInt8
            | ProgramType::Int16
            | ProgramType::UInt16
            | ProgramType::Int32
            | ProgramType::UInt32
            | ProgramType::Int64
            | ProgramType::UInt64
            | ProgramType::Int128
            | ProgramType::UInt128 => self
                .external_entry_read(pointer, Some(value_type.byte_width()), true)
                .or_else(|| self.entry_read_through_loaded_pointer(pointer, value_type)),
            value_type if value_type.is_pointer() => {
                self.external_entry_read(pointer, Some(value_type.byte_width()), true)
            }
            ProgramType::Parameter(parameter) if !parameter.is_enum() => {
                self.external_entry_read(pointer, None, true)
            }
            _ => None,
        }
    }

    /// A pointer read at this function's entry cannot designate a local
    /// created later. A suffix already known to affect only local storage
    /// therefore leaves the caller cell it designates at the entry version.
    fn entry_read_through_loaded_pointer(
        &self,
        pointer: &Address,
        value_type: ProgramType,
    ) -> Option<Self> {
        let loaded = pointer.as_loaded_value()?;
        let current = self.path.node()?;
        if !self.has_certified_read_view() {
            return None;
        }
        // The existing 64-bit model-pointer reads use the current entry
        // name. Other widths need the pointer's own recorded entry load.
        if current.function_entry && matches!(value_type, ProgramType::Int64 | ProgramType::UInt64)
        {
            return Some(self.clone().for_exact_read());
        }
        let entry = self.parameter_read_start(&AddressBase::ExternalArgument);
        let root = entry.path.node()?;
        (root.function_entry
            && entry.has_certified_read_view()
            && loaded.point.has_certified_read_view()
            && loaded.point.read_version_id() == entry.id())
        .then(|| entry.for_exact_read())
    }

    pub(in crate::kernel) fn supports_static_entry_version(
        pointer: &Address,
        value_type: ProgramType,
    ) -> bool {
        pointer.base.is_static_storage_block()
            && MachineIntegerType::from_program_type(value_type).is_some()
    }

    /// The entry version of a static integer cell for which the recorded
    /// path has no writes to any byte it reads.
    pub(in crate::kernel) fn unwritten_static_scalar_version(
        &self,
        pointer: &Address,
        value_type: ProgramType,
    ) -> Option<Self> {
        if !Self::supports_static_entry_version(pointer, value_type)
            || !self.has_certified_read_view()
        {
            return None;
        }
        let current = self.path.node()?;
        if current.function_entry {
            let mut entry = self.clone();
            entry.read = ReadSelection::IndexedCell;
            return Some(entry);
        }
        let versions = current.array_block_versions.as_ref()?;
        if let Some(write) = versions.writes.get(&pointer.base) {
            let written = write.static_writes.as_ref()?;
            let mut span = super::static_cell_byte_span(pointer, value_type.byte_width())?;
            // Indexed call ranges have signed 32-bit byte endpoints. A
            // fixed scalar offset can use the rest of the address space.
            let limit = i64::from(i32::MAX);
            let changed_by_call = span.start < limit
                && written
                    .calls
                    .latest(span.start as u32..span.end.min(limit) as u32)
                    .is_some();
            if changed_by_call
                || span.any(|byte| {
                    crate::instrumentation::record_deterministic_work(1);
                    written.stores.contains(&byte)
                })
            {
                return None;
            }
        }
        versions
            .static_entry
            .as_ref()?
            .read(ReadSelection::IndexedCell)
    }

    /// The version a read of `pointer` as `value_type` is named at from this
    /// point, when the point indexes select one. Producers are moving to this
    /// one question, asked after a value the memory holds for the cell
    /// (`design/point-named-reads.md`, P1), so that two producers of one cell
    /// at one point name it alike. Logical integer reads ask it.
    pub(crate) fn read_version(&self, pointer: &Address, value_type: ProgramType) -> Option<Self> {
        if MachineIntegerType::from_program_type(value_type).is_none() && !value_type.is_pointer() {
            return None;
        }
        self.ordinary_typed_version(pointer, value_type)
            .or_else(|| self.entry_cell_version(pointer, value_type))
    }

    /// The version a read of the place `cell`, decoded at `ty`, names from
    /// this point: the one question lowering's pointer place reads and the
    /// raiser's spelling of them both ask, so a raised read lowers back to
    /// the load it names (`docs/internals/raise-lower-principle.md`). In order:
    ///
    /// 1. a read of `cell` the memory already holds in `cell` itself (a
    ///    materialized read, or the load variable registered for it): the
    ///    memory states that value, so a read names it rather than a second
    ///    load of the same bytes;
    /// 2. the version the point indexes select for `ty`
    ///    ([`Self::ordinary_typed_version`]);
    /// 3. the cell's function-entry version, when the path leaves a caller
    ///    cell unchanged ([`Self::entry_cell_version`]);
    /// 4. the last change to any byte of the pointer cell
    ///    ([`Self::pointer_read_point`]).
    ///
    /// Each step reads only program state (memory contents and the point
    /// indexes), never facts, so lowering stays fact-stable. Pointer places
    /// only: integer reads still ask [`Self::read_version`] and
    /// [`Self::point_for_read`] (`design/point-named-reads.md`).
    pub(crate) fn place_read_version(&self, cell: &Address, ty: ProgramType) -> Option<Self> {
        if !ty.is_pointer() && !ty.is_slice_pointer() {
            return None;
        }
        self.materialized_self_read(cell)
            .or_else(|| self.ordinary_typed_version(cell, ty))
            .or_else(|| self.entry_cell_version(cell, ty))
            .or_else(|| self.id().map(|_| self.pointer_read_point(cell)))
    }

    /// The point of the read of `cell` that this point's memory holds in
    /// `cell` itself, as a loaded value or as its registered load variable.
    pub(in crate::kernel) fn materialized_self_read(&self, cell: &Address) -> Option<Self> {
        let Some(ProgramValue::Pointer(stored)) = self.seen_memory().memory().known_value(cell)
        else {
            return None;
        };
        let address = stored.address();
        if let Some(read) = address.as_loaded_value() {
            return (read.defining_address == *cell
                && matches!(read.displacement.view(), OffsetView::Constant(0)))
            .then_some(read.point);
        }
        let crate::kernel::AddressParts {
            base: AddressBase::Symbolic(variable),
            offset,
            ..
        } = &**address
        else {
            return None;
        };
        if !matches!(offset.view(), OffsetView::Constant(0)) {
            return None;
        }
        let (point, registered) =
            crate::kernel::eval::registered_load_point_for_variable(variable)?;
        (registered == *cell).then_some(point)
    }

    pub(crate) fn ordinary_typed_version(
        &self,
        pointer: &Address,
        value_type: ProgramType,
    ) -> Option<Self> {
        self.indexed_typed_version(pointer, value_type)
            .or_else(|| {
                MachineIntegerType::from_program_type(value_type)?;
                self.call_output_integer_version(pointer, LoadKind::of_type(value_type)?)
            })
            .or_else(|| self.unwritten_static_scalar_version(pointer, value_type))
            .or_else(|| self.entry_cell_version(pointer, value_type))
    }

    pub(in crate::kernel) fn supports_local_call_output(pointer: &Address) -> bool {
        indexed_local(&pointer.base) && matches!(pointer.offset.view(), OffsetView::Constant(0))
    }

    pub(in crate::kernel) fn call_output_integer_version(
        &self,
        pointer: &Address,
        kind: LoadKind,
    ) -> Option<Self> {
        if pointer.base.is_static_storage_block() {
            return self.whole_static_call_output(pointer, kind.byte_width());
        }
        if !Self::supports_local_call_output(pointer) {
            return None;
        }
        self.indexed_version(pointer, kind.byte_width(), |effect| {
            matches!(
                effect,
                MemoryDerivation::ObjectInitializationRecorded {
                    call_output: Some(output),
                    ..
                } if kind.reads_word_of(*output)
            )
        })
    }

    /// A call with one complete static scalar in its checked footprint creates
    /// that word's next version, even though the caller does not know its bits.
    fn whole_static_call_output(&self, pointer: &Address, bytes: u32) -> Option<Self> {
        use crate::kernel::effective_type::CAccessClass;

        let seen_memory = self.seen_memory();

        let memory = seen_memory.memory();
        if !matches!(pointer.offset.view(), OffsetView::Constant(0))
            || memory.block_size(&pointer.base)?.as_const()? != bytes
            || !matches!(
                memory.declared_class(pointer),
                Some(CAccessClass::Scalar(_))
            )
        {
            return None;
        }
        let mut version = self.indexed_block_array_version(&pointer.base)?;
        let version_node = version.path.node()?;
        let source = &version_node.steps.as_ref()?.step;
        let MemoryDerivation::CallHavoc { mutable_ranges, .. } = source.as_ref() else {
            return None;
        };
        let [range] = mutable_ranges.as_slice() else {
            return None;
        };
        if range.base().base != pointer.base || super::static_call_range(range)?.0 != (0..bytes) {
            return None;
        }
        version.read = ReadSelection::CallOutput;
        Some(version)
    }

    pub(crate) fn supports_indexed_version(pointer: &Address) -> bool {
        read_bucket(&pointer.base).is_some()
            || (pointer.base.is_static_storage_block()
                && matches!(pointer.offset.view(), OffsetView::Constant(0)))
    }

    /// A direct integer cell's version, if this path has a recorded direct write
    /// and the transitions after it preserve the object by construction.
    pub(crate) fn indexed_integer_version(
        &self,
        pointer: &Address,
        kind: LoadKind,
    ) -> Option<Self> {
        self.indexed_version(pointer, kind.byte_width(), |store| {
            integer_store_kind(store) == Some(kind)
        })
    }

    pub(crate) fn indexed_typed_version(
        &self,
        pointer: &Address,
        value_type: ProgramType,
    ) -> Option<Self> {
        let indexed_algebraic = matches!(value_type, ProgramType::Parameter(ty)
            if indexed_local(&pointer.base)
                && matches!(pointer.offset.view(), OffsetView::Constant(_))
                && !ty.has_abstract_size());
        if let Some(category) = super::PointerLoadCategory::of_type(value_type) {
            return self.indexed_pointer_version(pointer, Some(category));
        }
        if value_type == ProgramType::Bool || value_type.is_pointer() || indexed_algebraic {
            return self.indexed_version(pointer, value_type.byte_width(), |store| {
                matches!(store, MemoryDerivation::Store { value, .. } if value.program_type() == value_type)
            });
        }
        self.indexed_integer_version(pointer, LoadKind::of_type(value_type)?)
    }

    /// The version a pointer load of `category` names at this point when a
    /// recorded store wrote exactly its eight-byte cell. A load's identity is
    /// its version point and cell, not the pointee type it decodes at
    /// (`design/loads.md`, "Pointers"): a store of a pointer of the same
    /// category answers it at any pointee type, while a store of the other
    /// category does not. A partial or overlapping store still ends the
    /// version by `indexed_version`'s extent check.
    ///
    /// With no category the question is about the cell's bytes, not a
    /// decoding of them: a store of a pointer of either category answers.
    pub(crate) fn indexed_pointer_version(
        &self,
        pointer: &Address,
        category: Option<super::PointerLoadCategory>,
    ) -> Option<Self> {
        self.indexed_version(pointer, super::C_POINTER_BYTE_WIDTH, |store| {
            matches!(store, MemoryDerivation::Store { value, .. }
                if super::PointerLoadCategory::of_type(value.program_type())
                    .is_some_and(|stored| category.is_none_or(|category| stored == category)))
        })
    }

    /// The version a slice load names at this point when a recorded store
    /// wrote a slice to exactly its 16-byte cell
    /// (`design/rust-slice-values.md`, step 2b-ii-b). A store into either
    /// word ends the version by `indexed_version`'s extent check.
    pub(crate) fn indexed_slice_version(&self, pointer: &Address) -> Option<Self> {
        self.indexed_version(pointer, super::WIDE_POINTER_BYTE_WIDTH, |store| {
            matches!(store, MemoryDerivation::Store { value, .. }
                if value.program_type().is_slice_pointer())
        })
    }

    pub(super) fn abstract_local_version(
        &self,
        pointer: &Address,
        parameter: super::TypeParameterName,
    ) -> Option<Self> {
        if !indexed_local(&pointer.base)
            || !matches!(pointer.offset.view(), OffsetView::Constant(0))
        {
            return None;
        }
        self.indexed_version(pointer, super::ABSTRACT_VALUE_WIDTH, |store| {
            matches!(store, MemoryDerivation::Store { value, .. }
                if value.program_type() == ProgramType::Parameter(parameter))
        })
    }

    fn indexed_version(
        &self,
        pointer: &Address,
        bytes: u32,
        matches_source: impl FnOnce(&MemoryDerivation) -> bool,
    ) -> Option<Self> {
        if pointer.base.is_static_storage_block() {
            return self.indexed_whole_static_store(pointer, bytes, matches_source);
        }
        let bucket = read_bucket(&pointer.base)?;
        let node = self.path.node()?;
        if !self.path.matches_indexed_view(&self.seen_memory()) {
            return None;
        }
        let (anchor, start) = read_displacement(&pointer.offset)?;
        let end = start.checked_add(i64::from(bytes))?;
        let block = node.point_read_index.blocks.get(bucket)?;
        if block.origin != read_origin(pointer, anchor) {
            return None;
        }
        let write = block.cells.get(&start)?;
        if write.end != end || !matches_source(&write.source) {
            return None;
        }
        let version = session_nodes::node(write.version)?;
        let read = if matches!(
            write.source.as_ref(),
            MemoryDerivation::ObjectInitializationRecorded {
                call_output: Some(_),
                ..
            }
        ) {
            ReadSelection::CallOutput
        } else {
            ReadSelection::IndexedWrite(write.step)
        };
        Some(Self::of_node(&version, read))
    }

    /// A whole-object scalar can use the block's recorded version directly.
    /// Select one store from the sealed point, without searching older effects.
    fn indexed_whole_static_store(
        &self,
        pointer: &Address,
        bytes: u32,
        matches_source: impl FnOnce(&MemoryDerivation) -> bool,
    ) -> Option<Self> {
        if !matches!(pointer.offset.view(), OffsetView::Constant(0))
            || self
                .seen_memory()
                .memory()
                .block_size(&pointer.base)?
                .as_const()?
                != bytes
        {
            return None;
        }
        let mut version = self.indexed_block_array_version(&pointer.base)?;
        let version_node = version.path.node()?;
        let source = &version_node.steps.as_ref()?.step;
        let MemoryDerivation::Store {
            pointer: written,
            value,
            ..
        } = source.as_ref()
        else {
            return None;
        };
        if written != pointer || value.byte_width() != bytes || !matches_source(source) {
            return None;
        }
        version.read = ReadSelection::IndexedWrite(0);
        Some(version)
    }

    /// The pointer this indexed read's defining store wrote to exactly `cell`.
    pub(crate) fn indexed_pointer_store(&self, cell: &Address) -> Option<crate::kernel::Pointer> {
        match self.indexed_write()?.as_ref() {
            MemoryDerivation::Store { pointer, value, .. } if pointer == cell => {
                match value.native() {
                    ProgramValue::Pointer(stored) => Some(stored.clone()),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// The recorded value of this indexed read's defining store.
    pub(in crate::kernel) fn indexed_integer_store_value(&self) -> Option<StoredMemoryValue> {
        let write = self.indexed_write()?;
        integer_store_value(&write).cloned()
    }

    /// A detached observation can name the same store as an indexed read
    /// when it retains that store's exact snapshot and cell.
    pub(in crate::kernel) fn names_detached_store_read(
        &self,
        detached: &Self,
        address: &Address,
        kind: LoadKind,
    ) -> bool {
        crate::instrumentation::record_deterministic_work(1);
        detached.id().is_none()
            && detached.seen_memory_arena_id() == self.seen_memory_arena_id()
            && self.indexed_write().is_some_and(|write| {
                matches!(write.as_ref(), MemoryDerivation::Store { pointer, .. } if pointer == address)
                    && integer_store_kind(&write) == Some(kind)
            })
    }

    pub(in crate::kernel) fn indexed_stored_value(&self) -> Option<StoredMemoryValue> {
        let write = self.indexed_write()?;
        let MemoryDerivation::Store { value, .. } = write.as_ref() else {
            return None;
        };
        Some(value.clone())
    }

    pub(in crate::kernel) fn indexed_stored_value_for_cell(
        &self,
        cell: &Address,
    ) -> Option<StoredMemoryValue> {
        let write = self.indexed_write()?;
        let MemoryDerivation::Store { pointer, value, .. } = write.as_ref() else {
            return None;
        };
        (pointer == cell).then(|| value.clone())
    }

    /// The write that selected this indexed read: the step at the tag's
    /// position in the version point's own step log.
    fn indexed_write(&self) -> Option<Arc<MemoryDerivation>> {
        let ReadSelection::IndexedWrite(position) = self.read else {
            return None;
        };
        if !self.path.matches_indexed_view(&self.seen_memory()) {
            return None;
        }
        let node = self.path.node()?;
        let mut log = node.steps.as_deref()?;
        for _ in 0..position {
            crate::instrumentation::record_deterministic_work(1);
            log = log.previous.as_deref()?;
        }
        Some(log.step.clone())
    }

    /// The identities of the points this one was reached from.
    #[cfg_attr(not(test), allow(dead_code))]
    pub(crate) fn predecessor_ids(&self) -> Vec<ProgramPointId> {
        self.path.predecessor_ids()
    }

    /// True when this point is later in the recorded history than `other`.
    /// SymbolicMemory state ids strictly increase along derivation edges, so comparing
    /// them orders two points of one arena without walking.
    pub(crate) fn is_later_than(&self, other: &Self) -> bool {
        let (arena, id) = self.seen_memory_arena_id();
        let (other_arena, other_id) = other.seen_memory_arena_id();
        arena == other_arena && id > other_id
    }
}

#[cfg(test)]
mod tests {
    use super::super::*;
    use super::PathLink;

    fn memory_holding(value: u32) -> SymbolicMemory {
        let block: AddressBase = "local:slot".into();
        let slot = Address::new(block.clone(), AddressOffset::constant(0));
        SymbolicMemory::new()
            .with_block(block, 4)
            .store(slot, crate::kernel::test_terms::int32_literal_value(value))
    }

    fn slot() -> Address {
        Address::new("local:slot".into(), AddressOffset::constant(0))
    }

    fn stored(state: &ExecutionState, value: u32) -> ExecutionState {
        let memory = state.memory().clone().store(
            slot(),
            crate::kernel::test_terms::int32_literal_value(value),
        );
        state.clone().with_memory(memory)
    }

    /// A point at the state its node recorded holds no memory of its own,
    /// in a read term too: its memory is read through the node.
    #[test]
    fn a_point_at_its_recorded_state_holds_no_memory() {
        let _session = crate::kernel::VerificationSession::enter();
        let start =
            ExecutionState::new().with_memory(SymbolicMemory::new().with_block("local:slot", 4));
        let written = stored(&start, 7);
        let point = written.program_point();
        assert!(point.is_point_only());
        assert_eq!(
            &point.seen_memory(),
            &intern_memory(written.memory().clone())
        );
        let OldMachineTerm::MemoryLoad(read_point, _, _) =
            OldMachineTerm::read_named(point.clone().for_exact_read(), slot(), LoadKind::Int32)
        else {
            panic!("a read term");
        };
        assert!(read_point.point().is_point_only());
    }

    /// A read term's interned key outlives the session, and the thread,
    /// whose node table holds its point's node: the kernel term interner is
    /// process-global and keeps a dead term's key until its cleanup reaches
    /// it. Comparing a key with an equal fingerprint after that session
    /// ended, or on another thread, must not need the node: the key comes
    /// from the point alone ([`PointMemory::OfPoint`]).
    #[test]
    fn an_interned_read_compares_after_its_session_ends() {
        let import = |read: &OldMachineTerm| {
            KernelTermImport::default().machine(MachineIntegerType::Int32, read)
        };
        let (read, interned) = {
            let _session = crate::kernel::VerificationSession::enter();
            let start = ExecutionState::new()
                .with_memory(SymbolicMemory::new().with_block("local:slot", 4));
            let point = stored(&start, 7).program_point().for_exact_read();
            assert!(point.is_point_only());
            let read = OldMachineTerm::read_named(point, slot(), LoadKind::Int32);
            let interned = import(&read);
            (read, interned)
        };

        let _session = crate::kernel::VerificationSession::enter();
        assert_eq!(super::session_nodes::len(), 0);
        assert_eq!(import(&read), interned);

        let elsewhere = std::thread::scope(|scope| scope.spawn(|| import(&read)).join());
        assert_eq!(
            elsewhere.expect("another thread compares the key"),
            interned
        );
    }

    /// A pointer loaded in a later session is that session's address, even
    /// while an earlier session's address for the same point sequence and
    /// cell is alive. Both loads hash alike, since a point hashes by its
    /// sequence alone, but they name points of different sessions; when they
    /// compared equal, the process-wide term interner handed the later
    /// session the earlier term, whose point is in no table the later session
    /// holds.
    #[test]
    fn a_later_sessions_loaded_pointer_is_not_an_earlier_sessions() {
        let loaded = || {
            let start = ExecutionState::new()
                .with_memory(SymbolicMemory::new().with_block("local:slot", 4));
            let point = stored(&start, 7).program_point().for_exact_read();
            Load::at(point, &slot())
        };
        let earlier = {
            let _session = crate::kernel::VerificationSession::enter();
            loaded()
        };

        let _session = crate::kernel::VerificationSession::enter();
        let later = loaded();
        assert_eq!(later.id(), earlier.id(), "both sessions fill one slot");
        assert_ne!(
            later.address(),
            earlier.address(),
            "a later session's loaded pointer is an earlier session's address"
        );
        assert_eq!(Load::at(later.point().clone(), &slot()), later);
    }

    /// A point's `Debug` names the point, not the path behind it: formatting
    /// a point after many joins stays as short as formatting the first one.
    /// A derived `Debug` walked every predecessor and memory, unshared, and
    /// one fact's rendering grew to 9 GB in `examples/string-get-size`.
    #[test]
    fn a_points_debug_is_bounded_by_the_point_not_its_path() {
        let start = ExecutionState::default().with_memory(memory_holding(0));
        let first = format!("{:?}", start.program_point()).len();
        let mut state = start;
        for value in 1..=64 {
            let left = stored(&state, value);
            let right = stored(&state, value + 1000);
            let mut joined = left.clone();
            joined.join_program_points(&left, &right, state.path_link());
            state = joined;
        }
        let debug = format!("{:?}", state.program_point());
        assert!(
            debug.len() <= first + 64,
            "{} bytes after 64 joins, {first} at the start: {debug}",
            debug.len()
        );
        let link = format!("{:?}", state.path_link());
        assert!(link.len() < 256, "{link}");
    }

    /// Two paths store different values and then the same one, so they end
    /// in one interned memory, whose arena history is the first path's. Each
    /// final point still holds the store its own path made, from its own
    /// predecessor's memory.
    #[test]
    fn each_point_holds_the_steps_its_own_path_took() {
        let start = ExecutionState::default().with_memory(memory_holding(0));
        let left_mid = stored(&start, 1);
        let right_mid = stored(&start, 2);
        let left = stored(&left_mid, 3);
        let right = stored(&right_mid, 3);
        assert_eq!(
            left.program_point().seen_memory(),
            right.program_point().seen_memory()
        );
        assert_ne!(left.program_point(), right.program_point());

        let base_of_only_step = |state: &ExecutionState| {
            let steps = state.path_link().steps().expect("a store is a step");
            let mut steps = steps.newest_first();
            let (step, produced) = steps.next().unwrap();
            assert!(steps.next().is_none());
            assert_eq!(produced, &state.program_point().seen_memory());
            step.base().clone()
        };
        assert_eq!(
            base_of_only_step(&left),
            left_mid.program_point().seen_memory()
        );
        assert_eq!(
            base_of_only_step(&right),
            right_mid.program_point().seen_memory()
        );
        assert!(left.memory().pending_steps.is_none());
    }

    /// A call whose argument evaluation only observes cells reaches its
    /// effect point straight from the point before the arguments, whether
    /// the observations completed on their own or were staged into the
    /// call's region: an observation is no point of its own.
    #[test]
    fn observing_call_arguments_reach_the_call_from_the_point_before_them() {
        let _session = crate::kernel::VerificationSession::enter();
        let cell = Address::new(AddressBase::ExternalArgument, AddressOffset::constant(8));
        let observe = |state: &ExecutionState| {
            state.memory().clone().materialize_named_cell(
                cell.clone(),
                crate::kernel::test_terms::int32_literal_value(3),
            )
        };
        let before = ExecutionState::default().with_memory(memory_holding(0));
        let point = before.program_point_id().expect("a store reaches a point");

        let observed = before.clone().with_memory(observe(&before));
        assert_eq!(observed.program_point_id(), Some(point));
        let mut call = observed.clone();
        call.complete_staged_memory_as_call_effect();
        assert_eq!(call.program_point().predecessor_ids(), vec![point]);

        let mut staged = before.clone();
        staged.stage_memory(observe(&before));
        staged.complete_staged_memory_as_call_effect();
        assert_eq!(staged.program_point().predecessor_ids(), vec![point]);

        // A proof-only view names the cell at the current point; the region
        // that completes after it, with nothing staged, stays there too.
        let mut viewed = before
            .clone()
            .with_materialized_memory_at_current_point(observe(&before));
        viewed.complete_staged_memory();
        assert_eq!(viewed.program_point_id(), Some(point));
        viewed.complete_staged_memory_as_call_effect();
        assert_eq!(viewed.program_point().predecessor_ids(), vec![point]);
    }

    /// A state set up by steps before its first point begins at the memory
    /// those steps started from, so a walk back can cross them.
    #[test]
    fn a_path_begins_before_its_first_steps() {
        let state = ExecutionState::default().with_memory(memory_holding(0));
        let point = state.program_point();
        let [start] = &*point.path_link().predecessors() else {
            panic!("the first point follows the path's start");
        };
        assert!(start.predecessors().is_empty());
        assert_eq!(start.memory(), Some(intern_memory(SymbolicMemory::new())));
    }

    /// A point that starts a path has an identity even when no step reached
    /// its memory.
    #[test]
    fn a_starting_point_has_a_place_on_a_path() {
        let point = ProgramPoint::starting_at(&SymbolicMemory::new());
        assert!(point.id().is_some());
        assert!(
            ProgramPoint::detached(&crate::kernel::intern_memory(SymbolicMemory::new()))
                .id()
                .is_none()
        );
    }

    /// A join records where its arms split.
    #[test]
    fn a_join_records_where_its_arms_split() {
        let start = ExecutionState::default().with_memory(memory_holding(0));
        let left = stored(&start, 1);
        let right = stored(&start, 1);
        let mut joined = left.clone();
        joined.join_program_points(&left, &right, start.path_link());
        assert_eq!(
            joined.path_link().split().and_then(|split| split.id()),
            start.program_point().id()
        );
    }

    /// A value of an abstract type is `sizeof(T)` bytes, a width Click does
    /// not know. Its read is named after the last change to its object, so a
    /// store to another object leaves it one read, and a store into its own
    /// object starts a new one.
    #[test]
    fn an_abstract_value_read_is_named_by_its_object() {
        let _session = crate::kernel::VerificationSession::enter();
        let parameter = TypeParameterName::of(&AlgebraicType::parameter("T".into()));
        assert!(parameter.has_abstract_size());
        let extent = AccessExtent::Object(parameter);
        let value = Address::new("local:value".into(), AddressOffset::constant(0));
        let start = ExecutionState::new().with_memory(
            SymbolicMemory::new()
                .with_block("local:slot", 4)
                .with_block("local:value", 8),
        );
        let written = start.clone().with_memory(start.memory().clone().store(
            value.clone(),
            crate::kernel::test_terms::int32_literal_value(1),
        ));
        let named = |state: &ExecutionState| {
            state
                .program_point()
                .unchanged_since_extent(&value, extent)
                .expect("an indexed object")
                .id()
        };
        let elsewhere = stored(&written, 7);
        assert_ne!(elsewhere.program_point_id(), written.program_point_id());
        assert_eq!(named(&elsewhere), named(&written));
        let own = elsewhere
            .clone()
            .with_memory(elsewhere.memory().clone().store(
                value.clone(),
                crate::kernel::test_terms::int32_literal_value(2),
            ));
        assert_ne!(named(&own), named(&written));
    }

    #[test]
    fn a_single_loop_exit_keeps_the_caller_array_read_version() {
        let _session = crate::kernel::VerificationSession::enter();
        let entry = ExecutionState::new().begin_function_entry_memory();
        let block = AddressBase::ExternalArgument;
        let cell = Address::new(block.clone(), AddressOffset::constant(0));
        let effect = entry.clone().with_memory(
            entry
                .memory()
                .clone()
                .store(cell, crate::kernel::test_terms::int32_literal_value(7)),
        );
        let mut joined = effect.clone();
        joined.join_loop_exit_program_points(&[&effect]);
        assert_ne!(joined.program_point_id(), effect.program_point_id());
        let selected = joined
            .program_point()
            .indexed_array_version(&block)
            .expect("the join keeps the caller array version");
        assert_eq!(selected.read_version_id(), effect.program_point_id());
    }

    #[test]
    fn an_entry_read_names_its_point_without_a_store_receipt() {
        let _session = crate::kernel::VerificationSession::enter();
        let entry = ExecutionState::new().begin_function_entry_memory();
        let other_entry = ExecutionState::new().begin_function_entry_memory();
        let pointer = Address::new(AddressBase::ExternalArgument, AddressOffset::constant(0));
        let select = |state: &ExecutionState| {
            state
                .program_point()
                .ordinary_typed_version(&pointer, ProgramType::Int32)
        };
        let version = select(&entry).expect("an ordinary entry version");
        assert_eq!(version.read_version_id(), entry.program_point().id());
        assert!(version.indexed_integer_store_value().is_none());
        let pointer_entry = entry
            .program_point()
            .ordinary_typed_version(&pointer, ProgramType::Int32Pointer)
            .expect("an ordinary entry pointer version");
        assert_eq!(pointer_entry, version);
        assert!(pointer_entry.indexed_stored_value().is_none());
        assert_ne!(select(&other_entry).unwrap(), version);

        let declared = entry
            .clone()
            .with_memory(entry.memory().clone().with_block("local:slot", 4));
        let after_local_store = stored(&declared, 3);
        assert_eq!(select(&after_local_store), Some(version.clone()));
        let exact = after_local_store.program_point().for_exact_read();
        assert!(exact.is_exact_read());
        assert_ne!(exact, version);

        let overwritten =
            after_local_store
                .clone()
                .with_memory(after_local_store.memory().clone().store(
                    pointer.clone(),
                    crate::kernel::test_terms::int32_literal_value(7),
                ));
        let new_version = select(&overwritten).expect("the defining store is indexed");
        assert_ne!(new_version, version);
        assert!(
            new_version
                .indexed_integer_store_value()
                .unwrap()
                .value()
                .matches_written_integer(&OldMachineTerm::constant(7))
        );
        let detached = ProgramPoint::detached(&new_version.seen_memory());
        assert!(new_version.names_detached_store_read(&detached, &pointer, LoadKind::Int32));
        assert!(!new_version.names_detached_store_read(&detached, &pointer, LoadKind::UInt32));
        assert!(!new_version.names_detached_store_read(
            &ProgramPoint::at(&version.seen_memory()),
            &pointer,
            LoadKind::Int32,
        ));
    }

    #[test]
    fn int32_through_an_entry_pointer_keeps_entry_after_a_local_store() {
        let _session = crate::kernel::VerificationSession::enter();
        let entry = ExecutionState::new().begin_function_entry_memory();
        let pointer_slot = Address::new(AddressBase::ExternalArgument, AddressOffset::constant(0));
        let pointer = Pointer::from_point_read(
            entry.program_point().for_exact_read(),
            ProgramType::Int32Pointer,
            &pointer_slot,
        );
        assert!(matches!(pointer.address().base, AddressBase::Load(_)));
        let declared = entry
            .clone()
            .with_memory(entry.memory().clone().with_block(slot().base.clone(), 4));
        let after_local_store = stored(&declared, 3);
        let select = |state: &ExecutionState| {
            state
                .program_point()
                .ordinary_typed_version(pointer.address(), ProgramType::Int32)
                .and_then(|version| version.read_version_id())
        };
        assert_eq!(select(&after_local_store), entry.program_point().id());

        let after_external_store =
            after_local_store
                .clone()
                .with_memory(after_local_store.memory().clone().store(
                    pointer_slot,
                    crate::kernel::test_terms::int32_literal_value(7),
                ));
        assert_eq!(select(&after_external_store), None);
    }

    #[test]
    fn caller_read_versions_survive_both_outcomes_of_fresh_allocation() {
        let _session = crate::kernel::VerificationSession::enter();
        let entry = ExecutionState::new().begin_function_entry_memory();
        let caller_cell = Address::new(AddressBase::ExternalArgument, AddressOffset::constant(0));
        let loaded = Pointer::from_point_read(
            entry.program_point().for_exact_read(),
            ProgramType::UInt64Pointer,
            &caller_cell.offset_by_bytes(8),
        );
        let allocation = Address::symbolic(Variable(38_132));
        let pending =
            entry
                .clone()
                .with_memory(entry.memory().clone().with_pending_heap_allocation(
                    allocation.clone(),
                    AllocationSize::int32(16),
                    false,
                ));
        let assert_entry = |state: &ExecutionState| {
            for pointer in [&caller_cell, loaded.address()] {
                let version = state
                    .program_point()
                    .entry_cell_version(pointer, ProgramType::UInt64);
                assert_eq!(
                    version.as_ref().and_then(ProgramPoint::read_version_id),
                    entry.program_point().id(),
                );
            }
        };
        assert_entry(&pending);
        for succeeds in [false, true] {
            let (memory, _, _) = pending
                .memory()
                .clone()
                .resolve_pending_heap_allocation(&allocation, succeeds)
                .expect("resolve the pending allocation");
            assert_entry(&pending.clone().with_memory(memory));
        }
    }

    #[test]
    fn a_join_retains_the_common_external_entry() {
        let _session = crate::kernel::VerificationSession::enter();
        let entry = ExecutionState::new().begin_function_entry_memory();
        let declared = entry
            .clone()
            .with_memory(entry.memory().clone().with_block(slot().base.clone(), 4));
        let first = stored(&declared, 1);
        let second = stored(&declared, 2);
        let pointer = Address::new(AddressBase::ExternalArgument, AddressOffset::constant(4));
        let join = |left: &ExecutionState, right: &ExecutionState| {
            let mut joined = left.clone();
            joined.join_program_points(left, right, declared.path_link());
            joined.program_point()
        };
        let entry_id = entry.program_point().id();
        assert_eq!(
            join(&first, &second)
                .entry_integer_version(&pointer, LoadKind::Int32)
                .and_then(|point| point.read_version_id()),
            entry_id,
        );

        let changed = second.clone().with_memory(second.memory().clone().store(
            pointer.clone(),
            crate::kernel::test_terms::int32_literal_value(3),
        ));
        assert!(
            join(&first, &changed)
                .entry_integer_version(&pointer, LoadKind::Int32)
                .is_none()
        );
    }

    #[test]
    fn a_join_keeps_shared_array_versions_and_renames_changed_blocks() {
        let _session = crate::kernel::VerificationSession::enter();
        let static_cell = SymbolicMemory::global_pointer("static_array");
        let local_array = SymbolicMemory::local_pointer("local_array");
        let other = slot();
        let entry = ExecutionState::new().begin_function_entry_memory();
        let entry_id = entry.observation_point_id();
        let write = |state: &ExecutionState, address: &Address, bits| {
            state.clone().with_memory(state.memory().clone().store(
                address.clone(),
                crate::kernel::test_terms::int32_literal_value(bits),
            ))
        };
        let version = |point: &ProgramPoint, address: &Address| {
            point
                .indexed_array_version(&address.base)
                .and_then(|point| point.read_version_id())
        };
        let mut work = Vec::new();
        for count in [4, 16, 64, 256] {
            let mut before = entry.clone().with_memory(
                entry
                    .memory()
                    .clone()
                    .with_block(other.base.clone(), 4)
                    .with_block(local_array.base.clone(), 4),
            );
            for index in 0..count {
                let local = SymbolicMemory::local_pointer(format!("unrelated_{index}"));
                before = before
                    .clone()
                    .with_memory(before.memory().clone().with_block(local.base.clone(), 4));
            }
            let before = write(&before, &local_array, 7);
            let left = write(&before, &other, 1);
            let right = write(&before, &other, 2);
            let join = |left: &ExecutionState, right: &ExecutionState| {
                let mut result = left.clone();
                result.join_program_points(left, right, before.path_link());
                result.program_point()
            };
            let (joined, cost) =
                crate::instrumentation::measure_deterministic_work(|| join(&left, &right));
            assert_eq!(version(&joined, &static_cell), entry_id);
            assert_eq!(
                version(&joined, &local_array),
                before.observation_point_id(),
            );
            assert_eq!(version(&joined, &other), joined.id());
            work.push(cost);

            let changed = write(&right, &static_cell, 7);
            let joined = join(&left, &changed);
            assert_eq!(version(&joined, &static_cell), joined.id());

            let unclassified = write(&right, &Address::symbolic(Variable(1_037_601)), 7);
            assert!(version(&join(&left, &unclassified), &static_cell).is_none());
        }
        assert!(work.iter().all(|&cost| cost <= work[0] + 64), "{work:?}");
    }

    #[test]
    fn fixed_offset_versions_match_the_path_and_stop_at_overlaps_or_log_gaps() {
        let _session = crate::kernel::VerificationSession::enter();
        let left = slot();
        let right = left.offset_by_bytes(4);
        let start = ExecutionState::new()
            .with_memory(SymbolicMemory::new().with_block(left.base.clone(), 8));
        let store_word = |state: &ExecutionState, address: Address, bits| {
            state.clone().with_memory(state.memory().clone().store(
                address,
                crate::kernel::test_terms::int32_literal_value(bits),
            ))
        };
        let written = store_word(&start, right.clone(), 7);
        let sibling = store_word(&written, left.clone(), 1);
        let version = |state: &ExecutionState| {
            state
                .program_point()
                .indexed_integer_version(&right, LoadKind::Int32)
                .and_then(|point| point.read_version_id())
        };
        let walked = crate::kernel::resource_tracker::cell_version_on_path(
            sibling.path_link(),
            &right,
            4.into(),
        );
        assert_eq!(
            walked.and_then(|point| point.id()),
            written.program_point_id()
        );
        assert_eq!(version(&sibling), written.program_point_id());

        let overlapping = store_word(&sibling, left.offset_by_bytes(2), 0);
        assert_eq!(version(&overlapping), None);
        let byte = ProgramValue::UInt8(crate::kernel::RetainedUInt8::from_written_word(
            OldMachineTerm::narrow_constant(MachineIntegerType::UInt8, 0),
        ));
        let middle_byte = sibling.clone().with_memory(
            sibling
                .memory()
                .clone()
                .store(right.offset_by_bytes(1), byte),
        );
        assert_eq!(version(&middle_byte), None);
        assert_eq!(version(&sibling), written.program_point_id());

        let replacement = sibling.memory().clone().store(
            right.clone(),
            crate::kernel::test_terms::int32_literal_value(9),
        );
        let unlogged = sibling
            .clone()
            .with_materialized_memory_at_current_point(replacement);
        assert_eq!(unlogged.program_point_id(), sibling.program_point_id());
        assert_eq!(version(&unlogged), None);
        assert_eq!(version(&store_word(&unlogged, left, 2)), None);
    }

    #[test]
    fn a_join_keeps_the_shared_store_and_declines_a_same_value_rewrite() {
        let _session = crate::kernel::VerificationSession::enter();
        let slot = slot();
        let other = slot.offset_by_bytes(4);
        let start = ExecutionState::new()
            .with_memory(SymbolicMemory::new().with_block(slot.base.clone(), 8));
        let split = stored(&start, 7);
        let write_sibling = |value| {
            split.clone().with_memory(split.memory().clone().store(
                other.clone(),
                crate::kernel::test_terms::int32_literal_value(value),
            ))
        };
        let left = write_sibling(2);
        let right = write_sibling(3);
        let mut joined = left.clone();
        joined.join_program_points(&left, &right, split.path_link());
        let version = |state: &ExecutionState, pointer: &Address| {
            state
                .program_point()
                .indexed_integer_version(pointer, LoadKind::Int32)
                .and_then(|point| point.read_version_id())
        };
        assert_eq!(version(&joined, &slot), split.program_point_id());
        let walked = crate::kernel::resource_tracker::cell_version_on_path(
            joined.path_link(),
            &slot,
            4.into(),
        );
        assert_eq!(
            walked.and_then(|point| point.id()),
            split.program_point_id()
        );
        assert_eq!(version(&joined, &other), None);

        let rewritten = stored(&left, 7);
        assert_eq!(rewritten.memory(), left.memory());
        joined.join_program_points(&left, &rewritten, split.path_link());
        assert_eq!(version(&joined, &slot), None);
    }

    #[test]
    fn checked_call_and_loop_footprints_keep_the_other_object_version() {
        let _session = crate::kernel::VerificationSession::enter();
        let slot = slot();
        let other = Address::new("local:other".into(), AddressOffset::constant(0));
        let start = ExecutionState::new().with_memory(
            SymbolicMemory::new()
                .with_block(slot.base.clone(), 4)
                .with_block(other.base.clone(), 4),
        );
        let written = stored(&start, 7);
        let written = written.clone().with_memory(written.memory().clone().store(
            other.clone(),
            crate::kernel::test_terms::int32_literal_value(2),
        ));
        let version = |state: &ExecutionState, pointer: &Address| {
            state
                .program_point()
                .indexed_integer_version(pointer, LoadKind::Int32)
                .and_then(|point| point.read_version_id())
        };
        let expected = version(&written, &slot);
        assert!(expected.is_some());
        let range = MemoryRange::new(other.clone(), 0.into(), 1.into());
        let called =
            written
                .clone()
                .with_memory(written.memory().clone().with_storage_memory_havoc(
                    Variable(38_131),
                    std::slice::from_ref(&range),
                    &PureFactContext::new(),
                ));
        assert_eq!(version(&called, &slot), expected);
        assert_eq!(version(&called, &other), None);
        let unknown =
            called
                .clone()
                .with_memory(called.memory().clone().with_storage_memory_havoc(
                    Variable(38_132),
                    &[MemoryRange::unnamed_footprint()],
                    &PureFactContext::new(),
                ));
        assert_eq!(version(&unknown, &slot), None);

        let mut head = written.clone();
        head.replace_loop_head_local_cell(
            other.clone(),
            crate::kernel::test_terms::int32_literal_value(3),
        );
        let memory = head
            .memory()
            .clone()
            .with_loop_memory_havoc_preserving_borrows(
                Variable(38_133),
                &std::collections::BTreeSet::new(),
                Some(&[range]),
                None,
            );
        head.set_loop_head_memory(memory);
        assert_ne!(head.program_point_id(), written.program_point_id());
        assert_eq!(version(&head, &slot), expected);
        assert_eq!(version(&head, &other), None);
        let mut exit = head.clone();
        exit.join_loop_exit_program_points(&[&head]);
        assert_ne!(exit.program_point_id(), head.program_point_id());
        assert_eq!(version(&exit, &slot), expected);
        let rewritten = stored(&head, 7);
        exit.join_loop_exit_program_points(&[&head, &rewritten]);
        assert_eq!(version(&exit, &slot), None);
    }

    /// Seeding a run from another state, as a by-value aggregate argument's
    /// copy does, is a write that changes only the run's object. (Seeding
    /// from the state itself names cells it holds: no point, see
    /// `observations_fold_into_the_point_they_observe`.)
    #[test]
    fn a_seeded_copy_keeps_the_source_object_version() {
        let _session = crate::kernel::VerificationSession::enter();
        let slot = slot();
        let copy = Address::new("local:copy".into(), AddressOffset::constant(0));
        let start = ExecutionState::new().with_memory(
            SymbolicMemory::new()
                .with_block(slot.base.clone(), 4)
                .with_block(copy.base.clone(), 4),
        );
        let written = stored(&start, 7);
        let version = |state: &ExecutionState, pointer: &Address| {
            state
                .program_point()
                .unchanged_since(pointer, 4)
                .map(|point| point.id())
        };
        let expected = version(&written, &slot);
        assert!(expected.is_some());
        let memory = written.memory().clone().with_seeded_cells_at(
            copy.clone(),
            4,
            ProgramType::Int32,
            0,
            1,
            start.program_point(),
        );
        let seeded = written.clone().with_memory(memory);
        assert_ne!(seeded.program_point_id(), written.program_point_id());
        assert_eq!(version(&seeded, &slot), expected);
        assert_ne!(version(&seeded, &copy), version(&written, &copy));
    }

    #[test]
    fn an_overlapping_write_or_a_log_gap_ends_the_earlier_batch_version() {
        let _session = crate::kernel::VerificationSession::enter();
        let first = slot();
        let second = first.offset_by_bytes(4);
        let start = ExecutionState::new()
            .with_memory(SymbolicMemory::new().with_block(first.base.clone(), 8));
        let store = |place, value| (place, crate::kernel::test_terms::int32_literal_value(value));
        let (address, value) = store(first.clone(), 7);
        let initial = start.memory().clone().store(address, value);
        let (address, value) = store(second.clone(), 8);
        let batch = initial.clone().store(address, value);
        let kind = LoadKind::Int32;
        let version = |state: &ExecutionState, place: &Address| {
            state.program_point().indexed_integer_version(place, kind)
        };
        let overlap = start.clone().with_memory(batch.store(
            first.offset_by_bytes(2),
            ProgramValue::UInt8(crate::kernel::RetainedUInt8::from_written_word(
                OldMachineTerm::narrow_constant(MachineIntegerType::UInt8, 0),
            )),
        ));
        assert!(version(&overlap, &first).is_none());
        assert!(
            version(&overlap, &second)
                .unwrap()
                .indexed_integer_store_value()
                .unwrap()
                .value()
                .matches_written_integer(&OldMachineTerm::constant(8))
        );

        let gap = initial.with_uninitialized_object(Address::symbolic(Variable(38_130)), 4);
        let (address, value) = store(second, 9);
        let detached = start.with_memory(gap.store(address, value));
        assert!(version(&detached, &first).is_none());
    }

    #[test]
    fn each_write_of_a_batch_names_its_own_store() {
        let _session = crate::kernel::VerificationSession::enter();
        let cells = [slot(), slot().offset_by_bytes(4), slot().offset_by_bytes(8)];
        let start = ExecutionState::new()
            .with_memory(SymbolicMemory::new().with_block(cells[0].base.clone(), 12));
        let mut memory = start.memory().clone();
        for (value, cell) in (7..).zip(&cells) {
            memory = memory.store(
                cell.clone(),
                crate::kernel::test_terms::int32_literal_value(value),
            );
        }
        let batch = start.with_memory(memory);
        let point = batch.program_point();
        for (value, cell) in (7..).zip(&cells) {
            let version = point
                .indexed_integer_version(cell, LoadKind::Int32)
                .expect("each write of the batch is indexed");
            assert_eq!(version.read_version_id(), batch.program_point_id());
            assert!(
                version
                    .indexed_integer_store_value()
                    .unwrap()
                    .value()
                    .matches_written_integer(&OldMachineTerm::constant(value))
            );
            assert!(version.indexed_stored_value_for_cell(cell).is_some());
        }
    }

    #[test]
    fn indexed_uint64_store_keeps_the_held_read_across_registry_restore() {
        use crate::kernel::eval::{capture_load_variable_registry, restore_load_variable_registry};

        let _session = crate::kernel::VerificationSession::enter();
        let empty = capture_load_variable_registry();
        let destination = slot();
        let source = Address::symbolic(Variable(38_131));
        let kind = LoadKind::Bits64;
        let state = ExecutionState::new()
            .with_memory(SymbolicMemory::new().with_block(destination.base.clone(), 8))
            .begin_function_entry_memory();
        let selected = state.program_point().for_exact_read();
        let read = crate::kernel::eval::select_exact_scalar_cell(&selected, &source, kind, 8)
            .written_read(kind);
        let expected = read.identity();
        let word = crate::kernel::RetainedUInt64::from_read(read).unwrap();
        let exports = crate::kernel::KernelTermExport::machine_export_count();
        let next = state.clone().with_memory(
            state
                .memory()
                .clone()
                .store(destination.clone(), ProgramValue::UInt64(word)),
        );
        let version = next
            .program_point()
            .indexed_integer_version(&destination, kind)
            .unwrap();
        let registered = capture_load_variable_registry();

        restore_load_variable_registry(&empty);
        assert!(
            version
                .indexed_integer_store_value()
                .unwrap()
                .exact_written_read()
                .is_none()
        );
        assert!(
            next.memory()
                .changed_cell_integer_fingerprints(None)
                .is_empty()
        );
        restore_load_variable_registry(&registered);
        let stored = version.indexed_integer_store_value().unwrap();
        let (carrier, read) = stored.exact_written_read().unwrap();
        let (point, address, load_kind) = read.written_read_parts();
        assert_eq!(carrier, MachineIntegerType::UInt64);
        assert!(point.written_read_key() == selected.written_read_key());
        assert_eq!((address, load_kind), (&source, kind));
        assert_eq!(read.identity(), expected);
        assert_eq!(
            crate::kernel::load_term_access_width_at(point, address, kind),
            8
        );
        assert_eq!(
            next.memory().changed_cell_integer_fingerprints(None),
            [crate::kernel::held_read_fingerprint()]
        );
        assert_eq!(
            crate::kernel::KernelTermExport::machine_export_count(),
            exports
        );
    }

    #[test]
    fn named_cell_views_retain_logged_versions_without_reading_their_suffix() {
        let _session = crate::kernel::VerificationSession::enter();
        let start =
            ExecutionState::new().with_memory(SymbolicMemory::new().with_block("local:slot", 4));
        let written = stored(&start, 7);
        let version = |state: &ExecutionState| {
            state
                .program_point()
                .indexed_integer_version(&slot(), LoadKind::Int32)
                .and_then(|point| point.read_version_id())
        };
        let mut work = Vec::new();
        for count in [4, 64, 1024] {
            let mut memory = written.memory().clone();
            let external = Address::symbolic(Variable(38_127));
            for index in 0..count {
                memory = memory.materialize_named_cell(
                    external.offset_by_bytes(4 * index),
                    crate::kernel::test_terms::int32_literal_value(index),
                );
            }
            let (named, used) = crate::instrumentation::measure_deterministic_work(|| {
                written
                    .clone()
                    .with_materialized_memory_at_current_point(memory)
            });
            assert_eq!(named.program_point_id(), written.program_point_id());
            assert_eq!(version(&named), written.program_point_id());
            assert!(named.memory().pending_steps.is_none());
            work.push(used);
        }
        assert!(work.iter().all(|&used| used <= work[0] + 64), "{work:?}");

        // A replacement whose log performed a real store cannot carry the
        // old version even when it writes the same value to the same cell.
        let same_contents = written
            .memory()
            .clone()
            .store(slot(), crate::kernel::test_terms::int32_literal_value(7));
        assert_eq!(&same_contents, written.memory());
        let rejected = written
            .clone()
            .with_materialized_memory_at_current_point(same_contents.clone());
        assert_eq!(version(&rejected), None);
        let next = written
            .memory()
            .clone()
            .store(slot(), crate::kernel::test_terms::int32_literal_value(13));
        let indexed = written.clone().with_memory(next);
        assert_eq!(version(&indexed), indexed.program_point_id());
        let unlogged = written.clone().with_materialized_memory_at_current_point(
            same_contents.materialize_named_cell(
                Address::symbolic(Variable(38_129)),
                crate::kernel::test_terms::int32_literal_value(99),
            ),
        );
        assert_eq!(version(&unlogged), None);
    }

    #[test]
    fn entry_memory_views_share_one_root_before_the_first_execution_store() {
        let _session = crate::kernel::VerificationSession::enter();
        let entry = ExecutionState::new().begin_function_entry_memory();
        let root = entry.program_point_id().unwrap();
        let slot = slot();
        let declared = entry
            .clone()
            .with_function_entry_memory(entry.memory().clone().with_block(slot.base.clone(), 4));
        let initialized =
            declared
                .clone()
                .with_function_entry_memory(declared.memory().clone().store(
                    slot.clone(),
                    crate::kernel::test_terms::int32_literal_value(7),
                ));
        for view in [&declared, &initialized] {
            assert_eq!(view.observation_point_id(), Some(root));
            assert!(view.path_link().steps().is_none());
            assert!(view.path_link().predecessors().is_empty());
        }
        let executed = stored(&initialized, 9);
        assert_eq!(executed.path_link().predecessor_ids(), vec![root]);
        assert_ne!(executed.program_point_id(), Some(root));
        assert_eq!(
            executed
                .program_point()
                .indexed_integer_version(&slot, LoadKind::Int32)
                .and_then(|point| point.read_version_id()),
            executed.program_point_id(),
        );
    }

    /// The arena's stored instance carries no path's steps.
    #[test]
    fn the_arena_keeps_no_steps() {
        let start = ExecutionState::default().with_memory(memory_holding(0));
        let memory = start
            .memory()
            .clone()
            .store(slot(), crate::kernel::test_terms::int32_literal_value(5));
        assert!(memory.pending_steps.is_some());
        assert!(intern_memory_ref(&memory).memory().pending_steps.is_none());
    }

    /// A state with staged steps stands between points: asking it for its
    /// point is a defect in the region that staged them.
    #[test]
    #[should_panic(
        expected = "a state with staged steps is read before its atomic region completes"
    )]
    fn a_state_with_staged_steps_has_no_point() {
        let start = ExecutionState::default().with_memory(memory_holding(0));
        let mut staged = start.clone();
        staged.stage_memory(
            start
                .memory()
                .clone()
                .store(slot(), crate::kernel::test_terms::int32_literal_value(7)),
        );
        staged.program_point();
    }

    /// A state that takes another state's memory continues that state's
    /// path, through the steps that made the memory, not its own.
    #[test]
    fn taking_another_states_memory_continues_its_path() {
        let start = ExecutionState::default().with_memory(memory_holding(0));
        let elsewhere = stored(&start, 1);
        let taken = elsewhere
            .memory()
            .clone()
            .store(slot(), crate::kernel::test_terms::int32_literal_value(2));
        let mut here = start.clone();
        here.set_memory_continuing(&elsewhere, taken);
        assert_eq!(
            here.program_point().predecessor_ids(),
            vec![elsewhere.program_point().id().unwrap()]
        );
        assert!(here.path_link().steps().is_some());

        let mut same = start.clone();
        same.set_memory_of(&elsewhere);
        assert_eq!(same.program_point().id(), elsewhere.program_point().id());
    }

    /// A path is a chain of points; dropping a long one must not recurse
    /// once per link.
    #[test]
    fn a_long_path_drops_without_recursing_per_point() {
        let memory = intern_memory(SymbolicMemory::new());
        let mut point = PathLink::default();
        for _ in 0..200_000 {
            point = point.after(memory.clone(), None);
        }
        let _ = point;
    }

    /// Two paths that write different values and then the same one end in
    /// equal states, as two `return`s that each end their locals' lifetimes
    /// do. They are still two points, each reached from its own path.
    #[test]
    fn two_paths_to_equal_memory_reach_two_points() {
        let start = ExecutionState::default().with_memory(memory_holding(0));
        let left_mid = start.clone().with_memory(memory_holding(1));
        let right_mid = start.clone().with_memory(memory_holding(2));
        let left = left_mid.clone().with_memory(memory_holding(3));
        let right = right_mid.clone().with_memory(memory_holding(3));

        assert_eq!(left, right);
        // Equal memory, two places: points compare by where they are.
        assert_eq!(
            left.program_point().seen_memory(),
            right.program_point().seen_memory()
        );
        assert_ne!(left.program_point(), right.program_point());
        assert_ne!(left.program_point().id(), right.program_point().id());
        assert_eq!(
            left.program_point().predecessor_ids(),
            vec![left_mid.program_point().id().unwrap()]
        );
        assert_eq!(
            right.program_point().predecessor_ids(),
            vec![right_mid.program_point().id().unwrap()]
        );

        let mut joined = left.clone();
        joined.join_program_points(&left, &right, start.path_link());
        assert_eq!(
            joined.program_point().predecessor_ids(),
            vec![
                left.program_point().id().unwrap(),
                right.program_point().id().unwrap()
            ]
        );
    }
    mod scaling_tests {
        include!("../../scaling_tests/kernel/primitives/program_point.rs");
    }
}

#[cfg(test)]
mod size_tests {
    /// A place costs a read term no size: it holds the point alone, and a
    /// read term is held inline in every machine term.
    #[test]
    fn a_placed_point_is_no_larger_than_an_unplaced_one() {
        assert!(std::mem::size_of::<super::ReadSelection>() <= 16);
        assert!(std::mem::size_of::<super::ProgramPoint>() <= 64);
    }
}

#[cfg(test)]
mod identity_tests {
    use super::{ExactPointKey, ProgramPointId};
    use std::hash::{Hash, Hasher};

    fn hash_of(id: ProgramPointId) -> u64 {
        use std::hash::{Hash, Hasher};
        let mut hasher = std::collections::hash_map::DefaultHasher::new();
        id.hash(&mut hasher);
        hasher.finish()
    }

    /// A point's hash and order depend only on its session's own points,
    /// however many sessions and points came before: load content hashes,
    /// and so proof search order, are built from them.
    #[test]
    fn point_hashes_do_not_depend_on_earlier_sessions() {
        let session_points = |earlier: usize| {
            super::super::start_fresh_memory_arena();
            for _ in 0..earlier {
                ProgramPointId::fresh();
            }
            super::super::start_fresh_memory_arena();
            [ProgramPointId::fresh(), ProgramPointId::fresh()]
        };
        let first = session_points(0);
        let second = session_points(5);
        assert_ne!(first, second);
        assert_eq!(first.map(hash_of), second.map(hash_of));
        assert_eq!(first[0].cmp(&first[1]), second[0].cmp(&second[1]));
    }

    /// A function's points hash and order alike whether or not an earlier
    /// function in the same session numbered points first.
    #[test]
    fn point_hashes_do_not_depend_on_earlier_functions() {
        let function_points = |earlier: usize| {
            super::super::start_fresh_memory_arena();
            for _ in 0..earlier {
                ProgramPointId::fresh();
            }
            crate::kernel::begin_load_origin_epoch();
            [ProgramPointId::fresh(), ProgramPointId::fresh()]
        };
        let first = function_points(0);
        let second = function_points(5);
        assert_ne!(first, second);
        assert_eq!(first.map(hash_of), second.map(hash_of));
        assert_eq!(first[0].cmp(&first[1]), second[0].cmp(&second[1]));
    }

    /// Points with the same sequence in different functions share a content
    /// hash but not an exact key, so a session-wide lookup table does not
    /// collect one colliding id per function.
    #[test]
    fn exact_point_keys_distinguish_functions_with_equal_sequences() {
        super::super::start_fresh_memory_arena();
        let first = ProgramPointId::fresh();
        crate::kernel::begin_load_origin_epoch();
        let second = ProgramPointId::fresh();
        assert_eq!(hash_of(first), hash_of(second));
        let exact = |key: ExactPointKey| {
            let mut hasher = std::collections::hash_map::DefaultHasher::new();
            key.hash(&mut hasher);
            hasher.finish()
        };
        assert_ne!(exact(first.exact_key()), exact(second.exact_key()));
    }

    /// Restoring a captured arena continues its count: an id handed out
    /// after the capture is never handed out again.
    #[test]
    fn restoring_an_arena_never_reuses_a_point_id() {
        super::super::start_fresh_memory_arena();
        let captured = super::super::capture_memory_arena();
        let before = ProgramPointId::fresh();
        super::super::restore_memory_arena(&captured);
        let after = ProgramPointId::fresh();
        assert_ne!(before, after);
        assert_eq!(before.token(), after.token());
    }
}
