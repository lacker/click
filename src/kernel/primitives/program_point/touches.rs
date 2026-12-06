//! When each cell was last possibly changed on the path to a point.
//!
//! A read made at a point is named by the newest point at or before it after
//! which nothing on the path could have changed the read's bytes: the cell
//! holds there the value the read returns. The index answers that question
//! at three granularities. A tracked write names the cell itself. Where the
//! index cannot place a write within its object (a symbolic-size write, an
//! address it does not decompose, a havoc over the object, another origin),
//! it stamps the object with the point instead. Where it cannot place an
//! effect at all, it moves the barrier to the point, and every read of a cell
//! with no newer entry is named there.
//!
//! The answer is structural: no fact is consulted, so lowering stays
//! fact-stable. A read named at an older point than another read of the same
//! cell may still be equal to it; checking decides that.

use super::{
    AddressBase, AddressOffset, MemoryDerivation, MemoryRange, PathLink, PointNode, indexed_local,
    read_bucket, read_displacement, read_origin,
};
use crate::kernel::Address;
use crate::persistent::PersistentMap;

/// A point on the path, with its depth so two points on one path compare
/// without walking.
#[derive(Clone, Debug)]
pub(super) struct Touch {
    point: super::ProgramPointId,
    depth: u32,
}

impl Touch {
    pub(super) fn at(point: super::ProgramPointId, depth: u32) -> Self {
        Self { point, depth }
    }

    /// The newer of two points on one path to a point. Every entry an index
    /// holds is on every path to its point, so their depths order them.
    fn newer(self, other: &Self) -> Self {
        if other.depth > self.depth {
            other.clone()
        } else {
            self
        }
    }

    fn same(&self, other: &Self) -> bool {
        self.point == other.point
    }

    pub(super) fn node(&self) -> Option<std::sync::Arc<PointNode>> {
        super::session_nodes::node(self.point)
    }
}

#[derive(Clone, Debug)]
struct TouchCell {
    end: i64,
    touch: Touch,
}

impl PartialEq for TouchCell {
    fn eq(&self, other: &Self) -> bool {
        self.end == other.end && self.touch.same(&other.touch)
    }
}

#[derive(Clone, Debug)]
struct TouchObject {
    /// The newest point that may have changed bytes of the object no cell
    /// entry below covers.
    stamp: Touch,
    /// The newest point that may have changed any byte of the object.
    latest: Touch,
    origin: Option<(AddressBase, AddressOffset)>,
    /// Disjoint byte intervals, by start, each with its newest write.
    cells: PersistentMap<i64, TouchCell>,
}

impl PartialEq for TouchObject {
    fn eq(&self, other: &Self) -> bool {
        self.stamp.same(&other.stamp)
            && self.latest.same(&other.latest)
            && self.origin == other.origin
            && self.cells.shares_root_with(&other.cells)
    }
}

impl TouchObject {
    fn stamped(touch: &Touch) -> Self {
        Self {
            stamp: touch.clone(),
            latest: touch.clone(),
            origin: None,
            cells: PersistentMap::default(),
        }
    }

    /// The object at a join of an arm holding `left` and one holding
    /// `right`, either absent when the arm left it untouched since `barrier`.
    /// Cells the arms changed alike keep their point; a cell they left
    /// differently was last changed at the join.
    fn joined(left: Option<&Self>, right: Option<&Self>, barrier: &Touch, touch: &Touch) -> Self {
        let untouched = || Self {
            stamp: barrier.clone(),
            latest: barrier.clone(),
            origin: None,
            cells: PersistentMap::default(),
        };
        let left = left.cloned().unwrap_or_else(untouched);
        let right = right.cloned().unwrap_or_else(untouched);
        let origin = match (&left.origin, &right.origin) {
            (Some(a), Some(b)) if a != b => return Self::stamped(touch),
            (Some(a), _) | (None, Some(a)) => Some(a.clone()),
            (None, None) => None,
        };
        if !left.stamp.same(&right.stamp) {
            return Self::stamped(touch);
        }
        let mut result = left.clone();
        result.origin = origin;
        for (start, in_left, in_right) in left.cells.diff(&right.cells) {
            for cell in [in_left, in_right].into_iter().flatten() {
                result.write(*start, cell.end, touch);
            }
        }
        result.latest = if left.latest.same(&right.latest) {
            left.latest.clone()
        } else {
            touch.clone()
        };
        result
    }

    /// The newest point that may have changed bytes `start..end`.
    fn last_change(&self, start: i64, end: i64) -> Touch {
        let mut newest = self.stamp.clone();
        if let Some((_, cell)) = self.cells.get_less_than(&start)
            && cell.end > start
        {
            newest = newest.newer(&cell.touch);
        }
        if let Some(cell) = self.cells.get(&start) {
            newest = newest.newer(&cell.touch);
        }
        let mut key = start;
        while let Some((&later, cell)) = self.cells.get_greater_than(&key)
            && later < end
        {
            newest = newest.newer(&cell.touch);
            key = later;
        }
        newest
    }

    /// Record a write of `start..end` at `touch`. A cell the write covers
    /// entirely is replaced by it. A cell it covers in part keeps bytes the
    /// write did not change, so its point moves into the object's stamp.
    fn write(&mut self, start: i64, end: i64, touch: &Touch) {
        let mut overlapping = Vec::new();
        if let Some((&earlier, cell)) = self.cells.get_less_than(&start)
            && cell.end > start
        {
            overlapping.push(earlier);
        }
        if self.cells.contains_key(&start) {
            overlapping.push(start);
        }
        let mut key = start;
        while let Some((&later, _)) = self.cells.get_greater_than(&key)
            && later < end
        {
            overlapping.push(later);
            key = later;
        }
        for key in overlapping {
            let cell = self.cells.get(&key).expect("overlapping cell").clone();
            if key < start || cell.end > end {
                self.stamp = self.stamp.clone().newer(&cell.touch);
            }
            self.cells.remove(&key);
        }
        self.cells.insert(
            start,
            TouchCell {
                end,
                touch: touch.clone(),
            },
        );
        self.latest = touch.clone();
    }
}

#[derive(Clone, Debug)]
pub(super) struct TouchIndex {
    /// The newest point at which an effect the index cannot place happened.
    /// Every entry below is at or after it.
    barrier: Touch,
    /// The newest point at which anything may have changed.
    latest: Touch,
    /// The newest point at which a named object a caller's pointer may
    /// reach (a global or a `static`) may have changed.
    visible_latest: Touch,
    blocks: PersistentMap<AddressBase, TouchObject>,
}

/// The bucket a cell's changes are kept under: the read index's bucket, or,
/// for a named object it does not index, the object itself.
fn touch_bucket(block: &AddressBase) -> Option<&AddressBase> {
    read_bucket(block).or_else(|| named_object(block).then_some(block))
}

/// Storage with an identity of its own that no unrelated name spells: a write
/// to another such object or to a bucket of the read index cannot reach it.
/// A pointer of unknown provenance can, and a write through one resets the
/// index.
fn named_object(block: &AddressBase) -> bool {
    matches!(
        block,
        AddressBase::Concrete(_)
            | AddressBase::StaticObject { .. }
            | AddressBase::StringLiteral { .. }
            | AddressBase::Temporary(_)
            | AddressBase::ReferenceCarrier { .. }
            | AddressBase::AggregateReturn { .. }
            | AddressBase::ContractResult
            | AddressBase::ContractException
    )
}

/// A named object a caller's pointer may reach, so that a write through a
/// parameter may change it and a write to it may change caller storage.
fn caller_visible(block: &AddressBase) -> bool {
    matches!(
        block,
        AddressBase::Concrete(_) | AddressBase::StaticObject { .. }
    ) && !block.is_local_block()
}

fn caller_storage(block: &AddressBase) -> bool {
    matches!(read_bucket(block), Some(AddressBase::ExternalArgument))
}

impl TouchIndex {
    /// An index whose history starts at `touch`.
    pub(super) fn starting(touch: &Touch) -> Self {
        Self {
            barrier: touch.clone(),
            latest: touch.clone(),
            visible_latest: touch.clone(),
            blocks: PersistentMap::default(),
        }
    }

    /// The newest point at or before this index's point after which nothing
    /// could have changed bytes `pointer..pointer + bytes`.
    pub(super) fn last_change(&self, pointer: &Address, bytes: u32) -> Touch {
        let own = self.object_change(pointer, bytes);
        if caller_storage(&pointer.base) {
            own.newer(&self.visible_latest)
        } else if caller_visible(&pointer.base) {
            let callers = self
                .blocks
                .get(&AddressBase::ExternalArgument)
                .map_or(&self.barrier, |block| &block.latest);
            own.newer(callers)
        } else {
            own
        }
    }

    /// [`Self::last_change`] for every byte of the object `base` names.
    pub(super) fn last_block_change(&self, base: &AddressBase) -> Touch {
        let own = match touch_bucket(base) {
            None => self.latest.clone(),
            Some(bucket) => self
                .blocks
                .get(bucket)
                .map_or_else(|| self.barrier.clone(), |block| block.latest.clone()),
        };
        if caller_storage(base) {
            own.newer(&self.visible_latest)
        } else if caller_visible(base) {
            let callers = self
                .blocks
                .get(&AddressBase::ExternalArgument)
                .map_or(&self.barrier, |block| &block.latest);
            own.newer(callers)
        } else {
            own
        }
    }

    /// [`Self::last_change`] counting only changes made through the cell's
    /// own bucket.
    fn object_change(&self, pointer: &Address, bytes: u32) -> Touch {
        let Some(bucket) = touch_bucket(&pointer.base) else {
            return self.latest.clone();
        };
        let Some(block) = self.blocks.get(bucket) else {
            return self.barrier.clone();
        };
        let Some((anchor, start)) = read_displacement(&pointer.offset) else {
            return block.latest.clone();
        };
        if block.origin != read_origin(pointer, anchor) {
            return block.latest.clone();
        }
        match start.checked_add(i64::from(bytes)) {
            Some(end) => block.last_change(start, end),
            None => block.latest.clone(),
        }
    }

    fn stamp(&mut self, bucket: &AddressBase, touch: &Touch) {
        self.touched(bucket, touch);
        self.blocks
            .insert(bucket.clone(), TouchObject::stamped(touch));
    }

    /// Note a change in `bucket` at `touch`. A local whose address the
    /// program never takes is memory no pointer value designates, so a read
    /// through an unknown pointer cannot see the change.
    fn touched(&mut self, bucket: &AddressBase, touch: &Touch) {
        if crate::kernel::primitives::memory_state::block_is_never_address_taken_local(bucket) {
            return;
        }
        self.latest = touch.clone();
        if caller_visible(bucket) {
            self.visible_latest = touch.clone();
        }
    }

    fn reset(&mut self, touch: &Touch) {
        *self = Self::starting(touch);
    }

    /// Apply one step made at `touch`.
    pub(super) fn apply(&mut self, step: &MemoryDerivation, touch: &Touch) {
        crate::instrumentation::record_deterministic_work(1);
        match step {
            MemoryDerivation::Store { pointer, .. }
            | MemoryDerivation::RepresentationWrite { pointer, .. }
            | MemoryDerivation::ObjectInitializationRecorded {
                pointer,
                call_output: Some(_),
                ..
            } if touch_bucket(&pointer.base).is_some() => {
                let bucket = touch_bucket(&pointer.base).expect("indexed write bucket");
                self.touched(bucket, touch);
                let width = match step {
                    MemoryDerivation::ObjectInitializationRecorded { bytes, .. } => Some(*bytes),
                    _ => step.single_write().map(|(_, width)| width),
                };
                let symbolic_size = indexed_local(&pointer.base)
                    && step
                        .single_write_extent()
                        .is_some_and(|(_, extent)| extent.bytes().is_none());
                let placed = width.filter(|_| !symbolic_size).and_then(|width| {
                    let (anchor, start) = read_displacement(&pointer.offset)?;
                    let end = start.checked_add(i64::from(width)).filter(|_| {
                        (1..=crate::kernel::MAX_SCALAR_ACCESS_BYTES).contains(&i64::from(width))
                    })?;
                    Some((read_origin(pointer, anchor), start, end))
                });
                let Some((origin, start, end)) = placed else {
                    self.stamp(bucket, touch);
                    return;
                };
                let mut block = match self.blocks.get(bucket) {
                    Some(block) if block.origin == origin => block.clone(),
                    // Cells kept relative to another origin may be any of
                    // this write's neighbours.
                    Some(block) => TouchObject {
                        stamp: block.latest.clone(),
                        latest: block.latest.clone(),
                        origin,
                        cells: PersistentMap::default(),
                    },
                    None => TouchObject {
                        stamp: self.barrier.clone(),
                        latest: self.barrier.clone(),
                        origin,
                        cells: PersistentMap::default(),
                    },
                };
                block.write(start, end, touch);
                self.blocks.insert(bucket.clone(), block);
            }
            MemoryDerivation::CellsForgotten { .. }
            | MemoryDerivation::CellObserved { .. }
            | MemoryDerivation::BlockDeclared { .. }
            | MemoryDerivation::HeapAllocationPending { .. }
            | MemoryDerivation::HeapAllocationFailed { .. }
            | MemoryDerivation::ContractAllocationClaimsChanged { .. }
            | MemoryDerivation::ObjectInitializationRecorded { .. } => {}
            // A fresh block's bytes begin here: a read of them through any
            // pointer is named at this point or later.
            MemoryDerivation::HeapAllocated { block, .. } => match touch_bucket(block) {
                Some(bucket) => self.stamp(bucket, touch),
                None => self.reset(touch),
            },
            // A run stands for stores into its own object only, such as a
            // by-value aggregate copy into an argument temporary.
            MemoryDerivation::CellsSeeded { run, .. } => match touch_bucket(&run.base().base) {
                Some(bucket) => self.stamp(bucket, touch),
                None => self.reset(touch),
            },
            MemoryDerivation::CallHavoc { mutable_ranges, .. }
            | MemoryDerivation::LoopHavoc {
                mutable_ranges: Some(mutable_ranges),
                ..
            } => self.havoc(mutable_ranges, touch),
            // A lifetime end retires one object and changes no byte of any
            // other, as a free does below; a later read of the ended object
            // is refused by liveness, not by this index.
            MemoryDerivation::LocalLifetimeEnded { block, .. } => match touch_bucket(block) {
                Some(bucket) => self.stamp(bucket, touch),
                None => self.latest = touch.clone(),
            },
            MemoryDerivation::HeapFreed {
                allocation_base, ..
            }
            | MemoryDerivation::ContractAllocationRetired {
                allocation_base, ..
            } => match touch_bucket(&allocation_base.base) {
                Some(bucket) => self.stamp(bucket, touch),
                // A free ends one block's lifetime and changes no byte of
                // any other. A block of no bucket, such as one a caller's
                // pointer names, is among the unbucketed objects, so only
                // their history moves; a later read of the freed block itself
                // is refused by ownership, not by this index.
                None => self.latest = touch.clone(),
            },
            _ => self.reset(touch),
        }
    }

    /// A havoc of `ranges`: each range's object was last changed here.
    fn havoc(&mut self, ranges: &[MemoryRange], touch: &Touch) {
        self.latest = touch.clone();
        for range in ranges {
            crate::instrumentation::record_deterministic_work(1);
            let block = &range.base().base;
            let Some(bucket) = touch_bucket(block) else {
                self.reset(touch);
                return;
            };
            // A range at constant bounds changes only its own bytes.
            let placed = (|| {
                let base = range.base();
                let (anchor, displacement) = read_displacement(&base.offset)?;
                let width = i64::from(range.element_width());
                let start =
                    displacement.checked_add(range.signed_constant_start()?.checked_mul(width)?)?;
                let end =
                    displacement.checked_add(range.signed_constant_end()?.checked_mul(width)?)?;
                (start < end).then(|| (read_origin(base, anchor), start, end))
            })();
            match (placed, self.blocks.get(bucket)) {
                (Some((origin, start, end)), Some(block)) if block.origin == origin => {
                    let mut block = block.clone();
                    block.write(start, end, touch);
                    self.touched(bucket, touch);
                    self.blocks.insert(bucket.clone(), block);
                }
                (Some((origin, start, end)), None) => {
                    let mut block = TouchObject {
                        stamp: self.barrier.clone(),
                        latest: self.barrier.clone(),
                        origin,
                        cells: PersistentMap::default(),
                    };
                    block.write(start, end, touch);
                    self.touched(bucket, touch);
                    self.blocks.insert(bucket.clone(), block);
                }
                _ => self.stamp(bucket, touch),
            }
        }
    }

    /// The index at a join of `arms`, made at `touch`. Objects the arms
    /// changed differently were last changed at the join.
    pub(super) fn joining(arms: &[&Self], touch: &Touch) -> Self {
        let Some((first, rest)) = arms.split_first() else {
            return Self::starting(touch);
        };
        let mut result = (*first).clone();
        for other in rest {
            if !other.barrier.same(&first.barrier) {
                return Self::starting(touch);
            }
            if !other.latest.same(&first.latest) {
                result.latest = touch.clone();
            }
            if !other.visible_latest.same(&first.visible_latest) {
                result.visible_latest = touch.clone();
            }
            for (key, left, right) in first.blocks.diff(&other.blocks) {
                let merged = TouchObject::joined(
                    result.blocks.get(key).or(left),
                    right,
                    &first.barrier,
                    touch,
                );
                result.blocks.insert(key.clone(), merged);
            }
        }
        result
    }
}

/// The index a point reached from `predecessors` by `steps` holds.
/// `replayable` says the steps lead from the predecessor's own memory to
/// the point's, one after another; otherwise the history restarts here.
pub(super) fn after_steps(
    predecessors: &[PathLink],
    steps: Option<&super::StepLog>,
    touch: &Touch,
    replayable: bool,
) -> TouchIndex {
    let Some(before) = (match predecessors {
        [link] => link.node(),
        _ => None,
    }) else {
        return TouchIndex::starting(touch);
    };
    if !replayable {
        return TouchIndex::starting(touch);
    }
    let mut index = before.touch_index.clone();
    let Some(step) = steps else {
        return index;
    };
    let effects =
        std::iter::successors(Some(step), |step| step.previous.as_deref()).collect::<Vec<_>>();
    for effect in effects.into_iter().rev() {
        index.apply(&effect.step, touch);
    }
    index
}
