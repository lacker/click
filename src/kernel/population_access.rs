//! Exclusive sequential population openings. Membership remains in the
//! resource context, but cannot independently reopen a suspended body.
use super::{ExecutionState, ResourceArguments};
use crate::persistent::PersistentSet;
use std::sync::{
    Arc,
    atomic::{AtomicU64, Ordering},
};

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
enum Key {
    Family(String, ResourceArguments),
    Instance(Arc<super::ResourceInstance>),
}
#[derive(Clone, Default)]
pub(super) struct PopulationAccess(Option<Arc<Frame>>);
struct Frame {
    id: u64,
    key: Key,
    active: PersistentSet<Key>,
    parent: PopulationAccess,
}
impl PopulationAccess {
    fn id(&self) -> u64 {
        self.0.as_ref().map_or(0, |frame| frame.id)
    }
    fn contains(&self, key: &Key) -> bool {
        self.0
            .as_ref()
            .is_some_and(|frame| frame.active.contains(key))
    }
    fn open(&self, key: Key) -> Result<Self, &'static str> {
        if self.contains(&key) {
            return Err("population body is already open");
        }
        static NEXT: AtomicU64 = AtomicU64::new(1);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        assert_ne!(id, 0, "population access identity exhausted");
        let active = self
            .0
            .as_ref()
            .map_or_else(PersistentSet::default, |frame| frame.active.clone())
            .with_value(key.clone());
        Ok(Self(Some(Arc::new(Frame {
            id,
            key,
            active,
            parent: self.clone(),
        }))))
    }
    fn close(&self, key: &Key) -> Result<Self, &'static str> {
        let frame = self.0.as_ref().ok_or(
            "population has no open restoration scope; use `create(...)` for a new member",
        )?;
        if &frame.key != key {
            return Err("population restoration scopes must close in order");
        }
        Ok(frame.parent.clone())
    }
}
impl PartialEq for PopulationAccess {
    fn eq(&self, other: &Self) -> bool {
        self.id() == other.id()
    }
}
impl Eq for PopulationAccess {}
impl PartialOrd for PopulationAccess {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for PopulationAccess {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.id().cmp(&other.id())
    }
}
impl std::hash::Hash for PopulationAccess {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.id().hash(state);
    }
}
impl std::fmt::Debug for PopulationAccess {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_tuple("PopulationAccess").field(&self.id()).finish()
    }
}
impl PopulationAccess {
    pub(super) fn checks_rewrite(&self, after: &Self, key: &(String, ResourceArguments)) -> bool {
        self.checks_key(after, &Key::Family(key.0.clone(), key.1.clone()))
    }
    pub(super) fn checks_instance_open(
        &self,
        after: &Self,
        instance: &super::ResourceInstance,
    ) -> bool {
        after.0.as_ref().is_some_and(|frame| {
            frame.parent == *self
                && matches!(&frame.key, Key::Instance(held) if held.as_ref() == instance)
                && !self.contains(&frame.key)
        })
    }
    fn checks_key(&self, after: &Self, key: &Key) -> bool {
        self == after
            || after.0.as_ref().is_some_and(|frame| {
                frame.parent == *self && &frame.key == key && !self.contains(key)
            })
            || self
                .0
                .as_ref()
                .is_some_and(|frame| frame.parent == *after && &frame.key == key)
    }
}
impl ExecutionState {
    /// The population whose function-entry count is `variable`, if any.
    pub(crate) fn population_with_entry_count(
        &self,
        variable: crate::kernel::Variable,
    ) -> Option<crate::kernel::ResourceDescription> {
        self.population_effects
            .creation
            .as_ref()?
            .entry_count_population(variable)
            .cloned()
    }
    /// What `variable` is the function-entry count of in this state, for
    /// spelling a fact about it `old(count(...))`.
    pub(crate) fn population_entry_count(
        &self,
        variable: crate::kernel::Variable,
    ) -> Option<crate::kernel::model_fields::PopulationEntryCount> {
        self.population_effects
            .creation
            .as_ref()?
            .entry_count_of(variable)
    }
    /// Whether this state still counts exactly the imported population
    /// total `variable`.
    pub(crate) fn population_total_unchanged(&self, variable: crate::kernel::Variable) -> bool {
        self.population_effects
            .creation
            .as_ref()
            .is_some_and(|creation| creation.imported_total_unchanged(variable))
    }
    /// For a population total a lock acquired, the program point the lock
    /// started from; `None` for a total that entered with the function.
    pub(crate) fn population_count_acquired_point(
        &self,
        variable: crate::kernel::Variable,
    ) -> Option<crate::kernel::program_point::ProgramPointId> {
        self.population_effects
            .creation
            .as_ref()?
            .entry_count_acquired_point(variable)
    }
    pub(crate) fn has_open_resource_bodies(&self) -> bool {
        self.population_access.0.is_some()
    }

    /// The restoration right belongs to this exact immutable member. Merely
    /// supplying the same field values cannot create a new member.
    pub(super) fn access_member_instance(
        &mut self,
        instance: &super::ResourceInstance,
        opening: bool,
    ) -> Result<(), &'static str> {
        let key = Key::Instance(Arc::new(instance.clone()));
        self.population_access = if opening {
            self.population_access.open(key)?
        } else {
            self.population_access.close(&key)?
        };
        Ok(())
    }
    pub(crate) fn population_body_is_open(
        &self,
        name: &str,
        arguments: &ResourceArguments,
    ) -> bool {
        if self.population_access.0.is_none() {
            return false;
        }
        let key = Key::Family(name.to_owned(), arguments.clone());
        self.population_access.contains(&key)
    }
    pub(crate) fn open_population_body(
        mut self,
        name: String,
        arguments: ResourceArguments,
    ) -> Result<Self, &'static str> {
        self.population_access = self.population_access.open(Key::Family(name, arguments))?;
        Ok(self)
    }
    pub(crate) fn close_population_body(
        mut self,
        name: String,
        arguments: ResourceArguments,
    ) -> Result<Self, &'static str> {
        self.population_access = self
            .population_access
            .close(&Key::Family(name, arguments))?;
        Ok(self)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn key(index: usize) -> Key {
        Key::Family(
            format!("population-{index:08}"),
            ResourceArguments::default(),
        )
    }
    #[test]
    fn scopes_are_exclusive_ordered_and_cannot_reuse_an_old_epoch() {
        let closed = PopulationAccess::default();
        let outer = closed.open(key(1)).unwrap();
        assert!(outer.open(key(1)).is_err());
        let inner = outer.open(key(2)).unwrap();
        assert!(inner.close(&key(1)).is_err());
        assert_eq!(inner.close(&key(2)).unwrap(), outer);
        assert_eq!(outer.close(&key(1)).unwrap(), closed);
        let reopened = closed.open(key(1)).unwrap();
        assert_ne!(outer, reopened);
        assert!(!outer.checks_key(&reopened, &key(1)));
        assert!(!closed.checks_key(&inner, &key(2)));
        assert!(!outer.checks_key(&closed, &key(2)));
        assert!(closed.checks_key(&outer, &key(1)));
        assert!(outer.checks_key(&closed, &key(1)));
    }

    #[cfg(test)]
    mod scaling_tests {
        include!("../scaling_tests/kernel/population_access/tests.rs");
    }
}
