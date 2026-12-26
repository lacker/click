// Deterministic scaling tests for the named exchanges in kernel/pthread.rs.
use super::*;
use crate::kernel::{
    AddressOffset, ResourceBinderIds,
    mutexes::{MutexContext, live_resource},
};

#[test]
fn selected_lock_and_rejected_unlock_touch_only_the_requested_authority() {
    let mutex = |i: usize| Address::new(format!("object-{i}").into(), AddressOffset::constant(0));
    let target = mutex(0);
    let environment = ExecutionEnvironment::new();
    let facts = PureFactContext::new();
    let mut samples = Vec::new();
    for size in [1usize, 16, 256] {
        let mut ids = ResourceBinderIds::default();
        let live = ids.authority();
        let old = ids.authority();
        let new = ids.authority();
        let absent = ids.authority();
        let mut state = ExecutionState::new();
        for i in 0..=size {
            let initialized = MutexContext::new(state)
                .initialize_empty(mutex(i), MUTEX_STORAGE_BYTES)
                .unwrap();
            let fact = live_resource(initialized.state(), &mutex(i), false).unwrap();
            let name = if i == 0 { live } else { ids.authority() };
            state = initialized
                .state()
                .clone()
                .bind_named_authority(name, &fact)
                .unwrap();
        }
        let exchange = |state: &ExecutionState, lock, guard| {
            mutex_exchange(
                state,
                &target,
                lock,
                Some(live),
                Some(guard),
                None,
                &facts,
                &environment,
                &mut ExecutionBudget::new(),
            )
            .map(|(state, _)| state)
        };
        let held = exchange(&state, true, old).unwrap();
        let released = exchange(&held, false, old).unwrap();
        let ((_, work), index) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                let next = exchange(&released, true, new).unwrap();
                for rejected in [absent, old] {
                    assert!(matches!(
                        exchange(&next, false, rejected),
                        Err(RuntimeError::MissingMutexGuard { .. })
                    ));
                }
                exchange(&next, false, new).unwrap()
            })
        });
        samples.push((size, work, index));
    }
    for &(size, work, index) in &samples {
        let levels = size.ilog2() as usize;
        assert!(
            work <= samples[0].1 + 600 * levels && index <= samples[0].2 + 600 * levels,
            "selected lock/guard work grew with unrelated owners: {samples:?}"
        );
    }
}
