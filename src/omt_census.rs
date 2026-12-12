//! Run-time census of conversions to the old term format: each export of a
//! kernel term to an [`OldMachineTerm`](crate::kernel::OldMachineTerm) or
//! another native carrier. It is the milestone metric for "nothing builds an
//! old-format value at run time" (`scripts/omt-census.sh`).
//!
//! Built only with the `omt-census` cargo feature. Without it, [`enter`] is
//! an empty inline function returning a zero-sized guard, and the exporters
//! carry no `#[track_caller]`.
//!
//! With the feature, the outermost export on a thread is counted once,
//! keyed by its kind and the location that requested it: the exporter is
//! `#[track_caller]`, so the location is its caller. Exports nested inside it
//! are part of that one conversion and are not counted again. When
//! `CLICK_OMT_CENSUS` names a directory, the counts are written at process
//! exit to `omt-<pid>.tsv` there, one `count<TAB>kind<TAB>file:line` row per
//! site. Counting never changes what an export returns.

/// The kind for the shared Variable leaf's transitional
/// `OldMachineTerm::var` export, once it lands: that export calls
/// `enter(SHARED_VARIABLE_LEAF)` like the other exporters.
#[allow(dead_code)]
pub(crate) const SHARED_VARIABLE_LEAF: &str = "shared_variable_leaf";

/// A conversion in progress on this thread; dropping it ends the conversion.
pub(crate) struct Conversion {
    #[cfg(feature = "omt-census")]
    _private: (),
}

/// Starts a conversion of `kind`, counting it when it is the outermost one on
/// this thread.
#[inline(always)]
#[cfg_attr(feature = "omt-census", track_caller)]
pub(crate) fn enter(kind: &'static str) -> Conversion {
    #[cfg(test)]
    TEST_CONVERSIONS.with(|count| count.set(count.get() + 1));
    #[cfg(test)]
    if kind == "term_rewrite_bits" {
        TEST_BITS_CONVERSIONS.with(|count| count.set(count.get() + 1));
    }
    #[cfg(feature = "omt-census")]
    {
        enabled::enter(kind, std::panic::Location::caller());
        Conversion { _private: () }
    }
    #[cfg(not(feature = "omt-census"))]
    {
        let _ = kind;
        Conversion {}
    }
}

#[cfg(test)]
thread_local! {
    static TEST_CONVERSIONS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    static TEST_BITS_CONVERSIONS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// The number of [`enter`] calls on this thread, nested ones included, so a
/// unit test can assert that an operation converts nothing to the old format.
#[cfg(test)]
pub(crate) fn conversion_count() -> usize {
    TEST_CONVERSIONS.with(std::cell::Cell::get)
}

/// The number of `term_rewrite_bits` conversions on this thread, so a unit
/// test can assert that a rewrite no longer walks the old tree where an
/// unavoidable read of an old-only input still converts.
#[cfg(test)]
pub(crate) fn bits_conversion_count() -> usize {
    TEST_BITS_CONVERSIONS.with(std::cell::Cell::get)
}

/// [`enter`] when `converts` holds.
#[inline(always)]
#[cfg_attr(feature = "omt-census", track_caller)]
pub(crate) fn enter_if(converts: bool, kind: &'static str) -> Option<Conversion> {
    if converts { Some(enter(kind)) } else { None }
}

/// Counts one call of a retiring route, keyed by `kind` and the location
/// that called it. Unlike [`enter`], nesting does not suppress the count: a
/// route that recurses through itself counts each call at its call site, so
/// the report names every caller that still reaches it.
#[inline(always)]
#[cfg_attr(feature = "omt-census", track_caller)]
pub(crate) fn count_call(kind: &'static str) {
    #[cfg(feature = "omt-census")]
    enabled::count(kind, std::panic::Location::caller());
    #[cfg(not(feature = "omt-census"))]
    let _ = kind;
}

#[cfg(feature = "omt-census")]
impl Drop for Conversion {
    fn drop(&mut self) {
        enabled::leave();
    }
}

#[cfg(feature = "omt-census")]
mod enabled {
    use std::cell::{Cell, RefCell};
    use std::collections::HashMap;
    use std::panic::Location;
    use std::sync::{Arc, Mutex, Once};

    type Site = (&'static str, &'static Location<'static>);
    type Counts = Arc<Mutex<HashMap<Site, u64>>>;

    /// Every thread's counts, read at exit.
    static THREADS: Mutex<Vec<Counts>> = Mutex::new(Vec::new());
    static AT_EXIT: Once = Once::new();

    thread_local! {
        static DEPTH: Cell<u32> = const { Cell::new(0) };
        static COUNTS: RefCell<Option<Counts>> = const { RefCell::new(None) };
    }

    pub(super) fn enter(kind: &'static str, site: &'static Location<'static>) {
        let depth = DEPTH.with(|depth| {
            let current = depth.get();
            depth.set(current + 1);
            current
        });
        if depth > 0 {
            return;
        }
        count(kind, site);
    }

    pub(super) fn count(kind: &'static str, site: &'static Location<'static>) {
        COUNTS.with(|counts| {
            let mut counts = counts.borrow_mut();
            let counts = counts.get_or_insert_with(|| {
                AT_EXIT.call_once(|| {
                    // SAFETY: `dump` is a plain `extern "C"` function with no
                    // arguments, as `atexit` requires.
                    unsafe { libc::atexit(dump) };
                });
                let counts = Counts::default();
                if let Ok(mut threads) = THREADS.lock() {
                    threads.push(counts.clone());
                }
                counts
            });
            if let Ok(mut counts) = counts.lock() {
                *counts.entry((kind, site)).or_insert(0) += 1;
            }
        });
    }

    pub(super) fn leave() {
        DEPTH.with(|depth| depth.set(depth.get().saturating_sub(1)));
    }

    extern "C" fn dump() {
        use std::io::Write as _;
        let Some(directory) = std::env::var_os("CLICK_OMT_CENSUS") else {
            return;
        };
        let mut total: HashMap<Site, u64> = HashMap::new();
        if let Ok(threads) = THREADS.lock() {
            for counts in threads.iter() {
                if let Ok(counts) = counts.lock() {
                    for (site, count) in counts.iter() {
                        *total.entry(*site).or_insert(0) += count;
                    }
                }
            }
        }
        let path = std::path::Path::new(&directory).join(format!("omt-{}.tsv", std::process::id()));
        if let Ok(mut file) = std::fs::File::create(path) {
            for ((kind, site), count) in total {
                let _ = writeln!(file, "{count}\t{kind}\t{}:{}", site.file(), site.line());
            }
        }
    }
}
