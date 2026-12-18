//! `MockTransformListener` lookups must not allocate (#830).
//!
//! The allocator counts only on threads that opted in, so tests running in parallel on
//! other threads do not disturb the count.

use common_types::transform::{MockTransformListener, Transform, TransformListener};
use common_types::{Quaternion, Vector3};
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

struct CountingAllocator;

thread_local! {
    static COUNTING: Cell<bool> = const { Cell::new(false) };
    static ALLOCATIONS: Cell<usize> = const { Cell::new(0) };
}

fn record_allocation() {
    if COUNTING.with(Cell::get) {
        ALLOCATIONS.with(|count| count.set(count.get() + 1));
    }
}

// SAFETY: every call is forwarded unchanged to `System`; the counter only reads and writes
// thread-local `Cell`s, which do not allocate.
unsafe impl GlobalAlloc for CountingAllocator {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        record_allocation();
        // SAFETY: same contract as the caller's.
        unsafe { System.alloc(layout) }
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        record_allocation();
        // SAFETY: same contract as the caller's.
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        record_allocation();
        // SAFETY: same contract as the caller's.
        unsafe { System.realloc(ptr, layout, new_size) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        // SAFETY: same contract as the caller's.
        unsafe { System.dealloc(ptr, layout) }
    }
}

#[global_allocator]
static ALLOCATOR: CountingAllocator = CountingAllocator;

/// Number of allocations `f` makes on this thread.
fn allocations_in<R>(f: impl FnOnce() -> R) -> (usize, R) {
    ALLOCATIONS.with(|count| count.set(0));
    COUNTING.with(|counting| counting.set(true));
    let result = f();
    COUNTING.with(|counting| counting.set(false));
    (ALLOCATIONS.with(Cell::get), result)
}

fn listener() -> MockTransformListener {
    let c = core::f64::consts::FRAC_1_SQRT_2;
    let roll_90 = Transform::try_new(Vector3::zeros(), Quaternion::new(c, c, 0.0, 0.0)).unwrap();
    let mut listener = MockTransformListener::new();
    listener.add_transform("imu_link", "base_link", roll_90);
    listener.add_transform("gnss_link", "base_link", Transform::identity());
    listener
}

#[test]
fn the_counter_sees_allocations() {
    let (count, boxed) = allocations_in(|| Box::new(1_u64));
    assert_eq!(*boxed, 1);
    assert!(count >= 1, "the counting allocator is not in use");
}

#[test]
fn hits_do_not_allocate() {
    let listener = listener();
    let (count, found) = allocations_in(|| {
        (
            listener.get_latest_transform("imu_link", "base_link"),
            listener.get_transform_at_time("gnss_link", "base_link", 42),
        )
    });
    assert!(found.0.is_some() && found.1.is_some());
    assert_eq!(count, 0);
}

#[test]
fn misses_do_not_allocate() {
    let listener = listener();
    let (count, found) = allocations_in(|| {
        (
            // Unknown source frame.
            listener.get_latest_transform("map", "base_link"),
            // Known source frame, unknown destination.
            listener.get_latest_transform("imu_link", "map"),
            listener.get_transform_at_time("base_link", "imu_link", 42),
        )
    });
    assert!(found.0.is_none() && found.1.is_none() && found.2.is_none());
    assert_eq!(count, 0);
}
