use crate::arch::ArchImpl;
use alloc::{
    borrow::Cow,
    collections::{btree_map::Entry, BTreeMap},
};
use core::sync::atomic::{AtomicPtr, AtomicU16, Ordering};

#[cfg(not(feature = "std"))]
use alloc::boxed::Box;

#[cfg(feature = "x86")]
use crate::arch::x86_64::interrupt_remap;

use crate::sync::rwlock::RwLock;

pub trait Interrupt {
    fn get_flag() -> usize;
    fn disable();
    fn enable();
    fn are_enabled() -> bool;
    fn set_flag(flag: usize);
}

/// Interrupt controller.
///
/// The methods are called with the lock of `INTERRUPT_CONTROLLER` held, so they
/// must not use `log` (see the comment at `INTERRUPT_CONTROLLER`). Return an
/// error instead, and the caller logs it after releasing the lock.
pub trait InterruptController: Sync + Send {
    /// Enable the interrupt.
    fn enable_irq(&mut self, irq: u16) -> Result<(), &'static str>;

    /// Disable the interrupt.
    fn disable_irq(&mut self, irq: u16) -> Result<(), &'static str>;

    fn pending_irqs(&self) -> Box<dyn Iterator<Item = u16>>;

    /// Send an inter-process interrupt to `target` CPU.
    fn send_ipi(&mut self, irq: u16, cpu_id: u32) -> Result<(), &'static str>;

    /// Send an inter-process interrupt to all CPUs.
    fn send_ipi_broadcast(&mut self, irq: u16) -> Result<(), &'static str>;

    /// Send an inter-process interrupt to all CPUs except the sender CPU.
    fn send_ipi_broadcast_without_self(&mut self, irq: u16) -> Result<(), &'static str>;

    /// Initialization for non-primary core.
    fn init_non_primary(&mut self) -> Result<(), &'static str> {
        Ok(())
    }

    /// End of interrupt.
    /// This will be used by only x86_64.
    fn eoi(&mut self) {}

    /// Return the range of IRQs, which can be registered.
    /// The range is [start, end).
    fn irq_range(&self) -> (u16, u16);

    /// Return the range of IRQs, which can be used for PnP devices.
    /// The range is [start, end).
    fn irq_range_for_pnp(&self) -> (u16, u16);

    /// Set the PCIe MSI or MSI-X interrupt
    #[allow(unused_variables)]
    fn set_pcie_msi(
        &self,
        segment_number: usize,
        target: u32,
        irq: u16,
        message_data: &mut u32,
        message_address: &mut u32,
        message_address_upper: Option<&mut u32>,
    ) -> Result<IRQ, &'static str> {
        Err("Interrupt controller does not support PCIe MSI or MSI-X.")
    }
}

type NameAndCallback = (Cow<'static, str>, Box<dyn Fn(u16) + Send + Sync>);

// Lock order: `IRQ_HANDLERS` before `INTERRUPT_CONTROLLER`. The IRQ dispatchers
// (`handle_irq` on x86, `handle_irqs` on aarch64) hold `IRQ_HANDLERS` (read)
// while the handlers run, and handlers may call `send_ipi`, `enable_irq`, etc.
// (`INTERRUPT_CONTROLLER` write); `handle_irqs` also asks the controller for the
// pending IRQs under it. Never take `IRQ_HANDLERS` while holding
// `INTERRUPT_CONTROLLER`: the RwLock is writer-preferring, so a pending
// controller writer blocks new controller readers, and the opposite order
// deadlocks (controller reader waiting for `IRQ_HANDLERS`, `IRQ_HANDLERS`
// readers waiting for the controller behind the pending writer).
//
// Neither guard may be held across a context switch. A guard parked on a
// preempted task's stack keeps the lock held until that task is resumed, and a
// pending `IRQ_HANDLERS` writer then blocks every CPU that takes an IRQ in
// `IRQ_HANDLERS.read()` with interrupts disabled, so no CPU is left to resume
// the task. `handle_irqs` therefore drops its guard before `preemption()`.
//
// Do not use `log` while holding `INTERRUPT_CONTROLLER`. The buffered logger
// wakes its task, and waking a task can call `send_ipi`, which locks
// `INTERRUPT_CONTROLLER` again on the same CPU and deadlocks.
//
// Do not use `log` in `send_ipi*` at all, even after releasing the lock, because
// the logger calls `send_ipi` with its own lock held when it wakes its task.
static INTERRUPT_CONTROLLER: RwLock<Option<Box<dyn InterruptController>>> = RwLock::new(None);
static IRQ_HANDLERS: RwLock<BTreeMap<u16, NameAndCallback>> = RwLock::new(BTreeMap::new());

static PREEMPT_IRQ: AtomicU16 = AtomicU16::new(!0);
static PREEMPT_FN: AtomicPtr<()> = AtomicPtr::new(empty as *mut ());
static VOLUNTARY_PREEMPT_FN: AtomicPtr<()> = AtomicPtr::new(empty as *mut ());

static WAKEUP_IRQ: AtomicU16 = AtomicU16::new(!0);

fn empty() {}

/// Return the list of IRQs and their handlers.
pub fn get_handlers() -> BTreeMap<u16, Cow<'static, str>> {
    let handlers = IRQ_HANDLERS.read();
    let mut map = BTreeMap::new();

    for (irq, (name, _)) in handlers.iter() {
        map.insert(*irq, name.clone());
    }

    map.insert(PREEMPT_IRQ.load(Ordering::Relaxed), "preemption".into());

    map
}

/// Register an interrupt controller.
///
/// # Safety
///
/// This function is unsafe because the caller must ensure that the interrupt controller is valid.
/// The interrupt controller should be initialized only once.
pub unsafe fn register_interrupt_controller(controller: Box<dyn InterruptController>) {
    let mut ctrl = INTERRUPT_CONTROLLER.write();
    *ctrl = Some(controller);
}

#[derive(Debug)]
pub enum IRQ {
    Basic(u16),

    #[cfg(feature = "x86")]
    X86InterruptRemap {
        irq: u16,
        remap_info: interrupt_remap::RemapInfo,
    },
}

impl IRQ {
    pub fn get_irq(&self) -> u16 {
        match self {
            IRQ::Basic(irq) => *irq,

            #[cfg(feature = "x86")]
            IRQ::X86InterruptRemap { irq, .. } => *irq,
        }
    }

    pub fn enable(&mut self) {
        match self {
            IRQ::Basic(irq) => enable_irq(*irq),

            #[cfg(feature = "x86")]
            IRQ::X86InterruptRemap { irq, .. } => enable_irq(*irq),
        }
    }

    pub fn disable(&mut self) {
        match self {
            IRQ::Basic(irq) => disable_irq(*irq),

            #[cfg(feature = "x86")]
            IRQ::X86InterruptRemap { irq, .. } => disable_irq(*irq),
        }
    }
}

impl Drop for IRQ {
    fn drop(&mut self) {
        self.disable();

        let mut handlers = IRQ_HANDLERS.write();

        match self {
            IRQ::Basic(irq) => {
                handlers.remove(irq);
            }

            #[cfg(feature = "x86")]
            IRQ::X86InterruptRemap { irq, .. } => {
                handlers.remove(irq);
            }
        }
    }
}

/// Register an interrupt handler.
/// If the handler is already registered, this function will return an error.
pub fn register_handler<F>(
    irq: u16,
    name: Cow<'static, str>,
    func: Box<F>,
) -> Result<(), &'static str>
where
    F: Fn(u16) + Send + Sync + 'static,
{
    // The controller lock is released at the end of this statement; see the lock
    // order and the note on `log` above.
    let range = INTERRUPT_CONTROLLER
        .read()
        .as_ref()
        .as_ref()
        .map(|ctrl| ctrl.irq_range());

    let Some((min, max)) = range else {
        log::warn!("Interrupt controller is not yet enabled.");
        return Err("Interrupt controller is not yet enabled.");
    };

    if min <= irq && irq < max {
        let mut handlers = IRQ_HANDLERS.write();
        let entry = handlers.entry(irq);

        match entry {
            Entry::Occupied(_) => {
                log::warn!("IRQ #{irq} is already registered.");
                return Err("IRQ is already registered.");
            }
            Entry::Vacant(ve) => {
                ve.insert((name, func));
            }
        }

        Ok(())
    } else {
        log::warn!("IRQ #{irq} is out of range.");
        Err("IRQ is out of range.")
    }
}

/// Enable the interrupt.
pub fn enable_irq(irq: u16) {
    let (cpu_id, result) = {
        let mut controller = INTERRUPT_CONTROLLER.write();
        let result = match controller.as_mut() {
            Some(ctrl) => ctrl.enable_irq(irq),
            None => Err("Interrupt controller is not yet enabled."),
        };
        (crate::cpu::cpu_id(), result)
        // The controller lock is released here, before logging; see above.
    };

    match result {
        Ok(()) => log::info!("IRQ #{irq} has been enabled on CPU#{cpu_id}."),
        Err(e) => log::warn!("Failed to enable IRQ #{irq}: {e}"),
    }
}

/// Disable the interrupt.
pub fn disable_irq(irq: u16) {
    let (cpu_id, result) = {
        let mut controller = INTERRUPT_CONTROLLER.write();
        let result = match controller.as_mut() {
            Some(ctrl) => ctrl.disable_irq(irq),
            None => Err("Interrupt controller is not yet enabled."),
        };
        (crate::cpu::cpu_id(), result)
        // The controller lock is released here, before logging; see above.
    };

    match result {
        Ok(()) => log::info!("IRQ #{irq} has been disabled on CPU#{cpu_id}."),
        Err(e) => log::warn!("Failed to disable IRQ #{irq}: {e}"),
    }
}

/// Send an inter-process interrupt to `target` CPU.
///
/// The caller must not log the error if it may be called by the logger; see the
/// comment at `INTERRUPT_CONTROLLER`.
pub fn send_ipi(irq: u16, target: u32) -> Result<(), &'static str> {
    let mut controller = INTERRUPT_CONTROLLER.write();
    match controller.as_mut() {
        Some(ctrl) => ctrl.send_ipi(irq, target),
        None => Err("Interrupt controller is not yet enabled."),
    }
}

/// Send an inter-process interrupt to all CPUs.
///
/// The caller must not log the error if it may be called by the logger; see the
/// comment at `INTERRUPT_CONTROLLER`.
pub fn send_ipi_broadcast(irq: u16) -> Result<(), &'static str> {
    let mut controller = INTERRUPT_CONTROLLER.write();
    match controller.as_mut() {
        Some(ctrl) => ctrl.send_ipi_broadcast(irq),
        None => Err("Interrupt controller is not yet enabled."),
    }
}

/// Send an inter-process interrupt to all CPUs except the sender CPU.
///
/// The caller must not log the error if it may be called by the logger; see the
/// comment at `INTERRUPT_CONTROLLER`.
pub fn send_ipi_broadcast_without_self(irq: u16) -> Result<(), &'static str> {
    let mut controller = INTERRUPT_CONTROLLER.write();
    match controller.as_mut() {
        Some(ctrl) => ctrl.send_ipi_broadcast_without_self(irq),
        None => Err("Interrupt controller is not yet enabled."),
    }
}

/// Register an interrupt handler for PCIe MSI or MSI-X  interrupt.
///
/// This returns an IRQ object, which can be used to enable or disable the interrupt.
/// When dropping the IRQ object, the interrupt will be disabled and the handler will be removed.
pub fn register_handler_pcie_msi<F>(
    name: Cow<'static, str>,
    func: Box<F>,
    segment_number: usize,
    target: u32,
    message_data: &mut u32,
    message_address: &mut u32,
    message_address_upper: Option<&mut u32>,
) -> Result<IRQ, &'static str>
where
    F: Fn(u16) + Send + Sync + 'static,
{
    // Lock order: `IRQ_HANDLERS` first, then `INTERRUPT_CONTROLLER` (see above).
    // A read lock on the controller is enough: `irq_range_for_pnp` and
    // `set_pcie_msi` take `&self`, and waiting for the write lock here would
    // stall every CPU that takes an IRQ meanwhile behind the pending
    // `IRQ_HANDLERS` writer.
    let mut handlers = IRQ_HANDLERS.write();
    let controller = INTERRUPT_CONTROLLER.read();

    let Some(ctrl) = controller.as_ref() else {
        // Release the locks before logging; see above.
        drop(controller);
        drop(handlers);
        log::warn!("Interrupt controller is not yet enabled.");
        return Err("Interrupt controller is not yet enabled.");
    };
    let (min, max) = ctrl.irq_range_for_pnp();

    let mut irq = None;
    for i in min..max {
        let entry = handlers.entry(i);

        if let Entry::Vacant(ve) = entry {
            ve.insert((name, func));
            irq = Some(i);
            break;
        }
    }

    let irq = irq.ok_or("There is no vacant IRQ.")?;

    let result = ctrl.set_pcie_msi(
        segment_number,
        target,
        irq,
        message_data,
        message_address,
        message_address_upper,
    );

    if result.is_err() {
        handlers.remove(&irq);
    }

    result
}

/// Handle the pending interrupt request.
/// This function will be used by only x86_64 and called from CPU's interrupt handlers.
#[cfg(feature = "x86")]
pub fn handle_irq(irq: u16) {
    use crate::{heap, unwind::catch_unwind};

    let handlers = IRQ_HANDLERS.read();
    if let Some((name, handler)) = handlers.get(&irq) {
        // Use the primary allocator.
        #[cfg(not(feature = "std"))]
        let _guard = {
            let g = heap::TALLOC.save();
            unsafe { heap::TALLOC.use_primary() };
            g
        };

        let f = || {
            handler(irq);
        };

        if catch_unwind(f).is_err() {
            log::warn!("an interrupt handler has been panicked: name = {name}, irq = {irq}");
        }
    }

    // Because IPIs are edge-trigger,
    // IPI sent during interrupt handlers will be ignored.
    // To notify the interrupt again, we setup a timer.
    crate::cpu::reset_wakeup_timer();
}

/// Handle all pending interrupt requests.
/// This function will be used by only aarch64 and called from CPU's interrupt handlers.
#[cfg(feature = "aarch64")]
pub fn handle_irqs(is_task: bool) {
    use crate::{heap, unwind::catch_unwind};
    use core::mem::transmute;

    let handlers = IRQ_HANDLERS.read();
    let mut need_preemption = false;

    let controller = INTERRUPT_CONTROLLER.read();
    if let Some(ctrl) = controller.as_ref() {
        let iter = ctrl.pending_irqs();
        drop(controller); // unlock

        // Use the primary allocator.
        #[cfg(not(feature = "std"))]
        let _guard = {
            let g = heap::TALLOC.save();
            unsafe { heap::TALLOC.use_primary() };
            g
        };

        for irq in iter {
            if irq == PREEMPT_IRQ.load(Ordering::Relaxed) {
                need_preemption = true;
                continue;
            }

            if let Some((_, handler)) = handlers.get(&irq) {
                if let Err(err) = catch_unwind(|| {
                    handler(irq);
                }) {
                    log::warn!("an interrupt handler has been panicked\n{err:?}");
                }
            }
        }
    }

    // `preemption()` may context-switch this task away; the guard must not be
    // parked on its stack (see the lock order comment at `IRQ_HANDLERS`).
    drop(handlers);

    if need_preemption && is_task {
        let ptr = PREEMPT_FN.load(Ordering::Relaxed);
        let preemption = unsafe { transmute::<*mut (), fn()>(ptr) };
        preemption();
    }

    // Because IPIs are edge-trigger,
    // IPI sent during interrupt handlers will be ignored.
    // To notify the interrupt again, we setup a timer.
    crate::cpu::reset_wakeup_timer();
}

/// Handle preemption.
#[cfg(feature = "x86")]
pub fn handle_preemption() {
    use core::mem::transmute;

    let ptr = PREEMPT_FN.load(Ordering::Relaxed);
    let preemption = unsafe { transmute::<*mut (), fn()>(ptr) };
    preemption();
}

/// Disable interrupts and automatically restored the configuration.
///
/// ```
/// {
///     use awkernel_lib::interrupt::InterruptGuard;
///
///     let _int_guard = InterruptGuard::new();
///     // interrupts are disabled.
/// }
/// // The configuration will be restored here.
/// ```
pub struct InterruptGuard {
    flag: usize,
}

impl Default for InterruptGuard {
    fn default() -> Self {
        Self::new()
    }
}

impl InterruptGuard {
    pub fn new() -> Self {
        let flag = ArchImpl::get_flag();
        ArchImpl::disable();

        Self { flag }
    }
}

impl Drop for InterruptGuard {
    fn drop(&mut self) {
        ArchImpl::set_flag(self.flag);
        if ArchImpl::are_enabled() {
            let voluntary_preemption = VOLUNTARY_PREEMPT_FN.load(Ordering::Relaxed);
            let preemption = unsafe { core::mem::transmute::<*mut (), fn()>(voluntary_preemption) };
            preemption();
        }
    }
}

/// Enable interrupts and automatically restored the configuration.
///
/// ```
/// {
///     use awkernel_lib::interrupt::InterruptEnable;
///
///     let _int_enable = InterruptEnable::new();
///     // interrupts are enabled.
/// }
/// // The configuration will be restored here.
/// ```
pub struct InterruptEnable {
    flag: usize,
}

impl Default for InterruptEnable {
    fn default() -> Self {
        Self::new()
    }
}

impl InterruptEnable {
    #[inline(always)]
    pub fn new() -> Self {
        let flag = ArchImpl::get_flag();
        ArchImpl::enable();

        Self { flag }
    }
}

impl Drop for InterruptEnable {
    fn drop(&mut self) {
        ArchImpl::set_flag(self.flag);
    }
}

/// Enable interrupts.
pub fn enable() {
    ArchImpl::enable();
}

/// Disable interrupts.
pub fn disable() {
    ArchImpl::disable();
}

/// Initialization for non-primary core.
///
/// # Safety
///
/// This function must be called only once from the primary CPU.
pub unsafe fn init_non_primary() {
    let result = {
        let mut controller = INTERRUPT_CONTROLLER.write();
        match controller.as_mut() {
            Some(ctrl) => ctrl.init_non_primary(),
            None => Err("Interrupt controller is not yet enabled."),
        }
        // The controller lock is released here, before logging; see above.
    };

    if let Err(e) = result {
        log::error!("Failed to initialize the interrupt controller: {e}");
    }
}

/// When the interrupt request of `irq` is received,
/// `preemption` will be called.
pub fn set_preempt_irq(irq: u16, preemption: unsafe fn(), voluntary_preemption: unsafe fn()) {
    PREEMPT_IRQ.store(irq, Ordering::Relaxed);
    PREEMPT_FN.store(preemption as *mut (), Ordering::Relaxed);
    VOLUNTARY_PREEMPT_FN.store(voluntary_preemption as *mut (), Ordering::Relaxed);

    awkernel_sync::set_voluntary_preemption_fn(voluntary_preemption);
}

/// Return the IRQ number for preemption.
pub fn get_preempt_irq() -> u16 {
    PREEMPT_IRQ.load(Ordering::Relaxed)
}

/// To wake up a sleeping CPU, interrupt of `irq` is sent.
#[inline(always)]
pub fn set_wakeup_irq(irq: u16) {
    WAKEUP_IRQ.store(irq, Ordering::Relaxed);
}

/// Return the IRQ number for wakeup.
#[inline(always)]
pub fn get_wakeup_irq() -> u16 {
    WAKEUP_IRQ.load(Ordering::Relaxed)
}

/// Check the initialization status of the interrupt module.
pub fn sanity_check() {
    if INTERRUPT_CONTROLLER.read().is_none() {
        log::warn!("interrupt::INTERRUPT_CONTROLLER is not yet initialized.")
    } else {
        log::info!("interrupt::INTERRUPT_CONTROLLER has been initialized.");
    }

    if core::ptr::eq(PREEMPT_FN.load(Ordering::Relaxed), empty as *mut ()) {
        log::warn!("interrupt::PREEMPT_FN is not yet initialized.")
    } else {
        log::info!("interrupt::PREEMPT_FN has been initialized.")
    }
}

/// End of interrupt.
/// This function will be used by only x86_64.
pub fn eoi() {
    {
        let mut controller = INTERRUPT_CONTROLLER.write();
        if let Some(ctrl) = controller.as_mut() {
            ctrl.eoi();
            return;
        }
        // The controller lock is released here, before logging; see above.
    }

    log::warn!("Interrupt controller is not yet enabled.");
}

pub fn are_enabled() -> bool {
    ArchImpl::are_enabled()
}

/// Get interrupt flag state
pub fn get_flag() -> usize {
    ArchImpl::get_flag()
}

/// Set interrupt flag state
pub fn set_flag(flag: usize) {
    ArchImpl::set_flag(flag)
}
