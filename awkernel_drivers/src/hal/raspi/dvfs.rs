//! DVFS for Raspberry Pi, backed by the firmware mailbox ARM clock.
//!
//! The ARM clock is shared by all cores. Each CPU requests a frequency, and the
//! highest request is applied globally. Uninitialized CPUs have no request.

use crate::{
    freq_pool::FrequencyPool,
    ic::raspi::{
        clock::{self, ClockId},
        mbox::Error as MboxError,
    },
};
use awkernel_lib::{
    cpu,
    dvfs::{Dvfs, Error, Result},
    impl_dvfs,
    sync::mutex::{MCSNode, Mutex},
};

const RASPI_N_CPUS: usize = 4;

static REQUESTED_FREQS: Mutex<FrequencyPool<RASPI_N_CPUS>> = Mutex::new(FrequencyPool::new());

impl From<MboxError> for Error {
    fn from(e: MboxError) -> Self {
        match e {
            MboxError::DoesNotExist => Self::NotSupported,
            MboxError::InvalidAddress | MboxError::BufferTooLarge => Self::InvalidArgument,
            _ => Self::InternalError,
        }
    }
}

pub struct RaspiDvfs;

impl Dvfs for RaspiDvfs {
    unsafe fn cpu_init(_cpu_id: usize) -> Result<()> {
        Self::set_min_cpu_freq()
    }

    fn set_cpu_freq(freq: u64) -> Result<()> {
        // Ensure the requested frequency fits in a u32, as required by the mailbox interface.
        if u32::try_from(freq).is_err() {
            return Err(Error::InvalidArgument);
        }
        let cpu_id = cpu::cpu_id();
        let mut node = MCSNode::new();
        let mut requests = REQUESTED_FREQS.lock(&mut node);
        let max_freq = requests.set(cpu_id, freq).ok_or(Error::InternalError)?;
        unsafe { Self::set_global_freq(max_freq) }
    }

    /// Sets the ARM clock, which is shared by all cores. The effect is global.
    unsafe fn set_global_freq(freq: u64) -> Result<()> {
        let hz = u32::try_from(freq).map_err(|_| Error::InvalidArgument)?;
        clock::set_clock_rate_hz(ClockId::Arm, hz, true)
            .map(|_| ())
            .map_err(Into::into)
    }

    fn get_max_cpu_freq() -> Result<u64> {
        clock::get_max_clock_rate_hz(ClockId::Arm)
            .map(u64::from)
            .map_err(Into::into)
    }

    fn get_min_cpu_freq() -> Result<u64> {
        clock::get_min_clock_rate_hz(ClockId::Arm)
            .map(u64::from)
            .map_err(Into::into)
    }

    fn get_curr_cpu_freq() -> Result<u64> {
        clock::get_clock_rate_hz(ClockId::Arm)
            .map(u64::from)
            .map_err(Into::into)
    }
}

// Override default implementation of DVFS functions with the RaspiDvfs implementation.
impl_dvfs!(RaspiDvfs);
