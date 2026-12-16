/// Utility for managing requested CPU frequencies and applying the highest request globally.
///
/// This is used for targets where the CPU frequency is managed globally, such as the ARM clock on Raspberry Pi.
#[derive(Debug)]
#[repr(transparent)]
pub struct FrequencyPool<const N: usize> {
    /// Array of requested CPU frequencies, indexed by CPU ID.
    frequencies: [u64; N],
}

impl<const N: usize> FrequencyPool<N> {
    /// Creates a new `FrequencyPool` instance with all frequencies initialized to zero.
    #[inline]
    pub const fn new() -> Self {
        Self {
            frequencies: [0; N],
        }
    }

    /// Sets the frequency for a specific CPU and returns the highest frequency among all CPUs.
    #[inline]
    pub fn set(&mut self, cpu_id: usize, freq: u64) -> Option<u64> {
        self.frequencies.get_mut(cpu_id).map(|f| *f = freq)?;
        self.frequencies.iter().max().copied()
    }
}

impl<const N: usize> Default for FrequencyPool<N> {
    fn default() -> Self {
        Self::new()
    }
}
