#![cfg_attr(not(feature = "std"), no_std)]
#![no_main]

extern crate alloc;

use alloc::borrow::Cow;

#[awkernel::main]
async fn main() -> Result<(), Cow<'static, str>> {
    match () {
        #[cfg(not(feature = "dvfs"))]
        _ => awkernel_userland::run().await,
        #[cfg(feature = "dvfs")]
        _ => match awkernel_async_lib::dvfs::get_min_cpu_freq() {
            Ok(min_freq) => awkernel_userland::run_with_freq(min_freq).await,
            Err(_) => {
                log::warn!("Failed to get minimum CPU frequency. Using default frequency.");
                awkernel_userland::run().await
            }
        },
    }
}
