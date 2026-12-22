//! Apple Silicon link fixture using a public known-answer vector.
//! The macOS run remains a separate hardware check.
#![no_std]
use blincs::{CompactSignet, IMPRINT_LEN, TOP_CACHE_SLOTS};

#[panic_handler]
fn panic(_: &core::panic::PanicInfo<'_>) -> ! {
    loop {
        core::hint::spin_loop()
    }
}

// Export a single, parameter-free known-answer test.
#[unsafe(no_mangle)]
pub extern "C" fn blincs_known_answer() -> i32 {
    let mut nodes = [[0; 16]; TOP_CACHE_SLOTS];
    let k =
        CompactSignet::from_seed_with_cache_writer(include_bytes!("seed"), |i, x| nodes[i] = *x);
    if k.id().as_bytes() != include_bytes!("pk") {
        return 1;
    }
    let msg = include_bytes!("msg");
    let mut sig = [0; IMPRINT_LEN];
    k.imprint_into(include_bytes!("opt"), msg, |i| nodes[i], &mut sig);
    if &sig != include_bytes!("sig") {
        return 2;
    }
    if k.id().verify_bytes(msg, &sig).is_err() {
        return 3;
    }
    0
}
