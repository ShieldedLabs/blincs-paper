//! Deterministic fixture exercise for the unmodified signer and both verifier entry points.
use blincs::{CompactSignet, IMPRINT_LEN, SignetId, TOP_CACHE_SLOTS};
use std::{env, fs, io::Read};
fn main() {
    let mut args = env::args().skip(1);
    let mut read = || fs::read(args.next().unwrap()).unwrap();
    let seed: [u8; 64] = read().try_into().unwrap();
    let mut cache = vec![[0; 16]; TOP_CACHE_SLOTS];
    let key = CompactSignet::from_seed_with_cache_writer(&seed, |i, x| cache[i] = *x);
    fs::write("vk", key.id().as_bytes()).unwrap();
    for dir in args {
        let msg = fs::read(format!("{dir}/msg")).unwrap();
        let opt = fs::read(format!("{dir}/opt")).unwrap().try_into().unwrap();
        let mut sig = [0u8; IMPRINT_LEN];
        key.imprint_into(&opt, &msg, |i| cache[i], &mut sig);
        fs::write(format!("{dir}/sig"), sig).unwrap();
        let id = SignetId::from_bytes(key.id().as_bytes());
        id.verify_bytes(&msg, &sig).unwrap();
        let mut r = &sig[..];
        id.verify_streaming(
            |b| r.read_exact(b),
            |sink| {
                for c in msg.chunks(17) {
                    sink.update(c);
                }
                Ok::<(), ()>(())
            },
        )
        .unwrap();
        assert_eq!(r.len(), 0);
    }
}
