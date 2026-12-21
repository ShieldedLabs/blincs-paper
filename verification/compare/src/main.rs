//! Public, deterministic fixtures for compact signing and both verifier routes.
use blincs::{CompactSignet, IMPRINT_LEN, Imprint, SignetId, Sink, TOP_CACHE_SLOTS};
use std::{cell::Cell, env, fs, io::Read};

fn produce(mut src: &[u8], sink: &mut Sink<'_>, mut state: u32) {
    // Deterministic scheduling only. Each pass can have different chunk boundaries.
    while !src.is_empty() {
        state = state.wrapping_mul(1664525).wrapping_add(1013904223);
        let (a, b) = src.split_at(src.len().min(1 + (state as usize % 1031)));
        sink.update(a);
        sink.update(&[]);
        src = b;
    }
}

fn read_plan() -> Vec<usize> {
    let mut plan = vec![32];
    plan.extend([16; 16 * 12]);
    for height in [8, 8, 14] {
        plan.extend([256; 4]);
        plan.extend(vec![16; height]);
    }
    assert_eq!(plan.len(), 235);
    assert_eq!(plan.iter().sum::<usize>(), IMPRINT_LEN);
    plan
}

fn main() {
    let mut args = env::args().skip(1);
    let mut read = || fs::read(args.next().unwrap()).unwrap();
    let seed: [u8; 64] = read().try_into().unwrap();
    let mut cache = vec![[0; 16]; TOP_CACHE_SLOTS];
    let mut writes = vec![0; TOP_CACHE_SLOTS];
    let key = CompactSignet::from_seed_with_cache_writer(&seed, |i, x| {
        cache[i] = *x;
        writes[i] += 1;
    });
    assert_eq!(writes.len(), 256);
    assert_eq!(writes[0], 0);
    assert!(writes[1..].iter().all(|&n| n == 1));
    assert_eq!(key.id().root(), &cache[1]);
    let restored = CompactSignet::from_seed_and_root(&seed, key.id().root());
    assert_eq!(restored.id().as_bytes(), key.id().as_bytes());
    fs::write("vk", key.id().as_bytes()).unwrap();
    fs::write("cache", cache.as_flattened()).unwrap();
    for (case, dir) in args.enumerate() {
        let msg = fs::read(format!("{dir}/msg")).unwrap();
        let opt = fs::read(format!("{dir}/opt")).unwrap().try_into().unwrap();
        let mut sig = [0u8; IMPRINT_LEN];
        let trace = std::cell::RefCell::new(vec![]);
        key.imprint_into(
            &opt,
            &msg,
            |i| {
                trace.borrow_mut().push(i);
                cache[i]
            },
            &mut sig,
        );
        let reads = trace.into_inner();
        assert_eq!(reads.len(), 9);
        assert_eq!(reads[0], 1);
        assert!((128..256).contains(&reads[1]));
        for (h, &slot) in reads[2..].iter().enumerate() {
            assert_eq!(slot, (reads[1] >> h) ^ 1);
        }
        fs::write(
            format!("{dir}/reads"),
            reads
                .iter()
                .map(|i| u8::try_from(*i).unwrap())
                .collect::<Vec<_>>(),
        )
        .unwrap();
        fs::write(format!("{dir}/sig"), sig).unwrap();
        let mut other = [0u8; IMPRINT_LEN];
        let passes = Cell::new(0);
        restored
            .imprint_with_into(
                &opt,
                |sink| {
                    produce(&msg, sink, case as u32 + passes.get());
                    passes.set(passes.get() + 1);
                    Ok::<(), ()>(())
                },
                |i| cache[i],
                &mut other,
            )
            .unwrap();
        assert_eq!(passes.get(), 2);
        assert_eq!(sig, other);
        let id = SignetId::from_bytes(key.id().as_bytes());
        id.verify_bytes(&msg, &sig).unwrap();
        id.verify_with(&Imprint::from_bytes(&sig), |sink| {
            produce(&msg, sink, case as u32 + 2);
            Ok::<(), ()>(())
        })
        .unwrap();
        let mut framed = sig.to_vec();
        framed.extend([0xae, 0xeb, 0x13]);
        let mut r = &framed[..];
        let mut sizes = vec![];
        id.verify_streaming(
            |b| {
                sizes.push(b.len());
                r.read_exact(b)
            },
            |sink| {
                produce(&msg, sink, case as u32 + 3);
                Ok::<(), ()>(())
            },
        )
        .unwrap();
        assert_eq!(sizes, read_plan());
        assert_eq!(r, &[0xae, 0xeb, 0x13]);
        let mut short = &sig[..IMPRINT_LEN - 1];
        assert!(
            id.verify_streaming(
                |b| short.read_exact(b),
                |sink| {
                    sink.update(&msg);
                    Ok::<(), ()>(())
                },
            )
            .is_err()
        );
    }
}
