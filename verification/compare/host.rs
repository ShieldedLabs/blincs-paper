// Appended to src/lib.rs only inside an isolated cargo test archive.
// The test OS source accepts public fixture bytes and has no default.
#[cfg(test)]
mod public_host {
    use super::*;
    use std::{
        cell::{Cell, RefCell},
        collections::VecDeque,
        fs,
        path::Path,
    };

    std::thread_local! {
        static INPUTS: RefCell<VecDeque<[u8;32]>> = const {RefCell::new(VecDeque::new())};
    }
    pub(crate) fn read() -> std::io::Result<[u8; 32]> {
        INPUTS.with_borrow_mut(|q| {
            q.pop_front()
                .ok_or_else(|| std::io::Error::other("public queue empty"))
        })
    }
    fn bytes(p: &Path, tag: &str) -> Vec<u8> {
        fs::read(p.join(tag)).unwrap()
    }
    fn seed(p: &Path, tag: &str) -> [u8; 32] {
        bytes(p, tag).try_into().unwrap()
    }
    fn enqueue(p: &Path, tag: &str) {
        INPUTS.with_borrow_mut(|q| q.push_back(seed(p, tag)));
    }
    fn consumed() {
        INPUTS.with_borrow(|q| assert!(q.is_empty()));
    }
    fn state(p: &Path, tag: &str) -> Randomness {
        let v = bytes(p, tag);
        assert_eq!(v.len(), 72);
        Randomness::from_keys_at(
            v[8..40].try_into().unwrap(),
            v[40..].try_into().unwrap(),
            u64::from_le_bytes(v[..8].try_into().unwrap()),
        )
    }
    fn check_state(r: &Randomness, p: &Path, tag: &str) {
        let e = state(p, tag);
        assert_eq!(randomness::fixture_count(r), randomness::fixture_count(&e));
        assert_eq!(r.run_key_snapshot(), e.run_key_snapshot());
        assert_eq!(r.keygen_key_snapshot(), e.keygen_key_snapshot());
        consumed();
    }
    fn deliver(s: &mut Sink<'_>, msg: &[u8], pass: usize) {
        s.update(&[]);
        for b in msg.chunks([1, 65, 1024, 13, 2047, 129, 256][pass % 7]) {
            s.update(b);
        }
        s.update(&[]);
    }
    fn check_signature(key: &Signet, msg: &[u8], sig: &Imprint, p: &Path) {
        assert_eq!(sig.as_bytes().as_slice(), bytes(p, "host"));
        let id = key.id();
        id.verify(msg, sig).unwrap();
        id.verify_bytes(msg, sig.as_bytes()).unwrap();
        id.verify_with(sig, |s| {
            deliver(s, msg, 5);
            Ok::<_, ()>(())
        })
        .unwrap();
        let mut cursor = 0;
        let mut calls = 0;
        id.verify_streaming(
            |b| {
                b.copy_from_slice(&sig.as_bytes()[cursor..cursor + b.len()]);
                cursor += b.len();
                calls += 1;
                Ok::<_, ()>(())
            },
            |s| {
                deliver(s, msg, 2);
                Ok::<_, ()>(())
            },
        )
        .unwrap();
        assert_eq!((cursor, calls), (IMPRINT_LEN, 235));
    }
    fn check_heap(key: &Signet, p: &Path) {
        assert_eq!(key.id().as_bytes().as_slice(), bytes(p, "host-vk"));
        assert_eq!(key.seed().as_slice(), bytes(p, "seed"));
        let table = bytes(p, "host-nodes");
        assert_eq!(table.len(), 32767 * 16);
        for h in 0..=14 {
            for u in 0..1 << (14 - h) {
                let j = ((1 << (14 - h)) + u - 1) * 16;
                assert_eq!(key.top_cache.node(h, u), table[j..j + 16]);
            }
        }
    }
    #[test]
    fn agreement() {
        let root = std::path::PathBuf::from(std::env::var_os("BLINCS_PUBLIC_HOST").unwrap());
        for batch in 0..3 {
            let d = root.join(batch.to_string());
            let num = fs::read_to_string(d.join("count"))
                .unwrap()
                .parse::<usize>()
                .unwrap();
            assert_eq!(num, [3, 16, 11][batch]);
            let key = if batch == 2 {
                let r = Randomness::from_keys_at(seed(&d, "run"), seed(&d, "gen"), 0);
                enqueue(&d, "a");
                enqueue(&d, "b");
                let k = Signet::generate(&r);
                check_state(&r, &d, "after");
                k
            } else {
                Signet::from_seed(&bytes(&d, "seed").try_into().unwrap())
            };
            check_heap(&key, &d);
            for j in 0..num {
                let p = d.join(j.to_string());
                let msg = bytes(&p, "msg");
                let o = seed(&p, "opt");
                let sig = key.imprint_with_opt_rand(&o, &msg);
                check_signature(&key, &msg, &sig, &p);
                let times = Cell::new(0);
                let feed = |s: &mut Sink<'_>| {
                    deliver(s, &msg, j + times.get());
                    times.set(times.get() + 1);
                    Ok::<(), ()>(())
                };
                let (r, digest, x) =
                    content::derive_r_x_from_stream(&key.sk, &key.id, &o, feed).unwrap();
                assert_eq!(times.get(), 2);
                assert_eq!(
                    (r, digest, x),
                    content::derive_r_x_from_slice(&key.sk, &key.id, &o, &msg)
                );
                let streamed = key.sign_from_r_x(&r, &x);
                assert_eq!(streamed.as_bytes(), sig.as_bytes());
                if batch == 2 {
                    let before = || {
                        if j == 0 {
                            state(&d, "after")
                        } else {
                            state(&d.join((j - 1).to_string()), "mix")
                        }
                    };
                    let draw = before();
                    enqueue(&p, "os");
                    assert_eq!(draw.draw(), o);
                    check_state(&draw, &p, "draw");
                    draw.mix_entropy(&digest);
                    check_state(&draw, &p, "mix");
                    let slice = before();
                    enqueue(&p, "os");
                    assert_eq!(key.imprint(&slice, &msg).as_bytes(), sig.as_bytes());
                    check_state(&slice, &p, "mix");
                    let stream = before();
                    enqueue(&p, "os");
                    times.set(0);
                    assert_eq!(
                        key.imprint_with(&stream, feed).unwrap().as_bytes(),
                        sig.as_bytes()
                    );
                    assert_eq!(times.get(), 2);
                    check_state(&stream, &p, "mix");
                    for fail_at in 0..2 {
                        let err = before();
                        let n = Cell::new(0);
                        enqueue(&p, "os");
                        let res = key.imprint_with(&err, |s| {
                            if n.get() == fail_at {
                                return Err(fail_at);
                            }
                            n.set(n.get() + 1);
                            deliver(s, &msg, j);
                            Ok(())
                        });
                        assert!(matches!(res,Err(ImprintError::Producer(v)) if v==fail_at));
                        check_state(&err, &p, "draw");
                    }
                }
            }
        }
    }
}
