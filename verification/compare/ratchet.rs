
// Added only in a temporary test copy of src/randomness.rs.
// Inputs, initial keys and OS byte strings are public deterministic fixtures.
#[cfg(test)]
#[test]
fn public_trace() {
    let root = std::path::PathBuf::from(std::env::var_os("BLINCS_PUBLIC_TRACE").unwrap());
    for f in std::fs::read_dir(&root).unwrap() {
        let path = f.unwrap().path();
        if path.extension().unwrap() != "in" {
            continue;
        }
        let bytes = std::fs::read(&path).unwrap();
        let start = u64::from_le_bytes(bytes[..8].try_into().unwrap());
        let rng = Randomness::from_keys_at(
            bytes[8..40].try_into().unwrap(),
            bytes[40..72].try_into().unwrap(),
            start,
        );
        let mut log = Vec::new();
        assert_eq!((bytes.len() - 72) % 65, 0);
        for record in bytes[72..].chunks_exact(65) {
            let a = record[1..33].try_into().unwrap();
            let b = record[33..65].try_into().unwrap();
            let exhausted = rng.state.lock().unwrap().count == u64::MAX;
            let res = std::panic::catch_unwind(|| match record[0] {
                0 => rng.draw_with_os(Ok(a)).to_vec(),
                1 => rng.draw_for_keygen_64_with_os(a, b).to_vec(),
                2 => {
                    rng.mix_entropy(&a);
                    vec![]
                }
                _ => unreachable!(),
            });
            if exhausted {
                let err = res.unwrap_err();
                let text = err.downcast_ref::<String>().map(String::as_str)
                    .or_else(|| err.downcast_ref::<&str>().copied());
                assert!(text.unwrap().contains("randomness draw counter exhausted"));
                log.push(0);
                break;
            }
            let out = res.unwrap();
            log.push(1);
            log.extend_from_slice(&rng.state.lock().unwrap().count.to_le_bytes());
            log.extend_from_slice(&rng.run_key_snapshot());
            log.extend_from_slice(&rng.keygen_key_snapshot());
            log.extend_from_slice(&out);
        }
        std::fs::write(path.with_extension("rust"), log).unwrap();
    }
}
