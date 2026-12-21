//! Test-only scalar adapter for the Servil no_std API surface used by BLINCS.
//! All inputs come from public deterministic fixtures. No timing claims.
#![no_std]
#![forbid(unsafe_code)]
pub use blake3::Hash;
pub fn initialize() {}
pub enum Mode<'a> {
    Keyed(&'a [u8; 32]),
}

pub mod convenience {
    use super::*;
    pub struct Hasher(blake3::Hasher);
    impl Hasher {
        pub fn new(Mode::Keyed(k): Mode<'_>, _: Option<()>) -> Self {
            Self(blake3::Hasher::new_keyed(k))
        }
        pub fn update(&mut self, b: &[u8]) {
            self.0.update(b);
        }
        pub fn finalize(&self) -> Hash {
            self.0.finalize()
        }
    }
    pub fn hash_with(Mode::Keyed(k): Mode<'_>, b: &[u8]) -> Hash {
        blake3::keyed_hash(k, b)
    }
}

pub mod throughput {
    use super::*;
    type Node = [u8; 16];
    pub struct TreeHasher([u8; 32]);
    impl TreeHasher {
        pub fn new(Mode::Keyed(k): Mode<'_>) -> Self {
            Self(*k)
        }
        pub fn on_this_core(self) -> Self {
            self
        }
        pub fn compress_at(&self, b: &[u8], t: u64) -> Hash {
            assert!(b.len() <= 64 && t < 1 << 58);
            let mut x = blake3::Hasher::new_keyed(&self.0).update(b).finalize_xof();
            x.set_position(64 * t);
            let mut out = [0; 32];
            x.fill(&mut out);
            Hash::from_bytes(out)
        }
        fn node(&self, b: &[u8], t: u64) -> Node {
            self.compress_at(b, t).as_bytes()[..16].try_into().unwrap()
        }
        pub fn compress_counter_range(&self, b: &[u8], t: u64, out: &mut [[u8; 32]]) {
            for (i, o) in out.iter_mut().enumerate() {
                *o = *self.compress_at(b, t + i as u64).as_bytes()
            }
        }
        pub fn compress_many_at_trunc16<const N: usize>(
            &self,
            inputs: &[[u8; N]],
            ctr: &[u64],
            out: &mut [Node],
        ) {
            assert_eq!(inputs.len(), out.len());
            assert_eq!(ctr.len(), out.len());
            for (i, o) in out.iter_mut().enumerate() {
                *o = self.node(&inputs[i], ctr[i])
            }
        }
        pub fn compress_chains_16_strided_trunc16(
            &self,
            init: &[Node],
            start: u64,
            stride: u32,
            steps: u32,
            out: &mut [Node],
        ) {
            assert_eq!(init.len(), out.len());
            for (i, o) in out.iter_mut().enumerate() {
                *o = init[i];
                for j in 0..steps {
                    *o = self.node(o, start + i as u64 * stride as u64 + j as u64)
                }
            }
        }
        pub fn compress_merkle_path_trunc16(
            &self,
            leaf: &Node,
            path: &[Node],
            mut idx: u32,
            base: u64,
            stride: u64,
        ) -> Node {
            let mut cur = *leaf;
            for (h, sib) in path.iter().enumerate() {
                let pair = if idx & 1 == 0 {
                    [cur, *sib]
                } else {
                    [*sib, cur]
                };
                idx >>= 1;
                cur = self.node(pair.as_flattened(), base + h as u64 * stride + idx as u64)
            }
            cur
        }
        pub fn compress_merkle_paths_trunc16(
            &self,
            records: &[Node],
            width: usize,
            height: usize,
            idx: &[u32],
            leaves: Option<&[u64]>,
            base: &[u64],
            stride: u64,
            out: &mut [Node],
        ) {
            for (i, o) in out.iter_mut().enumerate() {
                let r = &records[i * width..];
                let leaf = if let Some(t) = leaves {
                    self.node(&r[0], t[i])
                } else {
                    r[0]
                };
                *o = self.compress_merkle_path_trunc16(
                    &leaf,
                    &r[1..=height],
                    idx[i],
                    base[i],
                    stride,
                )
            }
        }
    }
}
