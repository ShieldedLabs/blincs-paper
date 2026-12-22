import HaxStep
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

noncomputable section
abbrev ShortBlock := Std.Array U8 16#usize
abbrev Masks := U64 × U64 × U64 × U64
abbrev Wide := Slots .U64
abbrev Thin := Slots .U32

/- The Rust macro interleaves the four scans. Keep its continuation
   explicitly, including both checked conversions at each handoff. -/
def beginWords (digest16 : ShortBlock) (k : U64 → U64 → RustM Masks) : RustM Masks := do
  let i ← Array.index_usize digest16 0#usize
  let i1 ← Array.index_usize digest16 1#usize
  let i2 ← Array.index_usize digest16 2#usize
  let i3 ← Array.index_usize digest16 3#usize
  let i4 ← Array.index_usize digest16 4#usize
  let i5 ← Array.index_usize digest16 5#usize
  let i6 ← Array.index_usize digest16 6#usize
  let i7 ← Array.index_usize digest16 7#usize
  let lo ←
    core.num.U64.from_le_bytes
      (Array.make 8#usize [ i, i1, i2, i3, i4, i5, i6, i7 ])
  let i8 ← Array.index_usize digest16 8#usize
  let i9 ← Array.index_usize digest16 9#usize
  let i10 ← Array.index_usize digest16 10#usize
  let i11 ← Array.index_usize digest16 11#usize
  let i12 ← Array.index_usize digest16 12#usize
  let i13 ← Array.index_usize digest16 13#usize
  let i14 ← Array.index_usize digest16 14#usize
  let i15 ← Array.index_usize digest16 15#usize
  let hi ←
    core.num.U64.from_le_bytes
      (Array.make 8#usize [ i8, i9, i10, i11, i12, i13, i14, i15 ])
  k lo hi

def readRanks (lo hi : U64) (k : U64 → U64 → U32 → U32 → RustM Masks) : RustM Masks := do
  let i16 ← 1#u64 <<< 57#i32
  let i17 ← i16 - 1#u64
  let r0 ← lift (lo &&& i17)
  let i18 ← lo >>> 57#i32
  let i19 ← hi <<< 7#i32
  let i20 ← lift (i18 ||| i19)
  let i21 ← 1#u64 <<< 35#i32
  let i22 ← i21 - 1#u64
  let r1 ← lift (i20 &&& i22)
  let i23 ← hi >>> 28#i32
  let i24 ← 1#u64 <<< 24#i32
  let i25 ← i24 - 1#u64
  let i26 ← lift (i23 &&& i25)
  let r ← core.U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from i26
  let r2 ←
    core.result.Result.expect core.num.error.TryFromIntError.Insts.CoreFmtDebug
      r (toStr "24-bit rank")
  let i27 ← hi >>> 52#i32
  let i28 ← 1#u64 <<< 12#i32
  let i29 ← i28 - 1#u64
  let i30 ← lift (i27 &&& i29)
  let r3 ← core.U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from i30
  let r31 ←
    core.result.Result.expect core.num.error.TryFromIntError.Insts.CoreFmtDebug
      r3 (toStr "12-bit rank")
  k r0 r1 r2 r31

def beginScans (r0 r1 : U64) (r2 r31 : U32)
    (k : Wide → Wide → Thin → Thin → RustM Masks) : RustM Masks := do
  let c0 ← INIT_C0
  let c1 ← INIT_C1
  let i31 ← INIT_C2
  let r4 ← core.U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from i31
  let c2 ←
    core.result.Result.expect core.num.error.TryFromIntError.Insts.CoreFmtDebug
      r4 (toStr "C(26,12) < 2^24")
  let i32 ← INIT_C3
  let r5 ← core.U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from i32
  let c3 ←
    core.result.Result.expect core.num.error.TryFromIntError.Insts.CoreFmtDebug
      r5 (toStr "C(14,9) < 2^11")
  k (c0,23#u32,r0,0#u64) (c1,14#u32,r1,0#u64) (c2,12#u32,r2,0#u64) (c3,9#u32,r31,0#u64)

def phase1 : Nat → (Wide → RustM Masks) → Wide → RustM Masks
  | 0, k, s0 => k s0
  | n+1, k, s0 => do
    let (tz, inv) ← odd_inv_u64 (un32 ((40 + (n+1))))
    let (c0, m0, r0, p0) ← cns_step_u64 (un32 ((40 + (n+1)))) tz inv
      s0.1 s0.2.1 s0.2.2.1 s0.2.2.2
    phase1 n k (c0,m0,r0,p0)

def phase2 : Nat → (Wide → Wide → RustM Masks) → Wide → Wide → RustM Masks
  | 0, k, s0, s1 => k s0 s1
  | n+1, k, s0, s1 => do
    let (tz, inv) ← odd_inv_u64 (un32 ((26 + (n+1))))
    let (c0, m0, r0, p0) ← cns_step_u64 (un32 ((26 + (n+1)))) tz inv
      s0.1 s0.2.1 s0.2.2.1 s0.2.2.2
    let (c1, m1, r1, p1) ← cns_step_u64 (un32 ((26 + (n+1)))) tz inv
      s1.1 s1.2.1 s1.2.2.1 s1.2.2.2
    phase2 n k (c0,m0,r0,p0) (c1,m1,r1,p1)

def phase3 : Nat → (Thin → Thin → Thin → RustM Masks) → Thin → Thin → Thin → RustM Masks
  | 0, k, s0, s1, s2 => k s0 s1 s2
  | n+1, k, s0, s1, s2 => do
    let (tz, inv) ← odd_inv_u32 (un32 ((14 + (n+1))))
    let (c0, m0, r0, p0) ← cns_step_u32 (un32 ((14 + (n+1)))) tz inv
      s0.1 s0.2.1 s0.2.2.1 s0.2.2.2
    let (c1, m1, r1, p1) ← cns_step_u32 (un32 ((14 + (n+1)))) tz inv
      s1.1 s1.2.1 s1.2.2.1 s1.2.2.2
    let (c2, m2, r2, p2) ← cns_step_u32 (un32 ((14 + (n+1)))) tz inv
      s2.1 s2.2.1 s2.2.2.1 s2.2.2.2
    phase3 n k (c0,m0,r0,p0) (c1,m1,r1,p1) (c2,m2,r2,p2)

def phase4 : Nat → (Thin → Thin → Thin → Thin → RustM Masks) → Thin → Thin → Thin → Thin → RustM Masks
  | 0, k, s0, s1, s2, s3 => k s0 s1 s2 s3
  | n+1, k, s0, s1, s2, s3 => do
    let (tz, inv) ← odd_inv_u32 (un32 (n+1))
    let (c0, m0, r0, p0) ← cns_step_u32 (un32 (n+1)) tz inv
      s0.1 s0.2.1 s0.2.2.1 s0.2.2.2
    let (c1, m1, r1, p1) ← cns_step_u32 (un32 (n+1)) tz inv
      s1.1 s1.2.1 s1.2.2.1 s1.2.2.2
    let (c2, m2, r2, p2) ← cns_step_u32 (un32 (n+1)) tz inv
      s2.1 s2.2.1 s2.2.2.1 s2.2.2.2
    let (c3, m3, r3, p3) ← cns_step_u32 (un32 (n+1)) tz inv
      s3.1 s3.2.1 s3.2.2.1 s3.2.2.2
    phase4 n k (c0,m0,r0,p0) (c1,m1,r1,p1) (c2,m2,r2,p2) (c3,m3,r3,p3)

def narrowPair (a b : Wide) (k : Thin → Thin → RustM Masks) : RustM Masks := do
  let (c037, m036, r037, pm036) := a
  let (c114, m113, r114, pm113) := b
  let r6 ← core.U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from c037
  let c0s ←
    core.result.Result.expect core.num.error.TryFromIntError.Insts.CoreFmtDebug
      r6 (toStr "c0 < 2^25")
  let r7 ← core.U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from r037
  let r0s ←
    core.result.Result.expect core.num.error.TryFromIntError.Insts.CoreFmtDebug
      r7 (toStr "r0 < 2^25")
  let r8 ← core.U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from c114
  let c1s ←
    core.result.Result.expect core.num.error.TryFromIntError.Insts.CoreFmtDebug
      r8 (toStr "c1 < 2^25")
  let r9 ← core.U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from r114
  let r1s ←
    core.result.Result.expect core.num.error.TryFromIntError.Insts.CoreFmtDebug
      r9 (toStr "r1 < 2^25")
  k (c0s,m036,r0s,pm036) (c1s,m113,r1s,pm113)

def lastBits (a b c d : Thin) : RustM Masks := do
  let (_,m062,_,pm062) := a
  let (_,m139,_,pm139) := b
  let (_,m225,_,pm225) := c
  let (_,m313,_,pm313) := d
  let i159 ← core.U64.Insts.CoreConvertFromBool.from (m062 > 0#u32)
  let pm063 ← lift (pm062 ||| i159)
  let i160 ← core.U64.Insts.CoreConvertFromBool.from (m139 > 0#u32)
  let pm140 ← lift (pm139 ||| i160)
  let i161 ← core.U64.Insts.CoreConvertFromBool.from (m225 > 0#u32)
  let pm226 ← lift (pm225 ||| i161)
  let i162 ← core.U64.Insts.CoreConvertFromBool.from (m313 > 0#u32)
  let pm314 ← lift (pm313 ||| i162)
  ok (pm063, pm140, pm226, pm314)

def schedule (a b : Wide) (c d : Thin) : RustM Masks :=
  phase1 23 (fun a =>
    phase2 14 (fun a b =>
      narrowPair a b fun a b =>
        phase3 12 (fun a b c => phase4 14 lastBits a b c d) a b c) a b) a

def compiledMasks (x : ShortBlock) : RustM Masks :=
  beginWords x fun lo hi => readRanks lo hi fun r0 r1 r2 r3 => beginScans r0 r1 r2 r3 schedule

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem schedule_exact (x : ShortBlock) :
    wots_mt_unrank_masks x = compiledMasks x := by rfl'

end
end Blincs.Direct
#print axioms Blincs.Direct.schedule_exact
