import HaxQuadPack
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1
abbrev Ctr4 := Std.Array U64 4#usize

def laneCtr (j i : Nat) := un64 (tForsQuad j 0 i)

def foldCtrs (j : Nat) : Ctr4 :=
  Array.make 4#usize [laneCtr j 0,laneCtr j 1,laneCtr j 2,laneCtr j 3]

theorem quad_bound (j l q : Nat) (hj : j < 2^30) (hl : l < 4) (hq : q < 4) :
    tForsQuad j l q < 2^64 := by
  unfold tForsQuad payForsQuad;omega

theorem quad_ctr (j : U32) (l : U8) (hj : j.val < 2^30) (hl : l.val < 4) :
    t_fors_quad j l 0#u8 = ok (un64 (tForsQuad j.val l.val 0)) := by
  obtain ⟨w,z,r,_⟩ := t_fors_quad_correct (BitVec.ofNat 30 j.val) (BitVec.ofNat 2 l.val)
    (BitVec.ofNat 2 (0#u8).val)
  erw [widened j _ hj,widened l _ hl,widened 0#u8 2 (by decide)] at z
  simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hl,
    show (0#u8).val % 2^2 = 0 by rfl] at r
  rw [z,num_same w _ r]

theorem add_lane (j : Nat) (hj : j < 2^30) (i : U64) (hi : i.val < 4) :
    laneCtr j 0 + i = ok (laneCtr j i.val) := by
  have h : (laneCtr j 0).val = tForsQuad j 0 0 :=
    num_val _ _ (quad_bound _ _ _ hj (by decide) (by decide))
  have v : (laneCtr j 0).val + i.val = tForsQuad j 0 i.val := by
    rw [h,tForsQuad,tForsQuad,payForsQuad,payForsQuad];omega
  rw [checked_add _ _ (by rw [v];exact quad_bound _ _ _ hj (by decide) hi),v]
  rfl

noncomputable def counters4 {R : Type} (j : U32) (k : Ctr4 → RustM R) : RustM R := do
  let b ← t_fors_quad j 0#u8 0#u8
  let i ← b + 1#u64
  let i1 ← b + 2#u64
  let i2 ← b + 3#u64
  k (Array.make 4#usize [b,i,i1,i2])

theorem counters4_ok {R : Type} (j : U32) (k : Ctr4 → RustM R) (hj : j.val < 2^30) :
    counters4 j k = k (foldCtrs j.val) := by
  have f : t_fors_quad j 0#u8 0#u8 = ok (laneCtr j.val 0) := quad_ctr j _ hj (by simp)
  simp only [counters4,f,bind_ok,add_lane j.val hj 1#u64 (by decide),
    add_lane j.val hj 2#u64 (by decide),add_lane j.val hj 3#u64 (by decide)]
  rfl

end Blincs.Direct
#print axioms Blincs.Direct.quad_bound
#print axioms Blincs.Direct.quad_ctr
#print axioms Blincs.Direct.add_lane
#print axioms Blincs.Direct.counters4_ok
