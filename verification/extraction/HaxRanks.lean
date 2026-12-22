import HaxScans
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096


theorem ranks_raw (lo hi : U64) (k : U64 → U64 → U32 → U32 → RustM Masks) :
    readRanks lo hi k =
      k ⟨lo.bv &&& (144115188075855871 : BitVec 64)⟩
        ⟨((lo.bv >>> (57 : Nat)) ||| (hi.bv <<< (7 : Nat))) &&& (34359738367 : BitVec 64)⟩
        ⟨((hi.bv >>> (28 : Nat)) &&& 16777215).setWidth 32⟩
        ⟨((hi.bv >>> (52 : Nat)) &&& 4095).setWidth 32⟩ := by
  have cond (x : U64) (m : Nat) (h : (2:Nat)^m ≤ 2^32) :
      (UScalar.mk (ty:=.U64) (x.bv &&& BitVec.ofNat 64 (2^m-1))).val < 2^32 := by
    change (x.bv &&& BitVec.ofNat 64 (2^m-1)).toNat < _
    rw [BitVec.toNat_and,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
      Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos m)) h
  have b2 := cond ⟨hi.bv >>> (28 : Nat)⟩ 24 (by decide)
  have b3 := cond ⟨hi.bv >>> (52 : Nat)⟩ 12 (by decide)
  simp only [readRanks,bind_ok,lift,
    show 1#u64 <<< 57#i32 = ok 144115188075855872#u64 by rfl,
    show 144115188075855872#u64 - 1#u64 = ok 144115188075855871#u64 by rfl,
    show 1#u64 <<< 35#i32 = ok 34359738368#u64 by rfl,
    show 34359738368#u64 - 1#u64 = ok 34359738367#u64 by rfl,
    show 1#u64 <<< 24#i32 = ok 16777216#u64 by rfl,
    show 16777216#u64 - 1#u64 = ok 16777215#u64 by rfl,
    show 1#u64 <<< 12#i32 = ok 4096#u64 by rfl,
    show 4096#u64 - 1#u64 = ok 4095#u64 by rfl,
    show lo >>> 57#i32 = ok (show U64 from ⟨lo.bv >>> (57 : Nat)⟩) by rfl,
    show hi <<< 7#i32 = ok (show U64 from ⟨hi.bv <<< (7 : Nat)⟩) by rfl,
    show hi >>> 28#i32 = ok (show U64 from ⟨hi.bv >>> (28 : Nat)⟩) by rfl,
    show hi >>> 52#i32 = ok (show U64 from ⟨hi.bv >>> (52 : Nat)⟩) by rfl]
  erw [check32 _ b2,check32 _ b3]
  simp only [bind_ok,core.result.Result.expect]
  rfl

theorem ranks_exact (n : Nat) (h : n < 2^128) (k : U64 → U64 → U32 → U32 → RustM Masks) :
    readRanks (un64 n) (un64 (n/2^64)) k =
    k (un64 (n%2^57)) (un64 (n/2^57%2^35)) (un32 (n/2^92%2^24)) (un32 (n/2^116%2^12)) := by
  have a := Cns.split_ok n h
  simp only [Cns.split128,Prod.mk.injEq] at a
  rw [ranks_raw]
  congr 1
  · exact num_same _ _ a.1
  · exact num_same _ _ a.2.1
  · exact num_same _ _ a.2.2.1
  · exact num_same _ _ a.2.2.2

end Blincs.Direct
#print axioms Blincs.Direct.ranks_raw
#print axioms Blincs.Direct.ranks_exact
