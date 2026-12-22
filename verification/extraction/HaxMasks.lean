import HaxBlock
import HaxRanks
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample

theorem init0 : INIT_C0 = ok (un64 (choose 63 23)) := by
  rw [INIT_C0]
  exact comb_u64_correct 63 23 (by decide) (by decide) (by decide)

theorem init1 : INIT_C1 = ok (un64 (choose 40 14)) := by
  rw [INIT_C1]
  exact comb_u64_correct 40 14 (by decide) (by decide) (by decide)

theorem init2 : INIT_C2 = ok (un64 (choose 26 12)) := by
  rw [INIT_C2]
  exact comb_u64_correct 26 12 (by decide) (by decide) (by decide)

theorem init3 : INIT_C3 = ok (un64 (choose 14 9)) := by
  rw [INIT_C3]
  exact comb_u64_correct 14 9 (by decide) (by decide) (by decide)

def initial (x m r : Nat) : Bucket := ⟨choose x m,m,r,0⟩
def paperMask (len m r : Nat) : U64 := un64 (Cns.mask (cnsUnrankDesc len m r))

theorem initial_valid (x m r : Nat) (hm : 0 < m) (hb : m ≤ 23)
    (hr : r < choose (x+1) m) : (initial x m r).Valid x :=
  ⟨hb,hr,by exact (ite_eq_left (show m > 0 from hm)).symm⟩

theorem initial_result (x m r : Nat) (hx : x ≤ 63) (hb : m ≤ 23)
    (hr : r < choose (x+1) m) : (initial x m r).done x = paperMask (x+1) m r := by
  simp only [initial,Bucket.done,paperMask,Cns.scan_ok _ _ _ _ hx hb hr (fun _ => rfl),Nat.zero_or]

theorem scans_ok (r0 r1 r2 r3 : Nat) (h0 : r0 < choose 64 23) (h1 : r1 < choose 41 14)
    (h2 : r2 < choose 27 12) (h3 : r3 < choose 15 9) :
    beginScans (un64 r0) (un64 r1) (un32 r2) (un32 r3) schedule =
    ok (paperMask 64 23 r0,paperMask 41 14 r1,paperMask 27 12 r2,paperMask 15 9 r3) := by
  have g := schedule_ok (initial 63 23 r0) (initial 40 14 r1) (initial 26 12 r2) (initial 14 9 r3)
    (initial_valid _ _ _ (by decide) (by decide) h0)
    (initial_valid _ _ _ (by decide) (by decide) h1)
    (initial_valid _ _ _ (by decide) (by decide) h2)
    (initial_valid _ _ _ (by decide) (by decide) h3)
  rw [initial_result 63 23 r0 (by decide) (by decide) h0,
      initial_result 40 14 r1 (by decide) (by decide) h1,
      initial_result 26 12 r2 (by decide) (by decide) h2,
      initial_result 14 9 r3 (by decide) (by decide) h3] at g
  have c2 : choose 26 12 < 2^32 := by decide +kernel
  have c3 : choose 14 9 < 2^32 := by decide +kernel
  simp only [beginScans,init0,init1,init2,init3,bind_ok,shrink _ c2,shrink _ c3,core.result.Result.expect]
  exact g

def paperMasks (n : Nat) : Masks :=
  (paperMask 64 23 (n%2^57),paperMask 41 14 (n/2^57%2^35),
    paperMask 27 12 (n/2^92%2^24),paperMask 15 9 (n/2^116%2^12))

/-- Full translation theorem for the macro-unrolled verifier, from
    raw input bytes through the four checked interleaved CNS scans. -/
theorem wots_mt_unrank_masks_correct (x : ShortBlock) :
    wots_mt_unrank_masks x = ok (paperMasks (bytes16ToNat (nodeOf x))) := by
  obtain ⟨c0,c1,c2,c3,_⟩ := s1_slice_capacities
  rw [schedule_exact,compiledMasks,beginWords_ok,(split_le x).1,(split_le x).2,
    ranks_exact _ (bytes16ToNat_lt _)]
  exact scans_ok _ _ _ _ (Nat.lt_trans (Nat.mod_lt _ (by decide)) c0)
    (Nat.lt_trans (Nat.mod_lt _ (by decide)) c1) (Nat.lt_trans (Nat.mod_lt _ (by decide)) c2)
    (Nat.lt_trans (Nat.mod_lt _ (by decide)) c3)

end Blincs.Direct
#print axioms Blincs.Direct.init0
#print axioms Blincs.Direct.init1
#print axioms Blincs.Direct.init2
#print axioms Blincs.Direct.init3
#print axioms Blincs.Direct.initial_valid
#print axioms Blincs.Direct.initial_result
#print axioms Blincs.Direct.scans_ok
#print axioms Blincs.Direct.wots_mt_unrank_masks_correct
