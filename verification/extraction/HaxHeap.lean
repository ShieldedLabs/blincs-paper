import RustSigner
import HaxArithmetic
import BlincsCache
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

theorem difference (h : Usize) (hi : h.val ≤ 14) :
    14#usize - h = ok (us (14-h.val)) := by
  change UScalar.sub 14#usize h = _
  unfold UScalar.sub
  rw [show (14#usize).val=14 by simp,ite_eq_right (Nat.not_lt.mpr hi)]
  rfl

theorem heapShift (n : Nat) (h : n ≤ 14) :
    1#usize <<< us n = ok (us (2^n)) := by
  have hb : n < UScalarTy.Usize.numBits := by
    change n < System.Platform.numBits
    rcases System.Platform.numBits_eq with h'|h' <;> omega
  have ht : 2^n < 2^32 := Nat.pow_lt_pow_right (by decide) (by omega)
  simp only [HShiftLeft.hShiftLeft,UScalar.shiftLeft_UScalar,UScalar.shiftLeft,usval _ (by omega : n < 2^32),
    hb,↓reduceIte]
  congr 1
  apply UScalar.eq_of_val_eq
  change ((1#usize).bv <<< n).toNat = _
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,
    show (1#usize).bv.toNat = 1 by change (1#usize).val = 1;simp,Nat.one_mul,
    Nat.mod_eq_of_lt (small ht),usval _ ht]

theorem top_heap_slot_correct (h u : Usize) (hi : h.val ≤ 14) (hu : u.val < 2^(14-h.val)) :
    ∃ q, blincs.params.top_heap_slot h u = ok q ∧
      q.val = Cache.slot h.val u.val ∧ 1 ≤ q.val ∧ q.val < 32768 ∧
      14 - q.val.log2 = h.val ∧ q.val - 2^q.val.log2 = u.val := by
  have he := Cache.slot_decode hi hu
  have hb := Cache.slot_bounds (Nat.zero_le _) hi hu
  have hl : Cache.slot h.val u.val < 2^32 := by omega
  have hw : 2^(14-h.val) < 2^32 := Nat.pow_lt_pow_right (by decide) (by omega)
  rw [blincs.params.top_heap_slot,blincs_verify.__internal.H_L2,H_L2]
  erw [bind_ok,difference h hi,bind_ok,heapShift _ (by omega),bind_ok]
  have hx : (us (2^(14-h.val))).val + u.val = Cache.slot h.val u.val := by
    rw [usval _ hw,Cache.slot,Nat.shiftLeft_eq,Nat.one_mul]
  rw [plus _ _ (by omega),hx]
  exact ⟨_,rfl,by rw [usval _ hl];exact ⟨rfl,hb.1,hb.2,he⟩⟩

end Blincs.Direct
#print axioms Blincs.Direct.difference
#print axioms Blincs.Direct.heapShift
#print axioms Blincs.Direct.top_heap_slot_correct
