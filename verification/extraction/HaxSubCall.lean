import RustCoreSub
import HaxWriterLoop
import HaxCapture
import HaxStackAuth
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open BlincsViews blake3_servil_core throughput
open ControlFlow


variable {S E : Type}
open blincs.compact BlincsNodes blincs.one_time
variable {H : Usize}

abbrev AddrFn (C : Type) := core.ops.function.Fn C (Usize × Usize) U64
def bindCounter {C : Type} (cc : AddrFn C) (c : C) : CounterCall :=
  ⟨⟨⟨fun _ x => cc.call c x⟩, fun _ x => do
    let v ← cc.call c x
    ok (v,())⟩,fun _ x => cc.call c x⟩

theorem fix_counter {C : Type} (cc : AddrFn C) (c : C) (m : MerkleStack H)
    (p : Seed) (i : Usize) (x : ShortBlock) (w : WriteNode S) (s : S) :
    MerkleStack.push_borrow cc w m (engineFor p) i x c s =
    MerkleStack.push_borrow (bindCounter cc c) w m (engineFor p) i x () s := by
  rfl

theorem shift_index (x h : Usize) (hh : h.val < 16) :
    x >>> h = ok (us (x.val >>> h.val)) := by
  have hv : h.val < UScalarTy.Usize.numBits := by
    change h.val < System.Platform.numBits
    rcases System.Platform.numBits_eq with v|v <;> omega
  simp only [HShiftRight.hShiftRight,UScalar.shiftRight_UScalar,UScalar.shiftRight,hv,↓reduceIte]
  congr 1
  apply UScalar.eq_of_val_eq
  change (x.bv >>> h.val).toNat = (x.val >>> h.val) % 2^UScalarTy.Usize.numBits
  erw [BitVec.toNat_ushiftRight,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
    (Nat.shiftRight_le _ _) x.bv.isLt)]

theorem shift_value (x h : Usize) :
    (us (x.val >>> h.val)).val = x.val >>> h.val :=
  Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) x.bv.isLt)

theorem toggle_index (x : Usize) :
    (x ^^^ 1#usize).val = x.val ^^^ 1 := by
  rw [UScalar.val_xor];rfl

end Blincs.Direct
#print axioms Blincs.Direct.fix_counter
#print axioms Blincs.Direct.shift_index
#print axioms Blincs.Direct.shift_value
#print axioms Blincs.Direct.toggle_index
