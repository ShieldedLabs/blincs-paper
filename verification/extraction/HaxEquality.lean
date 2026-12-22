import HaxPair
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open blake3_servil_core

theorem hash_result (a b : Input) :
    (do let h ← Hash.from_bytes a
        Hash.Insts.CoreCmpPartialEqArrayU832.eq h b) = ok (decide (a.val = b.val)) := by
  simp only [Hash.from_bytes,bind_ok,Hash.Insts.CoreCmpPartialEqArrayU832.eq]

theorem compact_eq_exact (a b : ShortBlock) :
    ct_eq_16 a b = (do
      let x ← core.array.repeat 32#usize core.U8.Insts.CoreCloneClone 0#u8
      place x a 0#usize 16#usize fun ax =>
        place x b 0#usize 16#usize fun bx => do
          let h ← Hash.from_bytes ax
          Hash.Insts.CoreCmpPartialEqArrayU832.eq h bx) := by
  rw [ct_eq_16,N.eq_def]
  rfl'

theorem ct_eq_16_correct (a b : ShortBlock) :
    ct_eq_16 a b = ok (decide (a.val = b.val)) := by
  let x : Input := Array.repeat 32#usize 0#u8
  let k := fun ax bx : Input => do
    let h ← Hash.from_bytes ax
    Hash.Insts.CoreCmpPartialEqArrayU832.eq h bx
  obtain ⟨p,e,t⟩ := place_rule x a 0#usize 16#usize
    (fun ax => place x b 0#usize 16#usize (k ax)) (by simp) (by simp)
  obtain ⟨q,f,u⟩ := place_rule x b 0#usize 16#usize (k p) (by simp) (by simp)
  simp only [compact_eq_exact,new_buf,bind_ok]
  erw [e,f]
  unfold k
  simp only [Hash.from_bytes,Hash.Insts.CoreCmpPartialEqArrayU832.eq,u]
  simp
  erw [t]
  simp

end Blincs.Direct
#print axioms Blincs.Direct.hash_result
#print axioms Blincs.Direct.compact_eq_exact
#print axioms Blincs.Direct.ct_eq_16_correct
