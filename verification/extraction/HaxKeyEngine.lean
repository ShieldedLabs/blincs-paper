import RustKeys
import HaxCompare
import BlincsRuntime
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params blake3_servil_core

theorem export_len : blincs_verify.__internal.KEY_LEN = 32#usize := by
  rw [blincs_verify.__internal.KEY_LEN,blincs_verify.KEY_LEN]

theorem ensure_init_correct : ensure_init = ok () := by
  rw [ensure_init,blake3_servil_core.initialize]

theorem ct_eq_32_correct (a b : Input) :
    ct_eq_32 a b = ok (decide (a.val = b.val)) := by
  rw [ct_eq_32];exact hash_result a b

def engineFor (p : Seed) : HashEngine := ⟨keyed p⟩

theorem new_correct (k : Input) (mode : Dispatch) :
    HashEngine.new k mode = ok (engineFor (bytesOf k)) := by
  cases mode <;> simp only [HashEngine.new,throughput.TreeHasher.new,bind_ok,
    throughput.TreeHasher.on_this_core,engineFor]

theorem compress_at_correct (p : Seed) (x : Slice U8) (t : U64) (h : x.val.length ≤ 64) :
    HashEngine.compress_at (engineFor p) x t =
      ok (inputOf (short p (nativeBytes x.val) t.val)) := by
  simp only [HashEngine.compress_at,engineFor,throughput.TreeHasher.compress_at,ite_eq_left h,
    keyed,bind_ok,Hash.as_bytes]

theorem derive_k_salt_correct (sk : SecretKey) (coins : Input) :
    SecretKey.derive_k_salt sk coins =
      ok (inputOf (short (bytesOf sk.sk_prf) (bytesOf coins).val tKdfSalt)) := by
  obtain ⟨t,r,v,_⟩ := t_kdf_salt_correct
  have z := compress_at_correct (bytesOf sk.sk_prf) coins.to_slice t
    (by rw [slice_val,coins.property];simp)
  rw [v,slice_val] at z
  simp only [SecretKey.derive_k_salt,new_correct,bind_ok,core.array.Array.as_slice,
    rust_primitives.slice.array_as_slice,r]
  exact z

theorem from_j_correct (j : U32) :
    ∃ c, HtCoords.from_j j = ok c ∧ c.j.val = j.val % 2^30 ∧
      c.tree.val.map UScalar.val = List.ofFn (htTree (j.val % 2^30)) ∧
      c.leaf.val.map UScalar.val = List.ofFn (htLeaf (j.val % 2^30)) := by
  let k := j &&& 1073741823#u32
  have h : k.val = j.val % 2^30 := by
    rw [UScalar.val_and,show (1073741823#u32).val = 2^30-1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
  obtain ⟨v,e,t,l⟩ := ht_coords_correct k (by rw [h];exact Nat.mod_lt _ (by decide))
  refine ⟨⟨k,v.1,v.2⟩,?_,h,by rw [← h];exact t,by rw [← h];exact l⟩
  simp only [HtCoords.from_j,blincs_verify.__internal.HYPER_MASK,hyper_mask,
    blincs_verify.__internal.ht_coords,lift,bind_ok]
  erw [e,bind_ok]
  rfl

end Blincs.Direct
#print axioms Blincs.Direct.export_len
#print axioms Blincs.Direct.ensure_init_correct
#print axioms Blincs.Direct.ct_eq_32_correct
#print axioms Blincs.Direct.new_correct
#print axioms Blincs.Direct.compress_at_correct
#print axioms Blincs.Direct.derive_k_salt_correct
#print axioms Blincs.Direct.from_j_correct
