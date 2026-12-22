import HaxSubWrite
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

theorem auth_slot (f : Cache.Hash Node) (leaf : Nat → Node) (d t h : Nat) (hh : h < d) :
    (merkleAuth f leaf d t)[h]? = some (merkleBuild f leaf h (siblingOf t h)) := by
  let r := d-h-1
  change (merkleAuthFrom f leaf 0 d t)[h]? = _
  rw [show d = h+(r+1) by omega,Cache.path_split,List.getElem?_append_right
      (by rw [merkleAuthFrom_length]),merkleAuthFrom_length,Nat.sub_self,Nat.zero_add,
      merkleAuthFrom,siblingOf,Cache.sibling,Nat.shiftRight_eq_div_pow]
  rfl

theorem sibling_bound (d t h : Nat) (lim : t < 2^d) (hh : h < d) :
    siblingOf t h < 2^(d-h) := by
  have hi : t >>> h < 2^(d-h) := by
    rw [Nat.shiftRight_eq_div_pow,Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),
      ← Nat.pow_add,Nat.sub_add_cancel (by omega)]
    exact lim
  rw [show d-h = d-h-1+1 by omega,Nat.pow_succ] at hi ⊢
  rw [siblingOf,Cache.sibling]
  have := Nat.two_pow_pos (d-h-1)
  generalize t >>> h = i at hi ⊢
  split <;> omega

theorem recorded_auth (p : Seed) (a : Address) (f : Cache.Hash Node)
    (contract : ParentContract p a f H.val) (limit : H.val ≤ 16)
    (leaf : Nat → Node) (t : Usize) (s : Sibs H) (idx : t.val < 2^H.val) :
    (recordSiblings t s (built p a H leaf (2^H.val)).events).val =
      (merkleAuth f leaf H.val t.val).map shortOf := by
  apply List.ext_getElem?
  intro h
  by_cases hh : h < H.val
  · rw [record_slot _ _ _ _ hh,complete_once p a f contract limit leaf h _
      (by omega) (sibling_bound _ _ _ idx hh),List.getElem?_map,auth_slot _ _ _ _ _ hh]
    rfl
  rw [List.getElem?_eq_none (by rw [Array.property];omega),List.getElem?_eq_none
    (by rw [List.length_map,merkleAuth,merkleAuthFrom_length];omega)]

end Blincs.Direct
#print axioms Blincs.Direct.auth_slot
#print axioms Blincs.Direct.sibling_bound
#print axioms Blincs.Direct.recorded_auth
