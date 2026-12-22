import HaxSub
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

def offsetHash (f : Cache.Hash Node) (base : Nat) : Cache.Hash Node :=
  fun h i => f h ((base >>> h)+i)
def offsetLeaf (leaf : Nat → Node) (base : Nat) : Nat → Node := fun i => leaf (base+i)

theorem shift_aligned (base h : Nat) (al : 2^(h+1) ∣ base) :
    base >>> h = 2*(base >>> (h+1)) := by
  obtain ⟨j,rfl⟩ := al
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
    Nat.mul_div_cancel_left _ (Nat.two_pow_pos _),Nat.pow_succ,Nat.mul_assoc,
    Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]

theorem sibling_aligned (base h t : Nat) (al : 2^(h+1) ∣ base) :
    siblingOf (base+t) h = (base >>> h) + siblingOf t h := by
  have e : (base+t) >>> h = (base >>> h) + (t >>> h) := by
    obtain ⟨j,rfl⟩ : 2^h ∣ base := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) al
    simp only [Nat.shiftRight_eq_div_pow]
    rw [Nat.add_comm,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
      Nat.mul_div_cancel_left _ (Nat.two_pow_pos _),Nat.add_comm]
  simp only [siblingOf,e,shift_aligned base h al,Cache.sibling]
  generalize base >>> (h+1) = j
  generalize t >>> h = i
  split <;> split <;> omega

theorem build_aligned (f : Cache.Hash Node) (leaf : Nat → Node) (base h i : Nat)
    (al : 2^h ∣ base) :
    merkleBuild (offsetHash f base) (offsetLeaf leaf base) h i =
      merkleBuild f leaf h ((base >>> h)+i) := by
  induction h generalizing i with
  | zero => simp [merkleBuild,offsetLeaf]
  | succ h ih =>
    have e : 2^h ∣ base := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) al
    rw [merkleBuild,merkleBuild,offsetHash,ih _ e,ih _ e,shift_aligned base h al]
    congr 2 <;> omega

theorem path_aligned (f : Cache.Hash Node) (leaf : Nat → Node) (base d t : Nat)
    (al : 2^d ∣ base) :
    merkleAuth (offsetHash f base) (offsetLeaf leaf base) d t =
      merkleAuth f leaf d (base+t) := by
  apply List.ext_getElem?
  intro h
  by_cases hh : h < d
  · rw [auth_slot _ _ _ _ _ hh,auth_slot _ _ _ _ _ hh,
      sibling_aligned base h t (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) al),
      build_aligned f leaf base h _ (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) al)]
  rw [List.getElem?_eq_none (by rw [merkleAuth,merkleAuthFrom_length];omega),
    List.getElem?_eq_none (by rw [merkleAuth,merkleAuthFrom_length];omega)]

end Blincs.Direct
#print axioms Blincs.Direct.shift_aligned
#print axioms Blincs.Direct.sibling_aligned
#print axioms Blincs.Direct.build_aligned
#print axioms Blincs.Direct.path_aligned
