import HaxFSignJob
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open BlincsViews blake3_servil_core throughput
open ControlFlow


variable {S E : Type}
open blincs.compact BlincsNodes blincs.one_time
variable {H : Usize}
open blincs.few_time

def FSign.raw4 (u : FSign) (q : Nat) (i : Fin 4) := shortOf (u.raw (q*4+i.val))
def FSign.leaf4 (u : FSign) (q : Nat) (i : Fin 4) := shortOf (u.leaf (q*4+i.val))
def FSign.ctr (u : FSign) (q : Nat) :=
  un64 (tForsLeaf u.j.val u.i.val (q*4))

theorem four_list (x : Fin 4 → ShortBlock) : List.ofFn x = fourNodes x := by
  simp only [List.ofFn_succ,List.ofFn_zero];rfl

theorem sign_secrets (u : FSign) (q : Nat) (hq : q < 512) (out : Slice ShortBlock)
    (size : out.val.length = 4) :
    ∃ v, u.sk.fors_prf_range_core u.j u.t (num .U16 (q*2)) out = ok v ∧
      v.val = fourNodes (u.raw4 q) := by
  let b := num .U16 (q*2)
  have ht : u.t.val < 2^4 := by rw [sign_tree];exact u.i.isLt
  have hb : b.val = q*2 := num_val _ _ (show q*2 < 65536 by omega)
  have hi : b.val < 2^10 := by omega
  have d : (BitVec.ofNat 10 b.val).toNat = q*2 := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hi,hb]
  obtain ⟨v,h,len,all⟩ := compact_fors_group u.sk (BitVec.ofNat 30 u.j.val)
    (BitVec.ofNat 4 u.t.val) (BitVec.ofNat 10 b.val) (by rw [d];omega) out size
  erw [widened u.j _ u.hj,widened u.t _ ht,widened b _ hi] at h
  refine ⟨v,h,?_⟩
  rw [← four_list]
  apply List.ext_getElem (by rw [len,List.length_ofFn])
  intro k hv hx
  obtain ⟨x,e,eq⟩ := all ⟨k,by omega⟩
  simp only [List.getElem?_eq_getElem hv,Option.some.injEq] at e
  rw [e,List.getElem_ofFn,← short_inverse x,eq]
  unfold FSign.raw4 FSign.raw
  congr 2
  · rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt u.hj]
  · apply Fin.ext
    change (BitVec.ofNat 4 u.t.val).toNat = u.i.val
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt ht,sign_tree]
  · rw [d];omega

theorem sign_leaf_ctr (u : FSign) (q : Nat) (hq : q < 512) :
    t_fors_leaf u.j u.t (num .U16 (q*4)) = ok (u.ctr q) ∧
      (u.ctr q).val = tForsLeaf u.j.val u.i.val (q*4) := by
  let b := num .U16 (q*4)
  have ht : u.t.val < 2^4 := by rw [sign_tree];exact u.i.isLt
  have hb : b.val = q*4 := num_val _ _ (show q*4 < 65536 by omega)
  have hi : b.val < 2^11 := by omega
  obtain ⟨v,h,eq,_⟩ := t_fors_leaf_correct (BitVec.ofNat 30 u.j.val)
    (BitVec.ofNat 4 u.t.val) (BitVec.ofNat 11 b.val)
  erw [widened u.j _ u.hj,widened u.t _ ht,widened b _ hi] at h
  simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt u.hj,Nat.mod_eq_of_lt ht,
    Nat.mod_eq_of_lt hi] at eq
  rw [hb,sign_tree] at eq
  have same : v = u.ctr q := num_same v (tForsLeaf u.j.val u.i.val (q*4)) eq
  rw [← same]
  exact ⟨h,eq⟩

theorem sign_leaf_lane (u : FSign) (q : Nat) (hq : q < 512) (i : Fin 4) :
    (keyed u.p).chain (u.ctr q) 1#u32 i.val 1 (u.raw4 q i) = u.leaf4 q i := by
  have addr : (BlincsViews.offset (u.ctr q) (i.val*(1#u32).val+0)).val =
      tForsLeaf u.j.val u.i.val (q*4+i.val) := by
    apply offset_exact
    · rw [(sign_leaf_ctr u q hq).2,show (1#u32).val = 1 by rfl]
      unfold tForsLeaf payForsLeaf;omega
    have := u.hj
    unfold tForsLeaf payForsLeaf;omega
  have e (x : ShortBlock) :
      nodeOf ((keyed u.p).chain (u.ctr q) 1#u32 i.val 1 x) =
        suite.forsLeaf u.p u.j.val u.i.val (q*4+i.val) (nodeOf x) := by
    rw [TreeHasher.chain,chainIter,chainIter]
    simp only [keyed,first_half,addr]
    rfl
  rw [← short_inverse ((keyed u.p).chain _ _ _ _ _),e,FSign.raw4,short_value]
  rfl

end Blincs.Direct
#print axioms Blincs.Direct.four_list
#print axioms Blincs.Direct.sign_secrets
#print axioms Blincs.Direct.sign_leaf_ctr
#print axioms Blincs.Direct.sign_leaf_lane
