import HaxFSignHash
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
open blincs.few_time

theorem sign_leaf_batch (u : FSign) (q : Nat) (hq : q < 512) (x y : Slice ShortBlock)
    (init : x.val = fourNodes (u.raw4 q)) (size : y.val.length = 4) :
    ∃ z, HashEngine.compress_chains_16_strided (engineFor u.p) x (u.ctr q)
      1#u32 1#u32 y = ok z ∧ z.val = fourNodes (u.leaf4 q) := by
  rw [← four_list] at init
  have sz : x.val.length = 4 := by rw [init,List.length_ofFn]
  have lim : (u.ctr q).val%4+(1#u32).val ≤ 4 := by change _+1 ≤ 4;omega
  obtain ⟨z,e,g⟩ := compress_chains_16_strided_correct u.p x (u.ctr q) 1#u32 1#u32 y
    (sz.trans size.symm) lim
  refine ⟨z,e,?_⟩
  rw [g,stridedResult,← four_list]
  apply List.ext_getElem (by rw [List.length_ofFn,List.length_ofFn,sz])
  intro i h1 h2
  have hi : i < 4 := by rw [List.length_ofFn] at h2;exact h2
  rw [List.getElem_ofFn,List.getElem_ofFn]
  have get (b : i < x.val.length) : x.val.get ⟨i,b⟩ = u.raw4 q ⟨i,hi⟩ := by
    simp only [List.get_eq_getElem,init,List.getElem_ofFn]
  rw [get]
  exact sign_leaf_lane u q hq ⟨i,hi⟩

theorem sign_batch (u : FSign) (q : Nat) (hq : q < 512) (w y : Intermediate) :
    ∃ v z, u.sk.fors_prf_range_core u.j u.t (num .U16 (q*2)) w.to_slice = ok v ∧
      (w.from_slice v).to_slice.val = fourNodes (u.raw4 q) ∧
      HashEngine.compress_chains_16_strided (engineFor u.p) (w.from_slice v).to_slice
        (u.ctr q) 1#u32 1#u32 y.to_slice = ok z ∧
      (y.from_slice z).to_slice.val = fourNodes (u.leaf4 q) := by
  obtain ⟨v,h,g⟩ := sign_secrets u q hq w.to_slice (by rw [arr_val,w.property];rfl)
  have e : (w.from_slice v).to_slice.val = fourNodes (u.raw4 q) := by
    rw [arr_val,Array.from_slice_val w v (by rw [g];rfl),g]
  obtain ⟨z,hz,f⟩ := sign_leaf_batch u q hq _ y.to_slice e (by rw [arr_val,y.property];rfl)
  refine ⟨v,z,h,e,hz,?_⟩
  rw [arr_val,Array.from_slice_val y z (by rw [f];rfl),f]

end Blincs.Direct
#print axioms Blincs.Direct.sign_leaf_batch
#print axioms Blincs.Direct.sign_batch
