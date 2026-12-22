import HaxCaptureStep
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open BlincsViews blake3_servil_core throughput
open blincs.one_time
open ControlFlow

def nodes4 (a : Intermediate) (i : Fin 4) : ShortBlock :=
  a.val[i.val]'(by rw [a.property];exact i.isLt)

theorem nodes_four (a : Intermediate) : a.val = fourNodes (nodes4 a) := by
  apply List.ext_getElem?;intro i
  by_cases h : i < 4
  · have g := four_at (nodes4 a) ⟨i,h⟩
    rw [List.getElem?_eq_getElem (by rw [a.property];exact h)];exact g.symm
  · rw [List.getElem?_eq_none (by rw [a.property];exact Nat.le_of_not_lt h),
      List.getElem?_eq_none (by exact Nat.le_of_not_lt h)]

theorem capture_init (u : Capture) (q : Fin 16) (a : Intermediate) :
    ∃ t, u.sk.wots_prf_range_core u.a.l u.a.t u.a.b (un8 (q.val*2)) a.to_slice = ok t ∧
      HoldsGroup u q 0 (a.from_slice t) := by
  obtain ⟨t,h,len,all⟩ := wots_seed_group u.a u.sk q a.to_slice (by rw [arr_val,a.property];rfl)
  refine ⟨t,by rw [wots_range_modes,h],?_⟩
  intro i
  obtain ⟨x,e,z⟩ := all i
  exact ⟨x,by rw [Array.from_slice_val a t len,e],z⟩

theorem capture_final (u : Capture) (q : Fin 16) (a : Intermediate)
    (data : HoldsGroup u q 4 a) :
    ∃ b z, core.slice.SliceArray.as_flattened a.to_slice = ok b ∧
      HashEngine.compress_at_n (engineFor u.p) b (u.a.ctr 0 q.val) = ok z ∧
      nodeOf z = u.a.lowNode u.sk u.p q := by
  let y := nodes4 a
  have h : ∀ i, nodeOf (y i) = u.a.tip u.sk u.p (chainNo q i) := by
    intro i
    obtain ⟨x,e,z⟩ := data i
    rw [nodes_four a,four_at,Option.some.injEq] at e
    subst x;exact z
  have flat : ∃ b, core.slice.SliceArray.as_flattened a.to_slice = ok b ∧
      b.val = wire16 (fourNodes y) := by
    rw [core.slice.SliceArray.as_flattened,arr_val,nodes_four a]
    exact checked_ok _ (by change (wire16 _).length ≤ _;rw [wire16_len];simp [fourNodes])
  obtain ⟨b,f,v⟩ := flat
  obtain ⟨z,e,r⟩ := wots_quad_call u.a u.p 0 _ (by decide) q.isLt b y v
  refine ⟨b,z,f,e,?_⟩
  rw [r,h,h,h,h];rfl

theorem capture_last (u : Capture) (v : Dig) (hv : v.val.map UScalar.val = wotsMtBytes u.msg)
    (q : Fin 16) (g : Usize) (hg : g.val = q.val)
    (a : Intermediate) (data : HoldsGroup u q 4 a)
    (s : Slice U8) (h : Captured u q.val 4 0 s) :
    ∃ t, wots_sign_capture_single_loop0_loop1 (sharedIt a.to_slice) s v g = ok t ∧
      Captured u (q.val+1) 0 0 t := by
  obtain ⟨t,e,d⟩ := capture_four u v hv q g hg 4 le_rfl 0#u8 rfl a data s h
  exact ⟨t,by rw [last_scan,e],captured_group _ _ _ d⟩

end Blincs.Direct
#print axioms Blincs.Direct.nodes_four
#print axioms Blincs.Direct.capture_init
#print axioms Blincs.Direct.capture_final
#print axioms Blincs.Direct.capture_last
