import HaxWotsChain
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open BlincsViews blake3_servil_core throughput
open blincs.one_time

def fourNodes (x : Fin 4 → ShortBlock) := [x 0,x 1,x 2,x 3]

theorem strided_four (p : Seed) (x : Slice ShortBlock) (h : x.val.length = 4)
    (t : U64) (steps : U32) :
    ∃ y : Fin 4 → ShortBlock, stridedResult p x t 4#u32 steps = fourNodes y ∧
      ∀ i : Fin 4, ∀ b, x.val[i.val]? = some b →
        y i = (keyed p).chain t 4#u32 i.val steps.val b := by
  let y (i : Fin 4) := (keyed p).chain t 4#u32 i.val steps.val
    (x.val.get ⟨i.val,by rw [h];exact i.isLt⟩)
  have e : stridedResult p x t 4#u32 steps = List.ofFn y := by
    unfold stridedResult
    apply List.ext_getElem (by rw [List.length_ofFn,List.length_ofFn,h])
    intro i hi hj
    rw [List.getElem_ofFn,List.getElem_ofFn]
  refine ⟨y,e.trans ?_,?_⟩
  · simp only [List.ofFn_succ,List.ofFn_zero];rfl
  · intro i b hb
    rw [List.getElem?_eq_getElem (by rw [h];exact i.isLt),Option.some.injEq] at hb
    subst b;rfl

theorem wots_batch (a : WotsAt) (sk : SecretKey) (p : Seed) (q : Fin 16)
    (w o : Intermediate) :
    ∃ v u y, sk.wots_prf_range a.l a.t a.b (un8 (q.val*2)) w.to_slice = ok v ∧
      HashEngine.compress_chains_16_strided (engineFor p) (w.from_slice v).to_slice (a.start q)
        4#u32 4#u32 o.to_slice = ok u ∧ u.val = fourNodes y ∧
      ∀ i, nodeOf (y i) = a.tip sk p (chainNo q i) := by
  obtain ⟨v,h,len,all⟩ := wots_seed_group a sk q w.to_slice (by rw [arr_val,w.property];rfl)
  have e : (w.from_slice v).to_slice.val = v.val := by
    rw [arr_val,Array.from_slice_val w v len]
  have sz : (w.from_slice v).to_slice.val.length = o.to_slice.val.length := by
    rw [e,len,arr_val,o.property];rfl
  obtain ⟨u,hu,r⟩ := compress_chains_16_strided_correct p _ (a.start q) 4#u32 4#u32 _ sz (wchain_room a q)
  obtain ⟨y,hy,d⟩ := strided_four p (w.from_slice v).to_slice (by rw [e,len]) (a.start q) 4#u32
  refine ⟨v,u,y,h,hu,r.trans hy,?_⟩
  intro i
  obtain ⟨b,hb,z⟩ := all i
  have eq := d i b (by rw [e];exact hb)
  rw [eq,wchain_correct _ _ _ _ _ _ (by decide),z]
  rfl

def WotsAt.hash4 (a : WotsAt) (p : Seed) := suite.wotsQuad p a.l.val a.t.val a.b.val

def WotsAt.lowNode (a : WotsAt) (sk : SecretKey) (p : Seed) (q : Fin 16) :=
  let x i := a.tip sk p (chainNo q i)
  a.hash4 p 0 q.val (x 0) (x 1) (x 2) (x 3)

theorem flat_four (w : Intermediate) (s : Slice ShortBlock) (y : Fin 4 → ShortBlock)
    (h : s.val = fourNodes y) :
    ∃ b, core.slice.SliceArray.as_flattened (w.from_slice s).to_slice = ok b ∧
      b.val = wire16 (fourNodes y) := by
  have l : s.val.length = (4#usize).val := by rw [h];rfl
  rw [core.slice.SliceArray.as_flattened,arr_val,Array.from_slice_val _ _ l,h]
  exact checked_ok _ (by change (wire16 _).length ≤ _;rw [wire16_len];simp [fourNodes])

theorem wots_quad_call (a : WotsAt) (p : Seed) (l i : Nat) (hl : l < 4) (hi : i < 16)
    (b : Slice U8) (y : Fin 4 → ShortBlock) (h : b.val = wire16 (fourNodes y)) :
    ∃ z, HashEngine.compress_at_n (engineFor p) b (a.ctr l i) = ok z ∧
      nodeOf z = a.hash4 p l i (nodeOf (y 0)) (nodeOf (y 1)) (nodeOf (y 2)) (nodeOf (y 3)) := by
  have len : b.val.length = 64 := by rw [h,wire16_len];rfl
  have t : (a.ctr l i).val = a.quad l i := num_val _ _ (wquad_bound a l i hl hi)
  refine ⟨_,engine_compress_at_n_correct p b (a.ctr l i) len.le,?_⟩
  rw [first_half,h,t]
  simp only [fourNodes,wire16,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    ← List.append_assoc,native_append]
  rfl

end Blincs.Direct
#print axioms Blincs.Direct.strided_four
#print axioms Blincs.Direct.wots_batch
#print axioms Blincs.Direct.flat_four
#print axioms Blincs.Direct.wots_quad_call
