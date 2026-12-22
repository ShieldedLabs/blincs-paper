import HaxChunkInit
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open BlincsViews blake3_servil_core throughput
open ControlFlow


theorem gather_snoc (u : WotsChunk) (s : Nat) (g : Roots) (z : List (Fin 16))
    (x : Roots) (t : Counters16) (idx : ShortBlock)
    (h : Gathered u s g z x t idx) (n : Usize) (hn : n.val = z.length)
    (lt : z.length < 16) (i : Fin 16) :
    ∃ y t' idx',
      Array.update x n (nodes16 g i) = ok y ∧
      Array.update t n (u.ctr s i) = ok t' ∧
      Array.update idx n (un8 i.val) = ok idx' ∧ Gathered u s g (z++[i]) y t' idx' := by
  have hn' : n.val < (16#usize).val := hn.symm ▸ lt
  obtain ⟨y,r,xs⟩ := write_cell x n (nodes16 g i) hn'
  obtain ⟨t',w,ts⟩ := write_cell t n (u.ctr s i) hn'
  obtain ⟨idx',v,is⟩ := write_cell idx n (un8 i.val) hn'
  refine ⟨y,t',idx',r,w,v,?_⟩
  intro k j e
  rw [xs,ts,is,hn]
  by_cases l : k < z.length
  · rw [List.getElem?_append_left l] at e
    simp only [List.getElem?_set_ne (Nat.ne_of_gt l)]
    exact h k j e
  · have kl := (List.getElem?_eq_some_iff.mp e).choose
    simp only [List.length_append,List.length_cons,List.length_nil] at kl
    have eq : k = z.length := by omega
    rw [eq,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self,List.getElem?_cons_zero,
      Option.some.injEq] at e
    rw [eq,e,List.getElem?_set_self (by rw [x.property];exact lt),
      List.getElem?_set_self (by rw [t.property];exact lt),
      List.getElem?_set_self (by rw [idx.property];exact lt)]
    exact ⟨rfl,rfl,rfl⟩

theorem chunk_ctr (u : WotsChunk) (s : U8) (hs : s.val < 4) (i : Fin 16) :
    t_wots_chain u.a.l u.a.t u.a.b (un8 (u.chain i).val) s = ok (u.ctr s.val i) := by
  have v : (un8 (u.chain i).val).val = (u.chain i).val :=
    num_val _ _ (show (u.chain i).val < 256 by omega)
  have z := wchain_addr u.a (un8 (u.chain i).val) s (by rw [v];exact (u.chain i).isLt) hs
  rw [blincs_verify.__internal.t_wots_chain,v] at z
  exact z

theorem chunk_selected (u : WotsChunk) (step minv : U8) (hs : step.val < 4)
    (hm : minv.val = 4-step.val) (i : Fin 16) (z : U8)
    (hz : z.val = verStepOf suite u.msg (u.chain i)) :
    z ≥ minv ↔ u.cut i ≤ step.val := by
  have h := verStepOf_le4 suite u.msg (u.chain i)
  change z.val ≥ minv.val ↔ _
  unfold WotsChunk.cut cutPointOf
  omega

end Blincs.Direct
#print axioms Blincs.Direct.gather_snoc
#print axioms Blincs.Direct.chunk_ctr
#print axioms Blincs.Direct.chunk_selected
