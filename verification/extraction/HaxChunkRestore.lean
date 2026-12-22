import HaxChunkHash
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open BlincsViews blake3_servil_core throughput
open ControlFlow


def RestoredLanes (u : WotsChunk) (s : Nat) (g : Roots) (lanes : List (Fin 16)) (r : Roots) :=
  ∀ i, nodes16 r i = if i ∈ lanes then u.nextBlock s g i else nodes16 g i

theorem restore_lane (u : WotsChunk) (s : Nat) (g r : Roots) (z : List (Fin 16))
    (h : RestoredLanes u s g z r) (i : Fin 16) :
    ∃ r', Array.update r (us i.val) (u.nextBlock s g i) = ok r' ∧
      RestoredLanes u s g (z++[i]) r' := by
  have v := usval i.val (by omega)
  obtain ⟨y,e,b⟩ := write_cell r (us i.val) (u.nextBlock s g i) (by rw [v];exact i.isLt)
  refine ⟨y,e,?_⟩
  intro k
  have hk := (nodes_at y k).symm
  rw [b,v] at hk
  by_cases eq : k = i
  · subst k
    rw [List.getElem?_set_self (by rw [r.property];exact i.isLt),Option.some.injEq] at hk
    rw [hk,ite_eq_left (by simp)]
  · have ne : i.val ≠ k.val := fun a => eq (Fin.ext a.symm)
    rw [List.getElem?_set_ne ne,nodes_at,Option.some.injEq] at hk
    simp only [hk,h k,List.mem_append,List.mem_singleton,eq,or_false]

theorem chunk_scatter_step (u : WotsChunk) (s : Nat) (g r : Roots) (z : List (Fin 16))
    (idx : ShortBlock) (o : Roots) (a : Hashed u s g z idx o)
    (k : Nat) (lt : k < z.length) (bound : z.length ≤ 16)
    (h : RestoredLanes u s g (z.take k) r) :
    ∃ r', verify_wots_chunk16_loop0_loop1.body idx o (rg k z.length) r =
       ok (cont (rg (k+1) z.length,r')) ∧ RestoredLanes u s g (z.take (k+1)) r' := by
  let i := z[k]
  obtain ⟨hi,ho⟩ := a k i (List.getElem?_eq_getElem lt)
  obtain ⟨r',write,rest⟩ := restore_lane u s g r _ h i
  refine ⟨r',?_,by rw [List.take_succ_eq_append_getElem lt];exact rest⟩
  have v := usval k (by omega)
  have z1 := read_cell o (us k) _ (by rw [v];exact ho)
  have z2 := read_cell idx (us k) _ (by rw [v];exact hi)
  have nxt := range_more k z.length lt (by omega)
  unfold nextRange at nxt
  have j : (un8 i.val).val = i.val := num_val _ _ (show i.val < 256 by omega)
  simp only [verify_wots_chunk16_loop0_loop1.body,nxt,Aeneas.Std.uncurry,bind_ok,z1,z2,to_index,j,write]

end Blincs.Direct
#print axioms Blincs.Direct.restore_lane
#print axioms Blincs.Direct.chunk_scatter_step
