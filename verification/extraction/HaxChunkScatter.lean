import HaxChunkRestore
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open BlincsViews blake3_servil_core throughput
open ControlFlow


theorem chunk_scatter_loop (u : WotsChunk) (s : Nat) (g : Roots) (z : List (Fin 16))
    (idx : ShortBlock) (o : Roots) (a : Hashed u s g z idx o) (bound : z.length ≤ 16)
    (r : Roots) (k n : Nat) (len : k+n = z.length) (h : RestoredLanes u s g (z.take k) r) :
    ∃ y, verify_wots_chunk16_loop0_loop1 (rg k z.length) r idx o = ok y ∧ RestoredLanes u s g z y := by
  induction n generalizing r k with
  | zero =>
    rw [Nat.add_zero] at len
    rw [len,List.take_length] at h
    refine ⟨r,?_,h⟩
    have nxt := range_stop z.length
    unfold nextRange at nxt
    rw [len,verify_wots_chunk16_loop0_loop1,loop.eq_def]
    simp only [Aeneas.Std.uncurry,verify_wots_chunk16_loop0_loop1.body,nxt,bind_ok]
  | succ n ih =>
    obtain ⟨r',step,rest⟩ := chunk_scatter_step u s g r z idx o a k (by omega) bound h
    obtain ⟨y,rn,out⟩ := ih r' (k+1) (by omega) rest
    refine ⟨y,?_,out⟩
    rw [verify_wots_chunk16_loop0_loop1,loop.eq_def]
    dsimp only [Aeneas.Std.uncurry]
    erw [step,bind_ok];exact rn

theorem chunk_scatter (u : WotsChunk) (s : Nat) (g : Roots) (z : List (Fin 16))
    (idx : ShortBlock) (o : Roots) (a : Hashed u s g z idx o) (bound : z.length ≤ 16)
    (n : Usize) (hn : n.val = z.length) :
    ∃ y, verify_wots_chunk16_loop0_loop1 ⟨0#usize,n⟩ g idx o = ok y ∧ RestoredLanes u s g z y := by
  have e : n = us z.length := UScalar.eq_of_val_eq (by rw [usval _ (by omega),hn])
  obtain ⟨y,r,g0⟩ := chunk_scatter_loop u s g z idx o a bound g 0 z.length (Nat.zero_add _)
    (by intro i;simp)
  refine ⟨y,?_,g0⟩
  rw [e];exact r

noncomputable def chunkBatch (p : Seed) (g : Roots) (x : Roots) (t : Counters16) (idx : ShortBlock)
    (o : Roots) (n : Usize) : RustM (Roots × Roots) := do
  if n > 0#usize then
    let r ← hashFront p x t o n
    let y ← verify_wots_chunk16_loop0_loop1 ⟨0#usize,n⟩ g idx r
    ok (y,r)
  else ok (g,o)

theorem chunk_batch (u : WotsChunk) (s : Nat) (g : Roots) (z : List (Fin 16))
    (x : Roots) (t : Counters16) (idx : ShortBlock) (o : Roots) (n : Usize)
    (h : Gathered u s g z x t idx) (hn : n.val = z.length) (lt : z.length ≤ 16) :
    ∃ y r, chunkBatch u.p g x t idx o n = ok (y,r) ∧ RestoredLanes u s g z y := by
  rw [chunkBatch]
  split
  · obtain ⟨r,c,a⟩ := hash_gathered u s g z x t idx o n h hn lt
    obtain ⟨y,run,o1⟩ := chunk_scatter u s g z idx r a lt n hn
    refine ⟨y,r,?_,o1⟩
    rw [c];erw [bind_ok,run,bind_ok]
  · rename_i e
    have ez : z = [] := by
      change ¬ n.val > 0 at e
      exact List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨g,o,rfl,by intro i;simp [ez]⟩

end Blincs.Direct
#print axioms Blincs.Direct.chunk_scatter_loop
#print axioms Blincs.Direct.chunk_scatter
#print axioms Blincs.Direct.chunk_batch
