import HaxQuadLanes
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 320000
set_option maxRecDepth 4096

open BlincsViews SlincsV2Prob Sample SlincsV2S1 SlincsV2EndToEnd blake3_servil_core throughput

theorem final_block (p : Seed) (j : Nat) (a b c d : ShortBlock) :
    (halves (short p (nativeBytes (wire16 [a,b,c,d])) (tForsQuad j 1 0))).1 =
      suite.forsQuad p j 1 0 (nodeOf a) (nodeOf b) (nodeOf c) (nodeOf d) := by
  simp only [wire16,List.flatMap_cons,List.flatMap_nil,List.append_nil,← List.append_assoc,native_append]
  rfl

theorem last_quad (p : Seed) (j : Nat) (hj : j < 2^30) (x : Fin 16 → ShortBlock)
    (s : Slice U8) (v : s.val = wire16 (firstGroup p j x)) :
    ∃ out, compress_at_n (keyed p) s (un64 (tForsQuad j 1 0)) = ok out ∧
      nodeOf out = Stream.mid (suite.forsQuad p j) 0 (nodeOf ∘ x) := by
  have l : s.val.length = 64 := by rw [v,wire16_len];rfl
  have t : (un64 (tForsQuad j 1 0)).val = tForsQuad j 1 0 :=
    num_val _ _ (quad_bound _ _ _ hj (by decide) (by decide))
  obtain ⟨out,f,h⟩ := compress_at_n_correct p s (un64 (tForsQuad j 1 0)) l.le
  refine ⟨out,f,?_⟩
  let y i := nodeOf (quadLane p j x i)
  have k : Stream.mid (suite.forsQuad p j) 0 (nodeOf ∘ x) =
      suite.forsQuad p j 1 0 (y 0) (y 1) (y 2) (y 3) := by
    unfold y
    rw [lane_correct p j x 0 hj,lane_correct p j x 1 hj,
      lane_correct p j x 2 hj,lane_correct p j x 3 hj]
    rfl
  refine h.trans (Eq.trans ?_ k.symm)
  simp only [t,v,firstGroup]
  exact final_block p j _ _ _ _

noncomputable def foldBatch (p : Seed) (j : U32) (b : Slice Chunk) (cs : Ctr4) : RustM ShortBlock := do
  let a ← core.array.repeat 16#usize core.U8.Insts.CoreCloneClone 0#u8
  let w ← core.array.repeat 4#usize
    (core.Array.Insts.CoreCloneClone 16#usize core.U8.Insts.CoreCloneClone) a
  let c ← core.array.Array.as_slice cs
  let (s,back) ← core.array.Array.as_mut_slice w
  let m ← (keyed p).compress_many_at_trunc16 b c s
  let r ← core.array.Array.as_slice (back m)
  let blk ← core.slice.SliceArray.as_flattened r
  let t ← t_fors_quad j 1#u8 0#u8
  compress_at_n (keyed p) blk t

theorem fold_batch (p : Seed) (j : U32) (hj : j.val < 2^30) (x : Fin 16 → ShortBlock)
    (b : Slice Chunk) (v : b.val = [group4 x 0,group4 x 1,group4 x 2,group4 x 3]) :
    ∃ out, foldBatch p j b (foldCtrs j.val) = ok out ∧
      nodeOf out = Stream.mid (suite.forsQuad p j.val) 0 (nodeOf ∘ x) := by
  let w : Intermediate := Array.repeat 4#usize (Array.repeat 16#usize 0#u8)
  obtain ⟨s,z,val⟩ := batch_calls p j.val x b w v
  obtain ⟨blk,a,u⟩ := batch_flat p j.val x w s val
  obtain ⟨out,f,m⟩ := last_quad p j.val hj x blk u
  refine ⟨out,?_,m⟩
  simp only [foldBatch,new_buf,repeat_nodes,bind_ok,core.array.Array.as_slice,
    rust_primitives.slice.array_as_slice,core.array.Array.as_mut_slice,
    rust_primitives.slice.array_as_mut_slice,Array.to_slice_mut,Aeneas.Std.uncurry]
  erw [z,bind_ok,a,bind_ok,quad_ctr j 1#u8 hj (by simp),bind_ok]
  exact f

theorem fold_exact (p : Seed) (j : U32) (roots : Roots) :
    fold_fors_quad (keyed p) j roots = (do
      let s ← core.array.Array.as_slice roots
      let flat ← core.slice.SliceArray.as_flattened s
      let (b,rem) ← core.slice.Slice.as_chunks 64#usize flat
      let emp ← core.slice.Slice.is_empty rem
      massert emp
      counters4 j (foldBatch p j b)) := by rfl'

theorem fold_fors_quad_correct (p : Seed) (j : U32) (roots : Roots) (hj : j.val < 2^30) :
    ∃ out, fold_fors_quad (keyed p) j roots = ok out ∧
      nodeOf out = quadFold16 (suite.forsQuad p j.val) suite.defNode (roots.val.map nodeOf) := by
  obtain ⟨s,h,d⟩ := root_flat roots
  obtain ⟨b,rem,t,v,emp⟩ := split_root s (nodes16 roots) d
  obtain ⟨out,z,a⟩ := fold_batch p j hj _ b v
  refine ⟨out,?_,?_⟩
  · simp only [fold_exact,core.array.Array.as_slice,rust_primitives.slice.array_as_slice,
      bind_ok,h,t,Aeneas.Std.uncurry,emp,massert,ite_true,counters4_ok j _ hj,z]
  · rw [a,Stream.mid_ok _ suite.defNode,← List.map_ofFn,nodes_ok]

end Blincs.Direct
#print axioms Blincs.Direct.final_block
#print axioms Blincs.Direct.last_quad
#print axioms Blincs.Direct.fold_batch
#print axioms Blincs.Direct.fold_exact
#print axioms Blincs.Direct.fold_fors_quad_correct
