import HaxChunkCtr
import HaxChunkChains
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open BlincsViews blake3_servil_core throughput
open ControlFlow


def WotsChunk.firstQuad (u : WotsChunk) (x : Fin 16 → ShortBlock) (i : Fin 4) :=
  first16 ((keyed u.p).block (group4 x i).val (u.quad i.val))

def WotsChunk.low (u : WotsChunk) (x : Fin 16 → Node) (i : Fin 4) :=
  u.a.hash4 u.p 0 (u.j.val*4+i.val)
    (x ⟨4*i.val,by omega⟩) (x ⟨4*i.val+1,by omega⟩)
    (x ⟨4*i.val+2,by omega⟩) (x ⟨4*i.val+3,by omega⟩)

theorem first_quad (u : WotsChunk) (x : Fin 16 → ShortBlock) (i : Fin 4) :
    nodeOf (u.firstQuad x i) = u.low (nodeOf ∘ x) i := by
  have eq : (u.quad i.val).val = u.a.quad 0 (u.j.val*4+i.val) :=
    num_val _ _ (wquad_bound u.a 0 _ (by decide) (by omega))
  rw [WotsChunk.firstQuad,keyed]
  dsimp only
  rw [first_half,eq,group4,block4,Array.make_val,native_append,native_append,native_append]
  rfl

theorem chunk_four (u : WotsChunk) (x : Fin 16 → ShortBlock)
    (b : Slice Chunk) (w : Intermediate)
    (v : b.val = [group4 x 0,group4 x 1,group4 x 2,group4 x 3]) :
    ∃ s, (keyed u.p).compress_many_at_trunc16 b u.ctrs.to_slice w.to_slice = ok s ∧
      s.val = fourNodes (u.firstQuad x) := by
  have count : b.val.length = w.to_slice.val.length := by rw [v,arr_val,w.property];simp
  have ctr : u.ctrs.to_slice.val.length = w.to_slice.val.length := by
    rw [arr_val,arr_val,w.property,u.ctrs.property]
  have width : (64#usize).val = 16 ∨ (64#usize).val = 32 ∨ (64#usize).val = 64 :=
    Or.inr (Or.inr rfl)
  rw [TreeHasher.compress_many_at_trunc16,ite_eq_left ⟨width,count,ctr⟩,
    v,arr_val,WotsChunk.ctrs,Array.make_val]
  exact checked_ok (fourNodes (u.firstQuad x)) (by simp [fourNodes])

theorem verify_quad_call (a : WotsAt) (p : Seed) (l i : Nat) (hl : l < 4) (hi : i < 16)
    (b : Slice U8) (y : Fin 4 → ShortBlock) (h : b.val = wire16 (fourNodes y)) :
    ∃ z, compress_at_n (keyed p) b (a.ctr l i) = ok z ∧
      nodeOf z = a.hash4 p l i (nodeOf (y 0)) (nodeOf (y 1)) (nodeOf (y 2)) (nodeOf (y 3)) := by
  have len : b.val.length = 64 := by rw [h,wire16_len];rfl
  have t : (a.ctr l i).val = a.quad l i := num_val _ _ (wquad_bound a l i hl hi)
  refine ⟨_,compress_ok _ _ _ len.le,?_⟩
  rw [keyed];dsimp only
  rw [first_half,h,t]
  simp only [fourNodes,wire16,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    ← List.append_assoc,native_append]
  rfl

theorem chunk_fold (u : WotsChunk) (m : Roots) (w : Intermediate) :
    ∃ s b r y z out, core.slice.SliceArray.as_flattened m.to_slice = ok s ∧
      core.slice.Slice.as_chunks 64#usize s = ok (b,r) ∧ core.slice.Slice.is_empty r = ok true ∧
      (keyed u.p).compress_many_at_trunc16 b u.ctrs.to_slice w.to_slice = ok y ∧
      core.slice.SliceArray.as_flattened (w.from_slice y).to_slice = ok z ∧
      compress_at_n (keyed u.p) z (u.a.ctr 1 u.j.val) = ok out ∧
      nodeOf out = Stream.mid (u.a.hash4 u.p) u.j (nodeOf ∘ nodes16 m) := by
  obtain ⟨s,f,v⟩ := root_flat m
  obtain ⟨b,r,h,g,e⟩ := split_root s _ v
  obtain ⟨y,c,d⟩ := chunk_four u _ b w g
  obtain ⟨z,q,l⟩ := flat_four w y _ d
  obtain ⟨out,t,o⟩ := verify_quad_call u.a u.p 1 u.j.val (by decide) (by omega) z _ l
  refine ⟨s,b,r,y,z,out,f,h,e,c,q,t,?_⟩
  rw [o,first_quad,first_quad,first_quad,first_quad];rfl

end Blincs.Direct
#print axioms Blincs.Direct.first_quad
#print axioms Blincs.Direct.chunk_four
#print axioms Blincs.Direct.verify_quad_call
#print axioms Blincs.Direct.chunk_fold
