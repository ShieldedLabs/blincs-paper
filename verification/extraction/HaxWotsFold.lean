import HaxWotsLoop
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open BlincsViews blake3_servil_core throughput
open blincs.one_time

def reduce64 {N : Type} (H : Stream.Quad N) (xs : Fin 64 → N) (q : Fin 16) :=
  let x i := xs (chainNo q i)
  H 0 q.val (x 0) (x 1) (x 2) (x 3)

def reduce16 {N : Type} (H : Stream.Quad N) (x : Fin 16 → N) (i : Fin 4) :=
  H 1 i.val (x ⟨4*i.val,by omega⟩) (x ⟨4*i.val+1,by omega⟩)
    (x ⟨4*i.val+2,by omega⟩) (x ⟨4*i.val+3,by omega⟩)

def reduceTop {N : Type} (H : Stream.Quad N) (x : Fin 16 → N) :=
  let y := reduce16 H x
  H 2 0 (y 0) (y 1) (y 2) (y 3)

theorem reduce64_ok {N : Type} (H : Stream.Quad N) (d : N) (xs : Fin 64 → N) :
    reduceTop H (reduce64 H xs) = quadFold64 H d (List.ofFn xs) := by
  rw [← Stream.chunks_ok];rfl

def WotsAt.pk (a : WotsAt) (sk : SecretKey) (p : Seed) :=
  wotsPkDigitOblivious suite p (suite.prfWots (bytesOf sk.sk_seed)) a.layer a.t.val a.b.val

theorem reduce_wots (a : WotsAt) (sk : SecretKey) (p : Seed) :
    reduceTop (a.hash4 p) (a.lowNode sk p) = a.pk sk p :=
  reduce64_ok (a.hash4 p) suite.defNode (a.tip sk p)

def WotsAt.midCtr (a : WotsAt) : Ctr4 :=
  Array.make 4#usize [a.ctr 1 0,a.ctr 1 1,a.ctr 1 2,a.ctr 1 3]

def WotsAt.midLane (a : WotsAt) (p : Seed) (x : Fin 16 → ShortBlock) (i : Fin 4) :=
  first16 ((keyed p).block (group4 x i).val (a.ctr 1 i.val))

theorem mid_lane_correct (a : WotsAt) (p : Seed) (x : Fin 16 → ShortBlock) (i : Fin 4) :
    nodeOf (a.midLane p x i) = reduce16 (a.hash4 p) (nodeOf ∘ x) i := by
  have hi : i.val < 16 := by omega
  have eq : (a.ctr 1 i.val).val = a.quad 1 i.val :=
    num_val _ _ (wquad_bound a 1 _ (by decide) hi)
  rw [WotsAt.midLane,keyed]
  dsimp only
  rw [first_half,eq,group4,block4,Array.make_val,native_append,native_append,native_append]
  rfl

theorem compress_mid_four (a : WotsAt) (p : Seed) (x : Fin 16 → ShortBlock)
    (b : Slice Chunk) (w : Intermediate)
    (v : b.val = [group4 x 0,group4 x 1,group4 x 2,group4 x 3]) :
    ∃ s, HashEngine.compress_many (engineFor p) b a.midCtr.to_slice w.to_slice = ok s ∧
      s.val = fourNodes (a.midLane p x) := by
  have count : b.val.length = w.to_slice.val.length := by rw [v,arr_val,w.property];simp
  have ctr : a.midCtr.to_slice.val.length = w.to_slice.val.length := by
    rw [arr_val,arr_val,w.property,a.midCtr.property]
  obtain ⟨s,f,g⟩ := compress_many_correct p b a.midCtr.to_slice w.to_slice
    (Or.inr (Or.inr rfl)) count ctr
  refine ⟨s,f,?_⟩
  rw [g,v,arr_val,WotsAt.midCtr,Array.make_val];rfl

theorem wots_collapse (a : WotsAt) (p : Seed) (m : Roots) (w : Intermediate) :
    ∃ s b r y z u, core.slice.SliceArray.as_flattened m.to_slice = ok s ∧
      core.slice.Slice.as_chunks 64#usize s = ok (b,r) ∧ core.slice.Slice.is_empty r = ok true ∧
      HashEngine.compress_many (engineFor p) b a.midCtr.to_slice w.to_slice = ok y ∧
      core.slice.SliceArray.as_flattened (w.from_slice y).to_slice = ok z ∧
      HashEngine.compress_at_n (engineFor p) z (a.ctr 2 0) = ok u ∧
      nodeOf u = reduceTop (a.hash4 p) (nodeOf ∘ nodes16 m) := by
  obtain ⟨s,f,v⟩ := root_flat m
  obtain ⟨b,r,h,g,e⟩ := split_root s _ v
  obtain ⟨y,c,d⟩ := compress_mid_four a p _ b w g
  obtain ⟨z,q,l⟩ := flat_four w y _ d
  obtain ⟨u,t,o⟩ := wots_quad_call a p 2 0 (by decide) (by decide) z _ l
  refine ⟨s,b,r,y,z,u,f,h,e,c,q,t,?_⟩
  rw [o,mid_lane_correct,mid_lane_correct,mid_lane_correct,mid_lane_correct];rfl

end Blincs.Direct
#print axioms Blincs.Direct.reduce64_ok
#print axioms Blincs.Direct.reduce_wots
#print axioms Blincs.Direct.mid_lane_correct
#print axioms Blincs.Direct.compress_mid_four
#print axioms Blincs.Direct.wots_collapse
