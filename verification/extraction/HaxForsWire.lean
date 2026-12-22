import HaxForsLoop
import HaxSelector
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

theorem selector_j (x : Seed) : (Selector.parse x).1 < 2^30 := by
  rw [Selector.parse_ok];exact Nat.mod_lt _ (by decide)

theorem selector_slot (x : Seed) (i : Fin 16) : (Selector.parse x).2 i < 2^11 := by
  rw [Selector.parse_ok];exact Nat.mod_lt _ (by decide)

def paperFors (p x : Seed) (s : Sig128 Node Seed) (wf : s.wellFormed) : ForsFrame where
  p := p
  j := num .U32 (Selector.parse x).1
  bound := by
    have h := selector_j x
    rw [num_val _ _ (show (Selector.parse x).1 < 4294967296 by omega)]
    exact h
  piece i := {
    idx := num .U16 ((Selector.parse x).2 i)
    bound := by
      have h := selector_slot x i
      rw [num_val _ _ (show (Selector.parse x).2 i < 65536 by omega)]
      exact h
    secret := shortOf (s.forsSk i)
    auth := (s.forsAuth i).map shortOf
    size := by rw [List.length_map,wf.1]
  }

variable (p x : Seed) (s : Sig128 Node Seed) (wf : s.wellFormed)

theorem paper_j : (paperFors p x s wf).j.val = (Selector.parse x).1 :=
  num_val _ _ (show (Selector.parse x).1 < 4294967296 by have := selector_j x;omega)

theorem paper_index (i : Fin 16) : ((paperFors p x s wf).index i).val = (Selector.parse x).2 i :=
  num_val _ _ (show (Selector.parse x).2 i < 65536 by have := selector_slot x i;omega)

theorem paper_selector (p : Seed) (u : Input) (s : Sig128 Node Seed) (wf : s.wellFormed) :
    let w := paperFors p (bytesOf u) s wf
    parse_selector u = ok (w.indices,w.j) := by
  let w := paperFors p (bytesOf u) s wf
  obtain ⟨⟨a,j⟩,h,d,z⟩ := parse_selector_correct u
  have hj : j = w.j := UScalar.eq_of_val_eq (z.trans (paper_j p _ s wf).symm)
  have ha : a = w.indices := by
    apply Aeneas.Std.Array.ext
    have m : a.val.map UScalar.val = w.indices.val.map UScalar.val := by
      rw [d,ForsFrame.indices,Array.make_val,List.map_ofFn]
      congr 1
      exact funext fun i => (paper_index p _ s wf i).symm
    have inv := congrArg (List.map (num .U16)) m
    have iden : num .U16 ∘ (@UScalar.val .U16) = id := funext fun i => (num_same i _ rfl).symm
    simpa only [List.map_map,iden,List.map_id] using inv
  exact h.trans (by rw [ha,hj])

theorem paper_fors_key : (paperFors p x s wf).key =
    verifyForsPk suite p (Selector.parse x).1 (Selector.parse x).2 s := by
  rw [← Stream.fors_ok,ForsFrame.key,paper_j,Stream.fors]
  refine congrArg (Stream.mid (suite.forsQuad p (Selector.parse x).1) 0) ?_
  funext i
  rw [ForsFrame.root,ForsPiece.root,ForsPiece.leaf,paper_j]
  have e := paper_index p x s wf i
  unfold ForsFrame.index at e
  rw [e]
  simp only [paperFors,short_value,List.map_map,Function.comp_def]
  erw [List.map_id]

def forsEncoding (s : Sig128 Node Seed) :=
  (List.ofFn fun i : Fin 16 =>
    (s.forsSk i).val ++ ((s.forsAuth i).map Subtype.val).flatten).flatten

theorem paper_fors_wire : (paperFors p x s wf).wire = (forsEncoding s).map rustByte := by
  unfold ForsFrame.wire ForsFrame.frames ForsFrame.remaining forsEncoding
  rw [List.drop_zero,List.flatMap_def,List.flatten_flatten,List.map_ofFn,List.map_ofFn,
    List.map_flatten,List.map_ofFn]
  congr 2
  funext i
  simp only [Function.comp_apply,ForsPiece.chunks,paperFors,shortOf,Array.make_val,List.flatten_cons,
    List.map_map,Function.comp_def,List.map_append,List.map_flatten]

end Blincs.Direct
#print axioms Blincs.Direct.selector_j
#print axioms Blincs.Direct.selector_slot
#print axioms Blincs.Direct.paper_j
#print axioms Blincs.Direct.paper_index
#print axioms Blincs.Direct.paper_selector
#print axioms Blincs.Direct.paper_fors_key
#print axioms Blincs.Direct.paper_fors_wire
