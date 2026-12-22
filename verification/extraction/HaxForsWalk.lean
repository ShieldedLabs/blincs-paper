import HaxForsRead
import HaxLayerState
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

def recordsRoot (M : Type) (i : Usize) (it : SharedIt U16) (r : Roots) (x : ShortBlock)
    (node : Node) (res : Except (E × S) S) (action : RustM (ForsStep S E M)) : Prop :=
  match res with
  | .error (e,t) => action = ok (done (core.result.Result.Err (StreamVerifyError.Reader e),t))
  | .ok t => ∃ w : Roots, ∃ b c,
      action = ok (cont (it,t,w,x,b,c)) ∧ w.val = r.val.set i.val (shortOf node)

theorem fors_parent_path (p : Seed) (j t h i : Nat) (cur x : Node) (xs : List Node) :
    Stream.path (suite.forsNode p j t) h i cur (x::xs) =
      Stream.path (suite.forsNode p j t) (h+1) (i >>> 1) (forsParent p j t h i cur x) xs := by
  rw [Stream.path,forsParent]

theorem fors_walk (M : Type) (f : InputReader S E) (p : Seed)
    (j : U32) (i : Usize) (t : U8) (it : SharedIt U16) (r : Roots) (x : ShortBlock)
    (hj : j.val < 2^30) (ht : t.val < 16) (hi : i.val < 16)
    (xs : List ShortBlock) (a : Levels) (h k : Nat) (g : levels h xs.length a)
    (hh : h+xs.length ≤ 11) (hk : k < 2^11) (s : S) (res : Except (E × S) S)
    (read : Requests f s (xs.map fun v => v.val) res)
    (cur sib : ShortBlock) (pair : Input) :
    recordsRoot M i it r x
      (Stream.path (suite.forsNode p j.val t.val) h k (nodeOf cur) (xs.map nodeOf))
      res (forsWalk M f (keyed p) j i t it r x xs.length a s cur (us k) sib pair) := by
  induction xs generalizing s a h k cur sib pair with
  | nil =>
    cases read
    obtain ⟨w,b,q⟩ := write_cell r i cur hi
    refine ⟨w,sib,pair,?_,?_⟩
    · rw [forsWalk]
      simp only [advance_stop h a g,bind_ok,Aeneas.Std.uncurry,b]
    · rw [q,List.map_nil,Stream.path,short_inverse]
  | cons y ys ih =>
    rw [List.length_cons] at g hh ⊢
    obtain ⟨a',nt,next⟩ := advance_step h ys.length a g (by omega)
    cases read with
    | fault err =>
      exact fors_walk_error M f p j i t it r x ys.length a a' h nt s _ _ (faults_node err)
        cur (us k) sib pair
    | more first rest =>
      obtain ⟨pair1,out,eq,v⟩ := fors_read M f p j i t it r x ys.length a a' h k nt s _
        cur y sib pair first hj ht (by omega) hk
      rw [eq,List.map_cons,fors_parent_path,← v]
      exact ih a' (h+1) (k >>> 1) next (by omega) (lt_of_le_of_lt (Nat.shiftRight_le _ _) hk)
        _ rest out y pair1

end Blincs.Direct
#print axioms Blincs.Direct.fors_parent_path
#print axioms Blincs.Direct.fors_walk
