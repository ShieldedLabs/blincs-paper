import HaxForsPiece
import HaxLayerAgree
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

structure ForsFrame where
  p : Seed
  j : U32
  bound : j.val < 2^30
  piece : Fin 16 → ForsPiece

def ForsFrame.index (w : ForsFrame) (i : Fin 16) := (w.piece i).idx
def ForsFrame.indices (w : ForsFrame) : Std.Array U16 16#usize :=
  Array.make 16#usize (List.ofFn w.index) (by rw [List.length_ofFn];rfl)

def ForsFrame.remaining (w : ForsFrame) (n : Nat) :=
  ((List.ofFn w.piece).drop n).flatMap ForsPiece.chunks

def ForsFrame.frames (w : ForsFrame) := w.remaining 0
def ForsFrame.wire (w : ForsFrame) := w.frames.flatten
def ForsFrame.root (w : ForsFrame) (i : Fin 16) := (w.piece i).root w.p w.j.val i.val
def ForsFrame.key (w : ForsFrame) := Stream.mid (suite.forsQuad w.p w.j.val) 0 w.root

def HasRoots (w : ForsFrame) (r : Roots) (n : Nat) :=
  ∀ i : Fin 16, i.val < n → nodes16 r i = shortOf (w.root i)

theorem store_root (w : ForsFrame) (r y : Roots) (i : Fin 16)
    (h : HasRoots w r i.val) (put : y.val = r.val.set i.val (shortOf (w.root i))) :
    HasRoots w y (i.val+1) := by
  intro k hk
  have atK := (nodes_at y k).symm
  rw [put] at atK
  by_cases eq : i.val = k.val
  · have : i = k := Fin.ext eq
    subst k
    rw [List.getElem?_set_self (by rw [r.property];exact i.isLt),Option.some.injEq] at atK
    exact atK
  · rw [List.getElem?_set_ne eq,nodes_at,Option.some.injEq] at atK
    exact atK.trans (h k (by omega))

theorem fors_drop {X : Type} (x : Fin 16 → X) (i : Fin 16) :
    (List.ofFn x).drop i.val = x i :: (List.ofFn x).drop (i.val+1) := by
  rw [List.drop_eq_getElem_cons (by rw [List.length_ofFn];exact i.isLt),List.getElem_ofFn]

theorem fors_remaining (w : ForsFrame) (i : Fin 16) :
    w.remaining i.val = (w.piece i).chunks ++ w.remaining (i.val+1) := by
  unfold ForsFrame.remaining
  rw [fors_drop,List.flatMap_cons]

theorem fors_all (w : ForsFrame) (r : Roots) (h : HasRoots w r 16) :
    fold_fors_quad (keyed w.p) w.j r = ok (shortOf w.key) := by
  obtain ⟨out,g,v⟩ := fold_fors_quad_correct w.p w.j r w.bound
  have nodes : r.val.map nodeOf = List.ofFn w.root := by
    rw [← nodes_ok r,List.map_ofFn]
    congr 1
    funext i
    rw [Function.comp_apply,h i i.isLt,short_value]
  rw [nodes,← Stream.mid_ok] at v
  rw [g,ForsFrame.key,← v,short_inverse]

theorem fors_done (M : Type) (f : InputReader S E) (w : ForsFrame)
    (a : SharedIt U16) (h : unvisited a = []) (s : S) (r : Roots)
    (stored : HasRoots w r 16) (x y : ShortBlock) (pair : Input) :
    stream_fors_loop.body M f (keyed w.p) w.j a s r x y pair =
      ok (done (core.result.Result.Ok (shortOf w.key),s)) := by
  obtain ⟨it,q⟩ := shared_done a h
  rw [fors_compact]
  simp only [forsBody,q,bind_ok,Aeneas.Std.uncurry,fors_all w r stored]

end Blincs.Direct
#print axioms Blincs.Direct.store_root
#print axioms Blincs.Direct.fors_drop
#print axioms Blincs.Direct.fors_remaining
#print axioms Blincs.Direct.fors_all
#print axioms Blincs.Direct.fors_done
