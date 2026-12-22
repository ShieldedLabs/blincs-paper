import HaxCaptureLane
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open BlincsViews blake3_servil_core throughput
open blincs.one_time
open ControlFlow

def HoldsGroup (u : Capture) (q : Fin 16) (step : Nat) (a : Intermediate) :=
  ∀ i : Fin 4, ∃ x, a.val[i.val]? = some x ∧ nodeOf x = u.point step (chainNo q i)

theorem capture_scan (u : Capture) (v : Dig) (hv : v.val.map UScalar.val = wotsMtBytes u.msg)
    (q : Fin 16) (g : Usize) (hg : g.val = q.val)
    (step : Nat) (hs : step ≤ 4) (b : U8) (hb : b.val = 4-step)
    (it : SharedIt ShortBlock) (xs : List ShortBlock) (shape : unvisited it = xs)
    (len : it.count.val+xs.length = 4)
    (all : ∀ i : Fin 4, it.count.val ≤ i.val → ∃ x, xs[i.val-it.count.val]? = some x ∧
        nodeOf x = u.point step (chainNo q i))
    (s : Slice U8) (h : Captured u q.val step it.count.val s) :
    ∃ z, wots_sign_capture_single_loop0_loop0_loop0 it s v g b = ok z ∧ Captured u q.val step 4 z := by
  induction xs generalizing it s with
  | nil =>
    obtain ⟨j,nt⟩ := shared_done it shape
    unfold sharedNext at nt
    rw [List.length_nil,Nat.add_zero] at len
    refine ⟨s,?_,by rw [← len];exact h⟩
    rw [wots_sign_capture_single_loop0_loop0_loop0,loop.eq_def]
    simp only [Aeneas.Std.uncurry,wots_sign_capture_single_loop0_loop0_loop0.body,nt,bind_ok]
  | cons x xs ih =>
    rw [List.length_cons] at len
    let i : Fin 4 := ⟨it.count.val,by omega⟩
    obtain ⟨y,ey,hy⟩ := all i le_rfl
    rw [show i.val-it.count.val = 0 from Nat.sub_self _,List.getElem?_cons_zero,Option.some.injEq] at ey
    subst y
    obtain ⟨j,nt,more,idx⟩ := shared_more it x xs shape (by omega)
    obtain ⟨t,e,ht⟩ := capture_lane u v hv q g hg step hs b hb it j i rfl x hy s h nt
    have tail : ∀ a : Fin 4, j.count.val ≤ a.val → ∃ z, xs[a.val-j.count.val]? = some z ∧
        nodeOf z = u.point step (chainNo q a) := by
      intro a ha
      obtain ⟨z,d,r⟩ := all a (by omega)
      rw [show a.val-it.count.val = a.val-j.count.val+1 by omega,List.getElem?_cons_succ] at d
      exact ⟨z,d,r⟩
    obtain ⟨z,run,hz⟩ := ih j more (by omega) tail t (by rw [idx];exact ht)
    refine ⟨z,?_,hz⟩
    rw [wots_sign_capture_single_loop0_loop0_loop0,loop.eq_def]
    dsimp only [Aeneas.Std.uncurry]
    erw [e,bind_ok];exact run

theorem capture_four (u : Capture) (v : Dig) (hv : v.val.map UScalar.val = wotsMtBytes u.msg)
    (q : Fin 16) (g : Usize) (hg : g.val = q.val)
    (step : Nat) (hs : step ≤ 4) (b : U8) (hb : b.val = 4-step)
    (a : Intermediate) (data : HoldsGroup u q step a)
    (s : Slice U8) (h : Captured u q.val step 0 s) :
    ∃ z, wots_sign_capture_single_loop0_loop0_loop0 (sharedIt a.to_slice) s v g b = ok z ∧
      Captured u q.val step 4 z := by
  refine capture_scan u v hv q g hg step hs b hb (sharedIt a.to_slice) a.val (arr_val a)
    (by rw [a.property];rfl) ?_ s h
  intro i _
  change ∃ x, a.val[i.val-0]? = some x ∧ _
  rw [Nat.sub_zero];exact data i

end Blincs.Direct
#print axioms Blincs.Direct.capture_scan
#print axioms Blincs.Direct.capture_four
