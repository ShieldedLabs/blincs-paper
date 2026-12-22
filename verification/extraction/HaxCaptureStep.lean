import HaxCaptureHash
import HaxSteps8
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

theorem capture_next (u : Capture) (v : Dig) (hv : v.val.map UScalar.val = wotsMtBytes u.msg)
    (q : Fin 16) (g : Usize) (hg : g.val = q.val) (step : Nat) (hs : step < 4)
    (a b : Intermediate) (active : Bool)
    (data : HoldsGroup u q step (if active then a else b))
    (s : Slice U8) (h : Captured u q.val step 0 s) :
    ∃ t a' b', wots_sign_capture_single_loop0_loop0.body 4#u8 (engineFor u.p)
      u.a.l u.a.t u.a.b v g (un8 (q.val*4)) (stepRange step) s a b active =
      ok (cont (stepRange (step+1),t,a',b',!active)) ∧
      HoldsGroup u q (step+1) (if !active then a' else b') ∧
      Captured u q.val (step+1) 0 t := by
  have iv : (un8 step).val = step := num_val _ _ (show step < 256 by omega)
  have diff : 4#u8 - un8 step = ok (un8 (4-step)) := by
    rw [checked_sub _ _ (by rw [iv];exact hs.le),iv];rfl
  have hvv : (un8 (4-step)).val = 4-step := num_val _ _ (show 4-step < 256 by omega)
  obtain ⟨t,e,r⟩ := capture_four u v hv q g hg step hs.le _ hvv _ data s h
  obtain ⟨z,f,p⟩ := advance_group u q step hs _ (if active then b else a) data
  have addr := capture_counter u.a q (un8 step) (by rw [iv];exact hs)
  rw [iv] at addr
  have nt := step_more step hs
  unfold nextStep at nt
  refine ⟨t,if active then a else a.from_slice z,if active then b.from_slice z else b,?_,?_,
    captured_step u q.val step t r⟩
  · cases active <;>
      simp only [wots_sign_capture_single_loop0_loop0.body,nt,bind_ok,Aeneas.Std.uncurry,
        diff,Bool.false_eq_true,↓reduceIte,core.array.Array.as_slice,rust_primitives.slice.array_as_slice,
      core.slice.Slice.iter,rust_primitives.sequence.seq_from_slice,
      core.iter.traits.iterator.Iterator.enumerate.default,core.iter.adapters.enumerate.Enumerate.new,
        core.array.Array.as_mut_slice,rust_primitives.slice.array_as_mut_slice,Array.to_slice_mut]
        at e f ⊢ <;>
      erw [bind_ok,bind_ok,e,bind_ok,addr,bind_ok,f,bind_ok,bind_ok] <;> rfl
  · cases active <;> exact p

theorem capture_rounds (u : Capture) (v : Dig) (hv : v.val.map UScalar.val = wotsMtBytes u.msg)
    (q : Fin 16) (g : Usize) (hg : g.val = q.val) (step left : Nat) (hs : step+left = 4)
    (a b : Intermediate) (active : Bool) (even : active = true ↔ step%2 = 0)
    (data : HoldsGroup u q step (if active then a else b))
    (s : Slice U8) (h : Captured u q.val step 0 s) :
    ∃ t a' b', wots_sign_capture_single_loop0_loop0 4#u8 (stepRange step) (engineFor u.p)
      u.a.l u.a.t u.a.b s v a b g (un8 (q.val*4)) active = ok (t,a',b',true) ∧
      HoldsGroup u q 4 a' ∧ Captured u q.val 4 0 t := by
  induction left generalizing step a b active s with
  | zero =>
    rw [Nat.add_zero] at hs
    subst step
    have ha := even.mpr (by decide)
    subst active
    refine ⟨s,a,b,?_,data,h⟩
    have nt := step_stop
    unfold nextStep at nt
    rw [wots_sign_capture_single_loop0_loop0,loop.eq_def]
    simp only [Aeneas.Std.uncurry,wots_sign_capture_single_loop0_loop0.body,nt,bind_ok]
  | succ n ih =>
    obtain ⟨t,a',b',e,p,r⟩ := capture_next u v hv q g hg step (by omega) a b active data s h
    have parity : (!active) = true ↔ (step+1)%2 = 0 := by
      cases active <;> simp at even ⊢ <;> omega
    obtain ⟨z,c,d,run,hz,hw⟩ := ih (step+1) (by omega) a' b' (!active) parity p t r
    refine ⟨z,c,d,?_,hz,hw⟩
    rw [wots_sign_capture_single_loop0_loop0,loop.eq_def]
    dsimp only [Aeneas.Std.uncurry]
    erw [e,bind_ok];exact run

end Blincs.Direct
#print axioms Blincs.Direct.capture_rounds
#print axioms Blincs.Direct.capture_next
