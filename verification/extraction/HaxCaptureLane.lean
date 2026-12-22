import HaxSharedIter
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

theorem same_last_scan (v : Dig) (g : Usize) :
    wots_sign_capture_single_loop0_loop1.body v g = wots_sign_capture_single_loop0_loop0_loop0.body v g 0#u8 := by
  funext it s
  simp only [wots_sign_capture_single_loop0_loop1.body,wots_sign_capture_single_loop0_loop0_loop0.body]

theorem last_scan (it : SharedIt ShortBlock) (s : Slice U8) (v : Dig) (g : Usize) :
    wots_sign_capture_single_loop0_loop1 it s v g = wots_sign_capture_single_loop0_loop0_loop0 it s v g 0#u8 := by
  simp only [wots_sign_capture_single_loop0_loop1,wots_sign_capture_single_loop0_loop0_loop0,same_last_scan]

theorem capture_lane (u : Capture) (v : Dig) (hv : v.val.map UScalar.val = wotsMtBytes u.msg)
    (q : Fin 16) (g : Usize) (hg : g.val = q.val)
    (step : Nat) (hs : step ≤ 4) (b : U8) (hb : b.val = 4-step)
    (it t : SharedIt ShortBlock) (i : Fin 4) (hi : it.count.val = i.val)
    (x : ShortBlock) (hx : nodeOf x = u.point step (chainNo q i))
    (s : Slice U8) (h : Captured u q.val step i.val s)
    (nt : sharedNext ShortBlock it = ok (some (it.count,x),t)) :
    ∃ z, wots_sign_capture_single_loop0_loop0_loop0.body v g b it s = ok (cont (t,z)) ∧
      Captured u q.val step (i.val+1) z := by
  let off := us (g.val*(4#usize).val)
  have m : g.val*(4#usize).val < 2^32 := by simp;omega
  have eo : off.val = q.val*4 := by rw [show off.val = _ from usval _ m,hg];rfl
  have n : off.val+it.count.val < 2^32 := by omega
  let c := us (off.val+it.count.val)
  have hc : c.val = (chainNo q i).val := by rw [show c.val = _ from usval _ n,eo,hi];rfl
  obtain ⟨d,r,z⟩ := digit_at u.msg v hv c (chainNo q i) hc
  have test := capture_test u (chainNo q i) step hs d b z hb
  unfold sharedNext at nt
  by_cases eq : d = b
  · obtain ⟨y,cp,hy⟩ := captured_write u q i step s h (test.mp eq) x hx c hc
    refine ⟨y,?_,hy⟩
    simp only [wots_sign_capture_single_loop0_loop0_loop0.body,nt,bind_ok,Aeneas.Std.uncurry,
      times _ _ m,export_n]
    erw [plus _ _ n,bind_ok,r,bind_ok,ite_eq_left eq]
    have e : (do let z ← copy16 s c x
                 ok (cont (t,z) : ControlFlow _ (Slice U8))) =
        ok (cont (t,y)) := by rw [cp];erw [bind_ok]
    simp only [copy16,bytesMut,Aeneas.Std.bind_assoc,bind_ok,Aeneas.Std.uncurry] at e
    exact e
  · refine ⟨s,?_,captured_skip u q i step s h (mt test.mpr eq)⟩
    simp only [wots_sign_capture_single_loop0_loop0_loop0.body,nt,bind_ok,Aeneas.Std.uncurry,
      times _ _ m]
    erw [plus _ _ n,bind_ok,r,bind_ok,ite_eq_right eq]

end Blincs.Direct
#print axioms Blincs.Direct.same_last_scan
#print axioms Blincs.Direct.last_scan
#print axioms Blincs.Direct.capture_lane
