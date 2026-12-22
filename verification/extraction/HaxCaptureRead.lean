import HaxCapture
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


theorem window_unique (xs : List U8) (i : Nat) (x y : ShortBlock)
    (h : Window16 xs i x) (g : Window16 xs i y) : x = y := by
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem
  · rw [x.property,y.property]
  intro j hj hk
  rw [x.property] at hj
  have e := (h j hj).symm.trans (g j hj)
  rw [List.getElem?_eq_getElem (by rw [x.property];exact hj),List.getElem?_eq_getElem hk,
    Option.some.injEq] at e
  exact e

theorem capture_windows (u : Capture) (c : Fin 64) :
    Window16 u.wire c.val (u.block c) := by
  apply window_in_wire
  rw [List.getElem?_ofFn,dite_eq_left c.isLt]

/-- Every way of reading the 64 consecutive blocks from the returned
    slice reconstructs exactly the returned 16-byte key. -/
theorem capture_readback (a : WotsAt) (sk : SecretKey) (p : Seed)
    (d : ShortBlock) (buf : Slice U8) (len : buf.val.length = 1024) :
    ∃ pub out, wots_sign_capture_single sk (engineFor p) a.l a.t a.b d buf = ok (pub,out) ∧
      nativeBytes out.val = (List.ofFn fun c : Fin 64 =>
        (chainIter (suite.wotsStep p a.layer.val a.t.val a.b.val c.val) 0
          (cutPointOf suite (nodeOf d) c)
          (suite.prfWots (bytesOf sk.sk_seed) a.layer a.t.val a.b.val c)).val).flatten ∧
      ∀ blocks : Fin 64 → ShortBlock, (∀ c, Window16 out.val c.val (blocks c)) →
        verifyWotsPk suite p a.layer a.t.val a.b.val (nodeOf d)
          (fun c => nodeOf (blocks c)) = nodeOf pub := by
  let u : Capture := ⟨a,sk,p,nodeOf d⟩
  obtain ⟨out,r,b⟩ := wots_sign_capture_single_correct a sk p d buf len
  refine ⟨shortOf (a.pk sk p),out,r,by rw [b];exact capture_bytes u,?_⟩
  intro blocks h
  rw [b] at h
  have e : blocks = u.block := funext fun c => window_unique _ _ _ _ (h c) (capture_windows u c)
  rw [e,short_value]
  exact capture_roundtrip u

end Blincs.Direct
#print axioms Blincs.Direct.window_unique
#print axioms Blincs.Direct.capture_windows
#print axioms Blincs.Direct.capture_readback
