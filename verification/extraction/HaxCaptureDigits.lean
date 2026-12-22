import RustCoreCapture
import HaxCaptureCopy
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

theorem layer_size : blincs_verify.__internal.WOTS_LAYER_LEN = ok (us 1024) := by
  rw [blincs_verify.__internal.WOTS_LAYER_LEN,WOTS_LAYER_LEN,WOTS_LEN,N]
  exact times _ _ (by simp)

theorem compact_digits (d : ShortBlock) :
    ∃ v, coding.wots_mt_unrank d = ok v ∧ v.val.map UScalar.val = wotsMtBytes (nodeOf d) := by
  rw [coding.wots_mt_unrank,blincs_verify.__internal.wots_mt_unrank]
  exact wots_mt_unrank_correct d

theorem digit_at (d : Node) (v : Dig) (hv : v.val.map UScalar.val = wotsMtBytes d)
    (i : Usize) (c : Fin 64) (hc : i.val = c.val) :
    ∃ z, Array.index_usize v i = ok z ∧ z.val = verStepOf suite d c := by
  have h : i.val < v.val.length := by rw [v.property,hc];exact c.isLt
  let z := v.val[i.val]
  have r : v.val[i.val]? = some z := List.getElem?_eq_getElem h
  have q : (wotsMtBytes d)[c.val]? = some z.val := by
    rw [← hv,← hc,List.getElem?_map,r];rfl
  rw [List.getElem?_eq_getElem (by rw [wotsMtBytes_len];exact c.isLt),Option.some.injEq] at q
  exact ⟨z,fetch_at _ _ _ r,q.symm⟩

structure Capture where
  a : WotsAt
  sk : SecretKey
  p : Seed
  msg : Node

def Capture.point (u : Capture) (s : Nat) (c : Fin 64) :=
  chainIter (u.a.step u.p c) 0 s (u.a.prf u.sk c)

def Capture.cut (u : Capture) (c : Fin 64) := cutPointOf suite u.msg c
def Capture.block (u : Capture) (c : Fin 64) := shortOf (u.point (u.cut c) c)
def Capture.wire (u : Capture) := wire16 (List.ofFn u.block)

theorem capture_test (u : Capture) (c : Fin 64) (step : Nat) (hs : step ≤ 4)
    (z b : U8) (hz : z.val = verStepOf suite u.msg c) (hb : b.val = 4-step) :
    z = b ↔ u.cut c = step := by
  have bd := verStepOf_le4 suite u.msg c
  unfold Capture.cut cutPointOf
  constructor
  · intro e;have := congrArg UScalar.val e;omega
  · intro e;apply UScalar.eq_of_val_eq;omega

theorem chainNo_injective {q r : Fin 16} {i j : Fin 4} (h : chainNo q i = chainNo r j) :
    q = r ∧ i = j := by
  have t := congrArg Fin.val h
  dsimp only [chainNo] at t
  constructor <;> apply Fin.ext <;> omega

/-- All prior groups, prior steps of this group, and the already scanned
    lanes of this step contain their exact final signature block. -/
def Captured (u : Capture) (q step k : Nat) (s : Slice U8) :=
  s.val.length = 1024 ∧ ∀ (r : Fin 16) (j : Fin 4),
    r.val < q ∨ (r.val = q ∧ (u.cut (chainNo r j) < step ∨
      (u.cut (chainNo r j) = step ∧ j.val < k))) →
    Window16 s.val (chainNo r j).val (u.block (chainNo r j))

theorem captured_init (u : Capture) (s : Slice U8) (h : s.val.length = 1024) :
    Captured u 0 0 0 s := by
  refine ⟨h,?_⟩;intro r j g;omega

theorem captured_step (u : Capture) (q step : Nat) (s : Slice U8)
    (h : Captured u q step 4 s) : Captured u q (step+1) 0 s := by
  refine ⟨h.1,?_⟩
  intro r j g
  exact h.2 r j (by omega)

theorem captured_group (u : Capture) (q : Nat) (s : Slice U8)
    (h : Captured u q 4 4 s) : Captured u (q+1) 0 0 s := by
  refine ⟨h.1,?_⟩
  intro r j g
  have le : u.cut (chainNo r j) ≤ 4 := Nat.sub_le _ _
  exact h.2 r j (by omega)

theorem captured_done (u : Capture) (s : Slice U8) (h : Captured u 16 0 0 s) : s.val = u.wire := by
  apply windows_complete u.block s.val h.1
  intro c
  let r : Fin 16 := ⟨c.val/4,by omega⟩
  let j : Fin 4 := ⟨c.val%4,by omega⟩
  have e : c = chainNo r j := by apply Fin.ext;dsimp only [chainNo,r,j];omega
  rw [e];exact h.2 r j (Or.inl r.isLt)

theorem captured_skip (u : Capture) (q : Fin 16) (i : Fin 4) (step : Nat) (s : Slice U8)
    (h : Captured u q.val step i.val s) (ne : u.cut (chainNo q i) ≠ step) :
    Captured u q.val step (i.val+1) s := by
  refine ⟨h.1,?_⟩
  intro r j g
  by_cases a : r.val = q.val
  · have eq : r = q := Fin.ext a
    subst r
    by_cases b : j.val = i.val
    · have e : j = i := Fin.ext b
      subst j;exact h.2 q i (by omega)
    · exact h.2 q j (by omega)
  · exact h.2 r j (by omega)

theorem captured_write (u : Capture) (q : Fin 16) (i : Fin 4) (step : Nat) (s : Slice U8)
    (h : Captured u q.val step i.val s) (okCut : u.cut (chainNo q i) = step)
    (x : ShortBlock) (hx : nodeOf x = u.point step (chainNo q i)) (c : Usize)
    (hc : c.val = (chainNo q i).val) :
    ∃ t, copy16 s c x = ok t ∧ Captured u q.val step (i.val+1) t := by
  have b : x = u.block (chainNo q i) := by rw [Capture.block,okCut,← hx,short_inverse]
  have fit : (c.val+1)*16 ≤ s.val.length := by rw [h.1,hc];omega
  obtain ⟨t,e,z⟩ := copy16_ok s c x (by rw [hc];omega) fit
  obtain ⟨here,there⟩ := window_after_write s.val c.val x fit
  rw [← z] at here there
  refine ⟨t,e,by rw [z,List.length_setSlice!,h.1],?_⟩
  intro r j g
  by_cases a : (chainNo r j).val = c.val
  · have d : chainNo r j = chainNo q i := Fin.ext (a.trans hc)
    rw [d,← b,← hc];exact here
  · apply there _ _ a
    apply h.2
    rw [hc] at a
    by_cases eq : j.val = i.val ∧ r.val = q.val
    · exact False.elim (a (by rw [Fin.ext eq.1,Fin.ext eq.2]))
    · omega

end Blincs.Direct
#print axioms Blincs.Direct.captured_skip
#print axioms Blincs.Direct.captured_write
#print axioms Blincs.Direct.layer_size
#print axioms Blincs.Direct.compact_digits
#print axioms Blincs.Direct.digit_at
#print axioms Blincs.Direct.capture_test
#print axioms Blincs.Direct.chainNo_injective
#print axioms Blincs.Direct.captured_init
#print axioms Blincs.Direct.captured_step
#print axioms Blincs.Direct.captured_group
#print axioms Blincs.Direct.captured_done
