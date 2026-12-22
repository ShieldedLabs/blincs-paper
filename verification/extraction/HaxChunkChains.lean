import HaxChunkProgress
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open BlincsViews blake3_servil_core throughput
open ControlFlow


theorem chunk_rounds (u : WotsChunk) (v : Dig) (hv : v.val.map UScalar.val = wotsMtBytes u.msg)
    (base : Usize) (hb : base.val = u.base) (first : Roots)
    (step left : Nat) (hs : step+left = 4) (g x : Roots) (t : Counters16) (idx : ShortBlock) (o : Roots)
    (shape : nodeOf ∘ nodes16 g = u.position first step) :
    ∃ r y a b q, verify_wots_chunk16_loop0 (stepRange step) (keyed u.p) u.a.l u.a.t u.a.b
        v g x t idx o base = ok (r,y,a,b,q) ∧ nodeOf ∘ nodes16 r = u.endpoint first := by
  induction left generalizing step g x t idx o with
  | zero =>
    rw [Nat.add_zero] at hs
    subst step
    refine ⟨g,x,t,idx,o,?_,shape.trans (position_end u first)⟩
    have nt := step_stop
    unfold nextStep at nt
    rw [verify_wots_chunk16_loop0,loop.eq_def]
    simp only [Aeneas.Std.uncurry,verify_wots_chunk16_loop0.body,nt,bind_ok]
  | succ n ih =>
    obtain ⟨r,y,a,b,q,st,d⟩ := chunk_stage u v hv base hb step (by omega) g x t idx o
    obtain ⟨rr,yy,aa,bb,qq,run,endpts⟩ := ih (step+1) (by omega) r y a b q
      (chunk_progress u step (by omega) first g r shape d)
    refine ⟨rr,yy,aa,bb,qq,?_,endpts⟩
    rw [verify_wots_chunk16_loop0,loop.eq_def]
    dsimp only [Aeneas.Std.uncurry]
    erw [st,bind_ok];exact run

theorem chunk_chains (u : WotsChunk) (v : Dig) (hv : v.val.map UScalar.val = wotsMtBytes u.msg)
    (base : Usize) (hb : base.val = u.base)
    (g x : Roots) (t : Counters16) (idx : ShortBlock) (o : Roots) :
    ∃ r y a b q, verify_wots_chunk16_loop0 ⟨0#u8,WOTS_STEPS⟩ (keyed u.p) u.a.l u.a.t u.a.b
        v g x t idx o base = ok (r,y,a,b,q) ∧ nodeOf ∘ nodes16 r = u.endpoint g := by
  rw [WOTS_STEPS]
  exact chunk_rounds u v hv base hb g 0 4 rfl g x t idx o (position_start u g)

end Blincs.Direct
#print axioms Blincs.Direct.chunk_rounds
#print axioms Blincs.Direct.chunk_chains
