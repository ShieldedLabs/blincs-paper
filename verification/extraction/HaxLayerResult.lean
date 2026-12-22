import HaxLayerWire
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

def WotsFrame.tip (w : WotsFrame) (c : Fin 64) :=
  chainIter (w.a.step w.p c) (cutPointOf suite (nodeOf w.digest) c)
    (verStepOf suite (nodeOf w.digest) c) (nodeOf (w.blocks c))

def WotsFrame.key (w : WotsFrame) :=
  verifyWotsPk suite w.p w.a.layer w.a.t.val w.a.b.val (nodeOf w.digest)
    (nodeOf ∘ w.blocks)

def WotsFrame.middle (w : WotsFrame) (j : Fin 4) :=
  shortOf (Stream.mid (w.a.hash4 w.p) j (fun i => w.tip (frameIx j i)))

theorem frame_endpoint (w : WotsFrame) (j : Fin 4) :
    (w.part j).endpoint (w.group j) = fun i => w.tip (frameIx j i) := by
  funext i
  have same : (w.part j).chain i = frameIx j i := by
    apply Fin.ext
    simp only [WotsFrame.part,WotsChunk.chain,WotsChunk.base,frameIx,Nat.mul_comm]
  rw [WotsChunk.endpoint,same,frame_slot]
  rfl

theorem middle_key (w : WotsFrame) :
    w.a.hash4 w.p 2 0 (nodeOf (w.middle 0)) (nodeOf (w.middle 1))
      (nodeOf (w.middle 2)) (nodeOf (w.middle 3)) = w.key := by
  simp only [WotsFrame.middle,short_value]
  exact Stream.chunks_ok (w.a.hash4 w.p) suite.defNode w.tip

theorem layer_chunk (w : WotsFrame) (v : Dig)
    (hv : v.val.map UScalar.val = wotsMtBytes (nodeOf w.digest))
    (j : Fin 4) (n : Usize) (hn : n.val = j.val)
    (x : Roots) (t : Counters16) (idx : ShortBlock) (o : Roots) (c : Ctr4) :
    ∃ r y a b q d, verify_wots_chunk16 (keyed w.p) w.a.l w.a.t w.a.b
      v n (w.group j) x t idx o c = ok (w.middle j,r,y,a,b,q,d) := by
  obtain ⟨out,r,y,a,b,q,run,_,h⟩ := verify_wots_chunk16_correct (w.part j) v hv n hn
    (w.group j) x t idx o c
  have eo : out = w.middle j := by
    rw [← short_inverse out,h,frame_endpoint]
    rfl
  rw [eo] at run
  exact ⟨r,y,a,b,q,_,run⟩

theorem layer_last_call (w : WotsFrame) (m : Intermediate) (s : Slice ShortBlock)
    (data : s.val = List.ofFn w.middle) :
    ∃ b, core.slice.SliceArray.as_flattened (m.from_slice s).to_slice = ok b ∧
      t_wots_quad w.a.l w.a.t w.a.b 2#u8 0#u8 = ok (w.a.ctr 2 0) ∧
      compress_at_n (keyed w.p) b (w.a.ctr 2 0) = ok (shortOf w.key) := by
  have h : s.val = fourNodes w.middle := by
    rw [data];simp only [List.ofFn_succ,List.ofFn_zero];rfl
  obtain ⟨b,flat,v⟩ := flat_four m s _ h
  obtain ⟨out,run,hout⟩ := verify_quad_call w.a w.p 2 0 (by decide) (by decide) b _ v
  have eo : out = shortOf w.key := by rw [← short_inverse out,hout,middle_key]
  rw [eo] at run
  exact ⟨b,flat,vquad_address w.a 2#u8 0 (by decide) (by decide),run⟩

end Blincs.Direct
#print axioms Blincs.Direct.frame_endpoint
#print axioms Blincs.Direct.middle_key
#print axioms Blincs.Direct.layer_chunk
#print axioms Blincs.Direct.layer_last_call
