import HaxWotsModes
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open BlincsViews blake3_servil_core throughput
open blincs.one_time

structure WotsAt where
  l : U8
  t : U32
  b : U16
  hl : l.val < 3
  ht : t.val < 2^22
  hb : b.val < 2^14

def WotsAt.layer (a : WotsAt) : Fin 3 := ⟨a.l.val,a.hl⟩
def WotsAt.addr (a : WotsAt) (c s : Nat) := tWotsCh a.l.val a.t.val a.b.val c s
def WotsAt.quad (a : WotsAt) (l i : Nat) := tWotsQuad a.l.val a.t.val a.b.val l i
def WotsAt.ctr (a : WotsAt) (l i : Nat) := un64 (a.quad l i)
def WotsAt.start (a : WotsAt) (q : Fin 16) := un64 (a.addr (q.val*4) 0)
def chainNo (q : Fin 16) (i : Fin 4) : Fin 64 := ⟨q.val*4+i.val,by omega⟩

theorem wchain_bound (a : WotsAt) (c s : Nat) (hc : c < 64) (hs : s < 4) :
    a.addr c s < 2^64 := by
  have := a.hl;have := a.ht;have := a.hb
  unfold WotsAt.addr tWotsCh payWotsCh;omega

theorem wquad_bound (a : WotsAt) (l i : Nat) (hl : l < 4) (hi : i < 16) :
    a.quad l i < 2^64 := by
  have := a.hl;have := a.ht;have := a.hb
  unfold WotsAt.quad tWotsQuad payWotsQuad;omega

theorem wchain_addr (a : WotsAt) (c s : U8) (hc : c.val < 64) (hs : s.val < 4) :
    blincs_verify.__internal.t_wots_chain a.l a.t a.b c s = ok (un64 (a.addr c.val s.val)) := by
  have hl : a.l.val < 2^2 := Nat.lt_trans a.hl (by decide)
  obtain ⟨w,z,r,_⟩ := t_wots_chain_correct (BitVec.ofNat 2 a.l.val)
    (BitVec.ofNat 22 a.t.val) (BitVec.ofNat 14 a.b.val) (BitVec.ofNat 6 c.val) (BitVec.ofNat 2 s.val)
  erw [widened a.l _ hl,widened a.t _ a.ht,widened a.b _ a.hb,widened c 6 hc,widened s 2 hs] at z
  simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hl,Nat.mod_eq_of_lt a.ht,
    Nat.mod_eq_of_lt a.hb,Nat.mod_eq_of_lt hc,Nat.mod_eq_of_lt hs] at r
  rw [blincs_verify.__internal.t_wots_chain,z,num_same w _ r]
  rfl

theorem wquad_addr (a : WotsAt) (l i : U8) (hl : l.val < 4) (hi : i.val < 16) :
    blincs_verify.__internal.t_wots_quad a.l a.t a.b l i = ok (a.ctr l.val i.val) := by
  have ha : a.l.val < 2^2 := Nat.lt_trans a.hl (by decide)
  obtain ⟨w,z,r,_⟩ := t_wots_quad_correct (BitVec.ofNat 2 a.l.val)
    (BitVec.ofNat 22 a.t.val) (BitVec.ofNat 14 a.b.val) (BitVec.ofNat 2 l.val) (BitVec.ofNat 4 i.val)
  erw [widened a.l _ ha,widened a.t _ a.ht,widened a.b _ a.hb,widened l 2 hl,widened i 4 hi] at z
  simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt a.ht,
    Nat.mod_eq_of_lt a.hb,Nat.mod_eq_of_lt hl,Nat.mod_eq_of_lt hi] at r
  rw [blincs_verify.__internal.t_wots_quad,z,num_same w _ r]
  rfl

theorem wquad_lane (a : WotsAt) (l : Nat) (hl : l < 4) (i : U64) (hi : i.val < 16) :
    a.ctr l 0 + i = ok (a.ctr l i.val) := by
  have h : (a.ctr l 0).val = a.quad l 0 := num_val _ _ (wquad_bound a l 0 hl (by decide))
  have v : (a.ctr l 0).val+i.val = a.quad l i.val := by
    rw [h];unfold WotsAt.quad tWotsQuad payWotsQuad;omega
  rw [checked_add _ _ (by rw [v];exact wquad_bound a l _ hl hi),v];rfl

theorem wchain_start (a : WotsAt) (q : Fin 16) :
    (a.start q).val = a.addr (q.val*4) 0 :=
  num_val _ _ (wchain_bound a _ _ (by omega) (by decide))

theorem wchain_room (a : WotsAt) (q : Fin 16) : (a.start q).val%4+4 ≤ 4 := by
  rw [wchain_start];unfold WotsAt.addr tWotsCh payWotsCh;omega

theorem offset_value (t : U64) (i : Nat) : (BlincsViews.offset t i).val = (t.val+i)%2^64 := rfl

theorem wchain_linear (a : WotsAt) (q i s : Nat) :
    a.addr (q*4) 0 + (i*4+s) = a.addr (q*4+i) s := by
  unfold WotsAt.addr tWotsCh payWotsCh
  rw [Nat.add_mul,Nat.add_zero,Nat.add_assoc,Nat.add_assoc,Nat.add_assoc,Nat.add_assoc]
  simp only [Nat.add_assoc,show 2^2 = 4 by decide]

theorem offset_exact (t : U64) (i j : Nat) (h : t.val+i = j) (h' : j < 2^64) :
    (BlincsViews.offset t i).val = j := by
  rw [offset_value,h,Nat.mod_eq_of_lt h']

theorem wchain_lane (a : WotsAt) (q : Fin 16) (i : Fin 4) (s : Nat) (hs : s < 4) :
    (BlincsViews.offset (a.start q) (i.val*4+s)).val = a.addr (chainNo q i).val s := by
  apply offset_exact
  · exact (congrArg (fun n => n + (i.val*4+s)) (wchain_start a q)).trans
      (wchain_linear a q.val i.val s)
  · exact wchain_bound a _ _ (chainNo q i).isLt hs

end Blincs.Direct
#print axioms Blincs.Direct.wchain_bound
#print axioms Blincs.Direct.wquad_bound
#print axioms Blincs.Direct.wchain_addr
#print axioms Blincs.Direct.wquad_addr
#print axioms Blincs.Direct.wquad_lane
#print axioms Blincs.Direct.wchain_start
#print axioms Blincs.Direct.wchain_room
#print axioms Blincs.Direct.offset_value
#print axioms Blincs.Direct.wchain_lane
#print axioms Blincs.Direct.wchain_linear
#print axioms Blincs.Direct.offset_exact
