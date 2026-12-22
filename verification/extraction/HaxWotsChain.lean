import HaxWotsAddress
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open BlincsViews blake3_servil_core throughput
open blincs.one_time

def WotsAt.prf (a : WotsAt) (sk : SecretKey) (c : Fin 64) :=
  suite.prfWots (bytesOf sk.sk_seed) a.layer a.t.val a.b.val c

def WotsAt.step (a : WotsAt) (p : Seed) (c : Fin 64) :=
  suite.wotsStep p a.l.val a.t.val a.b.val c.val

def WotsAt.tip (a : WotsAt) (sk : SecretKey) (p : Seed) (c : Fin 64) :=
  chainIter (a.step p c) 0 4 (a.prf sk c)

theorem chain_map {α β : Type} (f : α → β) (u : Nat → α → α) (v : Nat → β → β)
    (h : ∀ i x, i < 4 → f (u i x) = v i (f x)) (s n : Nat) (x : α) (hn : s+n ≤ 4) :
    f (chainIter u s n x) = chainIter v s n (f x) := by
  induction n generalizing s x with
  | zero => rfl
  | succ n ih =>
    rw [chainIter,chainIter,ih _ _ (by omega),h _ _ (by omega)]

theorem wchain_correct (a : WotsAt) (p : Seed) (q : Fin 16) (i : Fin 4) (x : ShortBlock)
    (k : Nat) (hk : k ≤ 4) :
    nodeOf ((keyed p).chain (a.start q) 4#u32 i.val k x) =
      chainIter (a.step p (chainNo q i)) 0 k (nodeOf x) := by
  unfold TreeHasher.chain
  apply chain_map _ _ _ _ _ _ _ (by omega)
  intro s y hs
  simp only [keyed,first_half,show (4#u32).val = 4 by rfl,wchain_lane a q i s hs]
  rfl

theorem wots_seed_group (a : WotsAt) (sk : SecretKey) (q : Fin 16)
    (out : Slice ShortBlock) (size : out.val.length = 4) :
    ∃ v, sk.wots_prf_range a.l a.t a.b (un8 (q.val*2)) out = ok v ∧
      v.val.length = 4 ∧ ∀ i : Fin 4, ∃ y, v.val[i.val]? = some y ∧
        nodeOf y = a.prf sk (chainNo q i) := by
  have hl : a.l.val < 2^2 := Nat.lt_trans a.hl (by decide)
  have hc : (un8 (q.val*2)).val = q.val*2 := num_val _ _ (show q.val*2 < 256 by omega)
  have hj : (un8 (q.val*2)).val < 2^5 := by rw [hc];omega
  have u : (BitVec.ofNat 2 a.l.val).toNat = a.l.val :=
    (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt hl)
  have d : (BitVec.ofNat 5 (un8 (q.val*2)).val).toNat = q.val*2 := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hj,hc]
  obtain ⟨v,h,len,all⟩ := compact_wots_group sk (BitVec.ofNat 2 a.l.val)
    (by rw [u];exact a.hl) (BitVec.ofNat 22 a.t.val) (BitVec.ofNat 14 a.b.val)
    (BitVec.ofNat 5 (un8 (q.val*2)).val) (by rw [d];omega) out size
  erw [wots_range_modes,widened a.l _ hl,widened a.t _ a.ht,widened a.b _ a.hb,
    widened (un8 (q.val*2)) _ hj] at h
  refine ⟨v,h,len,?_⟩
  intro i
  obtain ⟨y,e,g⟩ := all i
  refine ⟨y,e,g.trans ?_⟩
  unfold WotsAt.prf
  congr 1
  · apply Fin.ext;exact u
  · rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt a.ht]
  · rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt a.hb]
  · apply Fin.ext;dsimp only [chainNo];rw [d];omega

end Blincs.Direct
#print axioms Blincs.Direct.chain_map
#print axioms Blincs.Direct.wchain_correct
#print axioms Blincs.Direct.wots_seed_group
