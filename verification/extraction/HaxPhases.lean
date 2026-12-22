import HaxSchedule
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096


theorem phase1_rule (n : Nat) (hn : n ≤ 23)
    (k : Wide → RustM Masks) (goal : RustM Masks)
    (a : Bucket) (ha : a.Valid (40+n))
    (hk : ∀ a' : Bucket,
      a'.Valid 40 → a'.done 40 = a.done (40+n) →
      k (a'.words .U64) = goal) :
    phase1 n k (a.words .U64) = goal := by
  induction n generalizing a with
  | zero => exact hk a ha rfl
  | succ n ih =>
    rw [phase1,odd_inv_u64_correct (40+(n+1)) (by omega) (by omega)]
    simp only [bind_ok,Aeneas.Std.uncurry,Bucket.words]
    erw [cns_step_u64_correct a (40+(n+1)) (by omega) (by omega) ha,bind_ok]
    apply ih (by omega) (a.advance (40+(n+1)))
      (a.advance_valid (40+n) (by omega) ha)
    intro a' ha' ea
    exact hk a'
      ha' (ea.trans (a.advance_done (40+n)))

theorem phase2_rule (n : Nat) (hn : n ≤ 14)
    (k : Wide → Wide → RustM Masks) (goal : RustM Masks)
    (a b : Bucket) (ha : a.Valid (26+n)) (hb : b.Valid (26+n))
    (hk : ∀ a' b' : Bucket,
      a'.Valid 26 → a'.done 26 = a.done (26+n) →
      b'.Valid 26 → b'.done 26 = b.done (26+n) →
      k (a'.words .U64) (b'.words .U64) = goal) :
    phase2 n k (a.words .U64) (b.words .U64) = goal := by
  induction n generalizing a b with
  | zero => exact hk a b ha rfl hb rfl
  | succ n ih =>
    rw [phase2,odd_inv_u64_correct (26+(n+1)) (by omega) (by omega)]
    simp only [bind_ok,Aeneas.Std.uncurry,Bucket.words]
    erw [cns_step_u64_correct a (26+(n+1)) (by omega) (by omega) ha,bind_ok]
    dsimp only [Aeneas.Std.uncurry,Bucket.words]
    erw [cns_step_u64_correct b (26+(n+1)) (by omega) (by omega) hb,bind_ok]
    apply ih (by omega) (a.advance (26+(n+1))) (b.advance (26+(n+1)))
      (a.advance_valid (26+n) (by omega) ha)
      (b.advance_valid (26+n) (by omega) hb)
    intro a' b' ha' ea hb' eb
    exact hk a' b'
      ha' (ea.trans (a.advance_done (26+n)))
      hb' (eb.trans (b.advance_done (26+n)))

theorem phase3_rule (n : Nat) (hn : n ≤ 12)
    (k : Thin → Thin → Thin → RustM Masks) (goal : RustM Masks)
    (a b c : Bucket) (ha : a.Valid (14+n)) (hb : b.Valid (14+n)) (hc : c.Valid (14+n))
    (hk : ∀ a' b' c' : Bucket,
      a'.Valid 14 → a'.done 14 = a.done (14+n) →
      b'.Valid 14 → b'.done 14 = b.done (14+n) →
      c'.Valid 14 → c'.done 14 = c.done (14+n) →
      k (a'.words .U32) (b'.words .U32) (c'.words .U32) = goal) :
    phase3 n k (a.words .U32) (b.words .U32) (c.words .U32) = goal := by
  induction n generalizing a b c with
  | zero => exact hk a b c ha rfl hb rfl hc rfl
  | succ n ih =>
    rw [phase3,odd_inv_u32_correct (14+(n+1)) (by omega) (by omega)]
    simp only [bind_ok,Aeneas.Std.uncurry,Bucket.words]
    erw [cns_step_u32_correct a (14+(n+1)) (by omega) (by omega) ha,bind_ok]
    dsimp only [Aeneas.Std.uncurry,Bucket.words]
    erw [cns_step_u32_correct b (14+(n+1)) (by omega) (by omega) hb,bind_ok]
    dsimp only [Aeneas.Std.uncurry,Bucket.words]
    erw [cns_step_u32_correct c (14+(n+1)) (by omega) (by omega) hc,bind_ok]
    apply ih (by omega) (a.advance (14+(n+1))) (b.advance (14+(n+1))) (c.advance (14+(n+1)))
      (a.advance_valid (14+n) (by omega) ha)
      (b.advance_valid (14+n) (by omega) hb)
      (c.advance_valid (14+n) (by omega) hc)
    intro a' b' c' ha' ea hb' eb hc' ec
    exact hk a' b' c'
      ha' (ea.trans (a.advance_done (14+n)))
      hb' (eb.trans (b.advance_done (14+n)))
      hc' (ec.trans (c.advance_done (14+n)))

theorem phase4_rule (n : Nat) (hn : n ≤ 14)
    (k : Thin → Thin → Thin → Thin → RustM Masks) (goal : RustM Masks)
    (a b c d : Bucket) (ha : a.Valid n) (hb : b.Valid n) (hc : c.Valid n) (hd : d.Valid n)
    (hk : ∀ a' b' c' d' : Bucket,
      a'.Valid 0 → a'.done 0 = a.done n →
      b'.Valid 0 → b'.done 0 = b.done n →
      c'.Valid 0 → c'.done 0 = c.done n →
      d'.Valid 0 → d'.done 0 = d.done n →
      k (a'.words .U32) (b'.words .U32) (c'.words .U32) (d'.words .U32) = goal) :
    phase4 n k (a.words .U32) (b.words .U32) (c.words .U32) (d.words .U32) = goal := by
  induction n generalizing a b c d with
  | zero => exact hk a b c d ha rfl hb rfl hc rfl hd rfl
  | succ n ih =>
    rw [phase4,odd_inv_u32_correct (n+1) (by omega) (by omega)]
    simp only [bind_ok,Aeneas.Std.uncurry,Bucket.words]
    erw [cns_step_u32_correct a (n+1) (by omega) (by omega) ha,bind_ok]
    dsimp only [Aeneas.Std.uncurry,Bucket.words]
    erw [cns_step_u32_correct b (n+1) (by omega) (by omega) hb,bind_ok]
    dsimp only [Aeneas.Std.uncurry,Bucket.words]
    erw [cns_step_u32_correct c (n+1) (by omega) (by omega) hc,bind_ok]
    dsimp only [Aeneas.Std.uncurry,Bucket.words]
    erw [cns_step_u32_correct d (n+1) (by omega) (by omega) hd,bind_ok]
    apply ih (by omega) (a.advance (n+1)) (b.advance (n+1)) (c.advance (n+1)) (d.advance (n+1))
      (a.advance_valid n (by omega) ha)
      (b.advance_valid n (by omega) hb)
      (c.advance_valid n (by omega) hc)
      (d.advance_valid n (by omega) hd)
    intro a' b' c' d' ha' ea hb' eb hc' ec hd' ed
    exact hk a' b' c' d'
      ha' (ea.trans (a.advance_done n))
      hb' (eb.trans (b.advance_done n))
      hc' (ec.trans (c.advance_done n))
      hd' (ed.trans (d.advance_done n))

end Blincs.Direct
#print axioms Blincs.Direct.phase1_rule
#print axioms Blincs.Direct.phase2_rule
#print axioms Blincs.Direct.phase3_rule
#print axioms Blincs.Direct.phase4_rule
