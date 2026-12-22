import HaxPhases
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096


theorem shrink (n : Nat) (h : n < 2^32) :
    core.U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from (un64 n) =
      ok (core.result.Result.Ok (un32 n)) := by
  have v := v64 n (by omega)
  rw [check32 _ (by omega),checked_cast,v]

theorem narrowPair_ok (a b : Bucket) (ha : a.Valid 26) (hb : b.Valid 26)
    (k : Thin → Thin → RustM Masks) :
    narrowPair (a.words .U64) (b.words .U64) k = k (a.words .U32) (b.words .U32) := by
  obtain ⟨ac,_,ar⟩ := a.bounds 26 (by decide) (by decide) ha
  obtain ⟨bc,_,br⟩ := b.bounds 26 (by decide) (by decide) hb
  dsimp only [narrowPair,Bucket.words,Aeneas.Std.uncurry]
  simp only [shrink a.c ac,shrink a.r ar,shrink b.c bc,shrink b.r br,bind_ok,
    core.result.Result.expect]

theorem end_bit (b : Bucket) (h : b.Valid 0) :
    core.U64.Insts.CoreConvertFromBool.from (decide (un32 b.m > 0#u32)) =
      ok (un64 (Cns.mask (Cns.scan 0 b.m b.r b.c))) := by
  have hm := h.1
  simp only [core.U64.Insts.CoreConvertFromBool.from,decide_eq_true_eq,pos32 _ (by omega : b.m < 2^32),
    Cns.scan]
  by_cases p : b.m > 0
  · rw [ite_eq_left p,ite_eq_left p]
    rfl
  · rw [ite_eq_right p,ite_eq_right p]
    rfl

theorem lastBits_ok (a b c d : Bucket) (ha : a.Valid 0) (hb : b.Valid 0)
    (hc : c.Valid 0) (hd : d.Valid 0) :
    lastBits (a.words .U32) (b.words .U32) (c.words .U32) (d.words .U32) =
      ok (a.done 0,b.done 0,c.done 0,d.done 0) := by
  simp only [lastBits,Bucket.words,Aeneas.Std.uncurry,lift,bind_ok]
  erw [end_bit a ha,end_bit b hb,end_bit c hc,end_bit d hd]
  simp only [bind_ok,un64_or,Bucket.done]

theorem schedule_ok (a b c d : Bucket) (ha : a.Valid 63) (hb : b.Valid 40)
    (hc : c.Valid 26) (hd : d.Valid 14) :
    schedule (a.words .U64) (b.words .U64) (c.words .U32) (d.words .U32) =
      ok (a.done 63,b.done 40,c.done 26,d.done 14) := by
  unfold schedule
  apply phase1_rule 23 (by decide) _ _ a ha
  intro a1 ha1 ea1
  apply phase2_rule 14 (by decide) _ _ a1 b ha1 hb
  intro a2 b2 ha2 ea2 hb2 eb2
  rw [narrowPair_ok _ _ ha2 hb2]
  apply phase3_rule 12 (by decide) _ _ a2 b2 c ha2 hb2 hc
  intro a3 b3 c3 ha3 ea3 hb3 eb3 hc3 ec3
  apply phase4_rule 14 (by decide) _ _ a3 b3 c3 d ha3 hb3 hc3 hd
  intro a4 b4 c4 d4 ha4 ea4 hb4 eb4 hc4 ec4 hd4 ed4
  rw [lastBits_ok _ _ _ _ ha4 hb4 hc4 hd4,ea4,eb4,ec4,ed4,ea3,eb3,ec3,ea2,eb2,ea1]

end Blincs.Direct
#print axioms Blincs.Direct.shrink
#print axioms Blincs.Direct.narrowPair_ok
#print axioms Blincs.Direct.end_bit
#print axioms Blincs.Direct.lastBits_ok
#print axioms Blincs.Direct.schedule_ok
