import HaxTopWrapper
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd
open BlincsViews blake3_servil_core throughput
open ControlFlow


variable {S E : Type}
variable {U M : Type}
open Capped

open blincs.compact

/-- Require both translated configurations on the same 64 seed bytes. -/
def KeyOutput (k : Key) (a : blincs.SignetId) : Prop :=
  let x := seedOf (Entropy.pack k)
  let out := CompactSignet.mk x (secretOf k) a
  CompactSignet.from_seed x = ok out ∧ CompactSignet.from_seed_core x = ok out

theorem key_output (k : Key) :
    ∃ a, KeyOutput k a ∧ nativeBytes a.bytes.val = keyGen k := by
  have h := from_seed_correct (seedOf (Entropy.pack k))
  simp only [seed_of_bytes,Entropy.unpack_pack] at h
  obtain ⟨a,v,eq⟩ := h
  exact ⟨a,⟨v,by rw [compact_seed_modes];exact v⟩,eq⟩

theorem key_bytes {k : Key} {a : blincs.SignetId} (h : KeyOutput k a) :
    nativeBytes a.bytes.val = keyGen k := by
  obtain ⟨id,out,eq⟩ := key_output k
  have same := RustM.ok_injective (h.1.symm.trans out.1)
  have z : a = id := congrArg CompactSignet.id same
  rw [z,eq]

theorem host_roundtrip {k : Key} {a : blincs.SignetId} (h : KeyOutput k a) (coins : Seed) (m : Msg) :
    strictAccept a m (sign k coins m) := by
  rw [strict_iff,key_bytes h,sign_verify]

variable {users n per : Nat}

/-- Same finite player and per-user history as the paper. Keys and
    acceptance use translations. The signing oracle is the reference signer. -/
def streamingWins : Event users Msg n per := fun (a,tp,_) =>
  let keys := fun u => Key.mk (tp.skSeed u) (tp.P u)
  ∃ ids : Fin users → blincs.SignetId, (∀ u, KeyOutput (keys u) (ids u)) ∧
    let vks := fun u => nativeBytes (ids u).bytes.val
    let reply := fun (j : Nat) (q : Fin users × Msg) => sign (keys q.1) (tp.opt j) q.2
    let ex := runOracle (logOracle reply) (0,[]) (a.play vks)
    strictAccept (ids ex.2.1) ex.2.2.1 ex.2.2.2 ∧
      ∀ q ∈ userHistory ex.1.2 ex.2.1, ¬(q.1 = ex.2.2.1 ∧ q.2 = ex.2.2.2)

theorem streaming_wins_iff (z : Trial users Msg n per) : streamingWins z ↔ wins z := by
  rcases z with ⟨a,tp,w⟩
  let keys := fun u => Key.mk (tp.skSeed u) (tp.P u)
  constructor
  · rintro ⟨ids,h,v⟩
    have step (u : Fin users) : nativeBytes (ids u).bytes.val = keyGen (keys u) := key_bytes (h u)
    simp only [strict_iff,step] at v
    exact v
  · intro v
    have h : ∀ u : Fin users, ∃ id, KeyOutput (keys u) id := fun u =>
      (key_output (keys u)).imp fun _ q => q.1
    choose ids out using h
    refine ⟨ids,out,?_⟩
    have step (u : Fin users) : nativeBytes (ids u).bytes.val = keyGen (keys u) := key_bytes (out u)
    simp only [strict_iff,step]
    exact v

theorem streaming_bound (cap : Cap) (c : FinDist (Player users Msg n per))
    (hu : users ≤ 10^15) (hc : 0 < totalW c) :
    let d := runs alphabet c
    let T := totalW d; let G := mass d (good cap); let B := denominator cap
    0 < G ∧ mass d streamingWins * G * B ≤
      numerator users cap * T * G + prfs suite d * G * B + post suite d cap * T * B := by
  intro d T G B
  rw [mass_congr d streamingWins wins streaming_wins_iff]
  exact executable_bound cap c hu hc

end Blincs.Direct
#print axioms Blincs.Direct.key_output
#print axioms Blincs.Direct.key_bytes
#print axioms Blincs.Direct.host_roundtrip
#print axioms Blincs.Direct.streaming_wins_iff
#print axioms Blincs.Direct.streaming_bound
