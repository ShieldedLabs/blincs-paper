import BlincsHash

/- Public byte interface. The two halves of one generated seed are kept together.
   The caller supplies fresh random coins. No entropy source is modeled here. -/
namespace Blincs
open SlincsV2EndToEnd SlincsV2Prob Sample Capped
structure Key where
  secret : Seed
  publicSeed : Seed

def keyGen (k : Key) : List UInt8 :=
  concreteEncVK (k.publicSeed, keyGenTopG0 suite k.publicSeed (suite.prfWots k.secret))

def sign (k : Key) (opt : Seed) (m : Msg) : List UInt8 :=
  let salt := suite.prfMsg (suite.prfSkPrf k.secret k.publicSeed) opt m
  concreteEncSig (signLazyG0 suite k.publicSeed (suite.prfFors k.secret)
    (suite.prfWots k.secret) salt m)

def verify (vk : List UInt8) (m : Msg) (sig : List UInt8) : Bool :=
  match concreteDecVK vk, concreteDecSig sig with
  | some (p,root), some s => decide (verifyRoot suite p m s = root)
  | _, _ => false

theorem decoded_wellFormed {sig : List UInt8} {s : Sig128 Node Seed}
    (h : concreteDecSig sig = some s) : s.wellFormed := by
  unfold concreteDecSig at h
  split at h
  · cases h
    constructor
    · intro i; exact List.length_ofFn
    · rintro ⟨l,hl⟩; have : l=0 ∨ l=1 ∨ l=2 := by omega
      rcases this with rfl|rfl|rfl <;> exact List.length_ofFn
  · contradiction

theorem verify_iff (vk : List UInt8) (m : Msg) (sig : List UInt8) :
    verify vk m sig = true ↔ verifyBytes suite concreteDecVK concreteDecSig vk m sig := by
  unfold verify verifyBytes
  cases hv : concreteDecVK vk with
  | none => simp
  | some v =>
    cases hs : concreteDecSig sig with
    | none => simp
    | some s => simp [slincsVerify, decoded_wellFormed hs]

theorem key_length (k : Key) : (keyGen k).length = 48 :=
  concreteEncVK_len _

theorem accepted_lengths {vk sig : List UInt8} {m : Msg} (ok : verify vk m sig = true) :
    vk.length = 48 ∧ sig.length = 6656 := by
  by_cases v : vk.length = 48
  · by_cases s : sig.length = 6656
    · exact ⟨v,s⟩
    · simp [verify, concreteDecSig, concreteDecVK, v,s] at ok
  · simp [verify,concreteDecVK,v] at ok

def coins (k : Key) : UserCoins Node :=
  ⟨suite.prfFors k.secret, suite.prfWots k.secret, fun _ _ _ _ => suite.defNode,
    fun _ _ _ _ => suite.defNode, fun _ _ _ _ => suite.defNode⟩

theorem sign_verify (k : Key) (opt : Seed) (m : Msg) :
    verify (keyGen k) m (sign k opt m) = true := by
  apply (verify_iff ..).mpr
  let r := suite.prfMsg (suite.prfSkPrf k.secret k.publicSeed) opt m
  have h := Wire.honest_bytes suite k.publicSeed (coins k) 0 r m
  dsimp only at h
  rw [← keyGenTopG0_eq_full, ← signLazyG0_eq_full] at h
  exact h

theorem signature_length (k : Key) (opt : Seed) (m : Msg) :
    (sign k opt m).length = 6656 :=
  (accepted_lengths (sign_verify k opt m)).2

variable {U n per : Nat}

/-- The event uses our executable Boolean verifier, real signer and key derivation.
    The oracle log is indexed by user, so freshness is per user. -/
def wins : Event U Msg n per := fun (a,tp,_) =>
  let keys := fun u => Key.mk (tp.skSeed u) (tp.P u)
  let vks := fun u => keyGen (keys u)
  let reply := fun (j : Nat) (q : Fin U × Msg) => sign (keys q.1) (tp.opt j) q.2
  let ex := runOracle (logOracle reply) (0,[]) (a.play vks)
  verify (vks ex.2.1) ex.2.2.1 ex.2.2.2 = true ∧
    ∀ q ∈ userHistory ex.1.2 ex.2.1, ¬(q.1 = ex.2.2.1 ∧ q.2 = ex.2.2.2)

theorem wins_iff (z : Trial U Msg n per) : wins z ↔ byteWin suite z := by
  rcases z with ⟨a,tp,y⟩
  unfold wins
  exact and_congr (verify_iff ..) Iff.rfl

/-- Conditional bound for our executable algorithms. The terms on the right
    still require assumptions about the primitives. -/
theorem executable_bound (cap : Cap) (c : FinDist (Player U Msg n per))
    (hu : U ≤ 10^15) (hc : 0 < totalW c) :
    let d := runs alphabet c
    let T := totalW d; let G := mass d (good cap); let B := denominator cap
    0 < G ∧ mass d wins * G * B ≤
      numerator U cap * T * G + prfs suite d * G * B + post suite d cap * T * B := by
  intro d T G B
  rw [mass_congr d wins (byteWin suite) wins_iff]
  exact slincs128_packed_capped_mu_suf_cma cap short digest c hu hc
end Blincs

#print axioms Blincs.decoded_wellFormed
#print axioms Blincs.verify_iff
#print axioms Blincs.key_length
#print axioms Blincs.accepted_lengths
#print axioms Blincs.sign_verify
#print axioms Blincs.signature_length
#print axioms Blincs.wins_iff
#print axioms Blincs.executable_bound
