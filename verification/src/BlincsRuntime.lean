import BlincsStream
import BlincsCache
import BlincsEntropy

/- Signer-side two-pass and release semantics. Error values summarize
   stop/producer outcomes. All references to bytes are mathematical values. -/
namespace Blincs.Runtime
open SlincsV2EndToEnd SlincsV2Prob Sample Capped

def size : Nat → List (List UInt8) → Option Nat
  | n, [] => some n
  | n, b::bs => if n + b.length < 2^64 then size (n+b.length) bs else none

theorem size_ok (n : Nat) (bs : List (List UInt8)) (hn : n < 2^64) :
    size n bs = if n + bs.flatten.length < 2^64 then some (n+bs.flatten.length) else none := by
  induction bs generalizing n with
  | nil => simp [size,hn]
  | cons b bs ih =>
    rw [size, List.flatten_cons, List.length_append, ← Nat.add_assoc]
    split
    · exact ih _ (by assumption)
    · rw [ite_eq_right (by omega)]

def feed (bs : Option (List (List UInt8))) : Option Msg := do
  let chunks ← bs
  let _ ← size 0 chunks
  if h : chunks.flatten.length < 2^64 then some ⟨chunks.flatten,h⟩ else none

theorem feed_ok (bs : List (List UInt8)) (m : Msg) :
    feed (some bs) = some m ↔ bs.flatten = m.val := by
  change (size 0 bs).bind (fun _ => if h : bs.flatten.length < 2^64 then some (⟨bs.flatten,h⟩ : Msg) else none) = some m ↔ _
  rw [size_ok _ _ (by decide),Nat.zero_add]
  by_cases h : bs.flatten.length < 2^64
  · rw [ite_eq_left h]; simp only [Option.bind, h, ↓reduceDIte, Option.some.injEq,Subtype.ext_iff]
  · have he : bs.flatten ≠ m.val := by
      intro e; rw [e] at h; exact h m.property
    rw [ite_eq_right h]; simp [he]

def messageDigest (p r : Seed) (m : Msg) := digest (short p r.val SlincsV2S1.tKMsg) m.val

def selector (p r : Seed) (m : Msg) := short p (messageDigest p r m).val SlincsV2S1.tHMsgFin

structure Derived where
  salt : Seed
  d : Seed
  x : Seed

def derive (p r : Seed) (m : Msg) : Derived :=
  ⟨r,messageDigest p r m,selector p r m⟩

def twoPass (k : Key) (o : Seed) (first second : Option Msg) : Option Derived :=
  match first,second with
  | some a,some b =>
    let r := Cache.salt k o a
    if a.val.length = b.val.length ∧ r = Cache.salt k o b then
      some (derive k.publicSeed r b)
    else none
  | _,_ => none

theorem stable (k : Key) (o : Seed) (m : Msg) :
    twoPass k o (some m) (some m) = some (derive k.publicSeed (Cache.salt k o m) m) := by
  simp [twoPass]

theorem rechunk (k : Key) (o : Seed) (m : Msg) (a b : List (List UInt8))
    (ha : a.flatten = m.val) (hb : b.flatten = m.val) :
    twoPass k o (feed (some a)) (feed (some b)) =
      some (derive k.publicSeed (Cache.salt k o m) m) := by
  rw [(feed_ok ..).mpr ha,(feed_ok ..).mpr hb,stable]

theorem producer_error (k : Key) (o : Seed) (a : Option Msg) :
    twoPass k o none a = none ∧ twoPass k o a none = none := by
  cases a <;> exact ⟨rfl,rfl⟩

theorem recheck (k : Key) (o : Seed) (a b : Msg) (v : Derived) :
    twoPass k o (some a) (some b) = some v ↔
    a.val.length = b.val.length ∧ Cache.salt k o a = Cache.salt k o b ∧
    v = derive k.publicSeed (Cache.salt k o b) b := by
  simp only [twoPass]
  split
  · rename_i h
    simp [h.1,h.2,eq_comm]
  · rename_i h
    simp only [reduceCtorEq,false_iff]
    exact fun he => h ⟨he.1,he.2.1⟩

/-- Rust checks the precomputed selector. This models verify_core without
    deriving a second selector from signature bytes. -/
def fromX (p x : Seed) (s : Sig128 Node Seed) : Node :=
  let (j,f) := Selector.parse x
  let w := BitVec.ofNat 32 j
  let v := Stream.fors p j f s
  let v := Stream.layer p w 0 v s
  let v := Stream.layer p w 1 v s
  Stream.layer p w 2 v s

theorem fromX_ok (p : Seed) (m : Msg) (s : Sig128 Node Seed) :
    fromX p (selector p s.rand m) s = verifyRoot suite p m s :=
  Stream.recover_ok p m s

def core (vk : List UInt8) (x : Seed) (sig : List UInt8) : Bool :=
  match concreteDecVK vk, concreteDecSig sig with
  | some (p,r),some s => decide (fromX p x s = r)
  | _,_ => false

theorem core_ok (p : Seed) (root : Node) (m : Msg) (s : Sig128 Node Seed)
    (wf : s.wellFormed) :
    core (concreteEncVK (p,root)) (selector p s.rand m) (concreteEncSig s) =
    verify (concreteEncVK (p,root)) m (concreteEncSig s) := by
  unfold core verify
  rw [concrete_vk_rt,Wire.sig_rt s wf]
  simp only [fromX_ok]

theorem honest_shape (k : Key) (r : Seed) (m : Msg) : (Cache.unsigned k r m).wellFormed := by
  have h := (signHybrid_verify_true suite k.publicSeed (coins k) 0 r m).1
  rw [← signLazyG0_eq_full] at h
  exact h

theorem self_check (k : Key) (o : Seed) (m : Msg) :
    core (keyGen k) (selector k.publicSeed (Cache.salt k o m) m) (sign k o m) = true := by
  let s := Cache.unsigned k (Cache.salt k o m) m
  have h := core_ok k.publicSeed (Cache.top k) m s (honest_shape ..)
  exact h.trans (sign_verify k o m)


def fingerprint (sig : List UInt8) : List UInt8 :=
  (Blake3.hash (bytes sig) 32).data.toList

def wiped : List UInt8 := List.replicate 6656 0

structure Outcome where
  released : Bool
  buffer : List UInt8

/-- The second pass is present exactly in hardened mode. Model the bytes
    visible on return, including zeroing before the crash-only stop. -/
def finalize (vk : List UInt8) (x : Seed) (first : List UInt8) (again : Option (List UInt8)) :
    Outcome :=
  let selected := again.getD first
  let same := match again with
    | none => true
    | some second => decide (fingerprint first = fingerprint second)
  if same && core vk x selected then ⟨true,selected⟩ else ⟨false,wiped⟩

theorem release_check (vk : List UInt8) (x : Seed) (a : List UInt8) (b : Option (List UInt8)) :
    (finalize vk x a b).released = true ↔
    (∀ second, b = some second → fingerprint a = fingerprint second) ∧
    core vk x (b.getD a) = true := by
  unfold finalize
  cases b <;> simp <;> split <;> simp_all

theorem stop_wipes (vk : List UInt8) (x : Seed) (a : List UInt8) (b : Option (List UInt8))
    (stopped : (finalize vk x a b).released = false) :
    (finalize vk x a b).buffer = List.replicate 6656 0 := by
  have wipe (b : Bool) (sig : List UInt8)
      (h : (if b then Outcome.mk true sig else Outcome.mk false wiped).released = false) :
      (if b then Outcome.mk true sig else Outcome.mk false wiped).buffer = wiped := by
    cases b
    · rfl
    · contradiction
  exact wipe _ _ stopped

def finish (hardened : Bool) (k : Key) (o : Seed) (m : Msg) (sig : List UInt8) :=
  finalize (keyGen k) (selector k.publicSeed (Cache.salt k o m) m) sig
    (if hardened then some sig else none)

theorem finish_ok (hardened : Bool) (k : Key) (o : Seed) (m : Msg) :
    finish hardened k o m (sign k o m) = ⟨true,sign k o m⟩ := by
  cases hardened <;> simp [finish,finalize,self_check]

def runSigner (hardened : Bool) (k : Key) (o : Seed) (a b : Msg)
    (readPath : Nat → Option (List Node)) : Option Outcome := do
  let v ← twoPass k o (some a) (some b)
  let path ← readPath (Cache.index k v.salt b)
  let sig := concreteEncSig (Cache.replace (Cache.unsigned k v.salt b) path)
  return finalize (keyGen k) v.x sig (if hardened then some sig else none)

theorem run_ok (hardened : Bool) (k : Key) (o : Seed) (a b : Msg)
    (readPath : Nat → Option (List Node))
    (ok : ∀ i, i < 2^14 → readPath i = some (merkleAuth (Cache.hash k) (Cache.tip k) 14 i))
    (hl : a.val.length = b.val.length) (hr : Cache.salt k o a = Cache.salt k o b) :
    runSigner hardened k o a b readPath = some ⟨true,sign k o b⟩ := by
  have hd := (recheck k o a b _).mpr ⟨hl,hr,rfl⟩
  unfold runSigner
  rw [hd]
  simp only [Option.bind_eq_bind,Option.bind_some,derive,ok _ (Cache.index_bound ..),
    ← Cache.top_path, Cache.replace_eq]
  exact congrArg some (finish_ok hardened k o b)

theorem host_stream (hardened : Bool) (k : Key) (o : Seed) (m : Msg)
    (read : Nat → Node) (v : Cache.Valid 0 (Cache.hash k) (Cache.tip k) read) :
    runSigner hardened k o m m (Cache.host (Cache.hash k) read (Cache.top k)) =
      some ⟨true,sign k o m⟩ :=
  run_ok _ _ _ _ _ _ (Cache.host_ok v) rfl rfl

theorem compact_stream (hardened : Bool) (k : Key) (o : Seed) (m : Msg)
    (read : Nat → Node) (v : Cache.Valid 7 (Cache.hash k) (Cache.tip k) read) :
    runSigner hardened k o m m (Cache.compact (Cache.hash k) (Cache.tip k) read (Cache.top k)) =
      some ⟨true,sign k o m⟩ :=
  run_ok _ _ _ _ _ _ (Cache.compact_ok v) rfl rfl

end Blincs.Runtime
#print axioms Blincs.Runtime.size_ok
#print axioms Blincs.Runtime.feed_ok
#print axioms Blincs.Runtime.stable
#print axioms Blincs.Runtime.rechunk
#print axioms Blincs.Runtime.producer_error
#print axioms Blincs.Runtime.recheck
#print axioms Blincs.Runtime.fromX_ok
#print axioms Blincs.Runtime.core_ok
#print axioms Blincs.Runtime.honest_shape
#print axioms Blincs.Runtime.self_check
#print axioms Blincs.Runtime.release_check
#print axioms Blincs.Runtime.stop_wipes
#print axioms Blincs.Runtime.finish_ok
#print axioms Blincs.Runtime.run_ok
#print axioms Blincs.Runtime.host_stream
#print axioms Blincs.Runtime.compact_stream
