import BlincsRuntime
import BlincsStack

/- Desktop signing on a serialized randomness trace. No model of concurrent
   scheduling or OS entropy quality. A producer failure consumes a draw and
   returns an error. A terminal stop returns no result at all. -/
namespace Blincs.Host
open SlincsV2EndToEnd SlincsV2Prob Sample Capped Entropy

def generate (s : State) (a b : Seed) : Option (State × Key) :=
  match draw s (.keygen a b) with
  | none => none
  | some (t,bs) => if h : bs.length = 64 then some (t,unpack ⟨bs,h⟩) else none

def coins (s : State) (os : Seed) : Option (State × Seed) :=
  match draw s (.sign os) with
  | none => none
  | some (t,bs) => if h : bs.length = 32 then some (t,⟨bs,h⟩) else none

theorem generate_iff (s t : State) (a b : Seed) (k : Key) :
    generate s a b = some (t,k) ↔ draw s (.keygen a b) = some (t,(pack k).val) := by
  constructor
  · unfold generate
    cases h : draw s (.keygen a b) with
    | none => simp
    | some v =>
      rcases v with ⟨st,buf⟩
      dsimp only
      have len := (keygen_draw _ _ _ _ h).2.1
      rw [dite_eq_left len]
      intro g; cases g
      rw [pack_unpack]
  · intro h
    unfold generate
    rw [h]
    dsimp only
    rw [dite_eq_left (pack k).property,unpack_pack]

theorem coins_iff (s t : State) (a o : Seed) :
    coins s a = some (t,o) ↔ draw s (.sign a) = some (t,o.val) := by
  constructor
  · unfold coins
    cases h : draw s (.sign a) with
    | none => simp
    | some v =>
      rcases v with ⟨st,buf⟩
      dsimp only
      rw [dite_eq_left (signing_draw _ _ _ h).2.1]
      intro g; cases g
      rfl
  · intro h
    unfold coins
    rw [h]
    dsimp only
    rw [dite_eq_left o.property]

structure Cached where
  k : Key
  read : Nat → Node
  root : Node

def init (k : Key) : Cached :=
  let s := Stack.keyStack k
  ⟨k,Stack.cache 0 s suite.defNode,Stack.peek 14 s⟩

def publicKey (c : Cached) := concreteEncVK (c.k.publicSeed,c.root)
def valid (c : Cached) := c.root = Cache.top c.k ∧
  Cache.Valid 0 (Cache.hash c.k) (Cache.tip c.k) c.read

theorem init_ok (k : Key) : valid (init k) := by
  simp only [valid,init,Stack.keyStack]
  constructor
  · exact Stack.root_ok (Cache.hash k) (Cache.tip k) suite.defNode 14
  · exact Stack.built_valid (Cache.hash k) (Cache.tip k) suite.defNode 0

theorem public_ok (c : Cached) (h : valid c) : publicKey c = keyGen c.k := by
  unfold publicKey
  rw [h.1,Cache.key_ok]

def candidate (c : Cached) (o : Seed) (m : Msg) :=
  Cache.cachedSign c.k o m (Cache.host (Cache.hash c.k) c.read c.root)

theorem candidate_ok (c : Cached) (h : valid c) (o : Seed) (m : Msg) :
    candidate c o m = some (sign c.k o m) := by
  unfold candidate
  rw [h.1,Cache.host_bytes _ _ _ _ h.2]

def release (c : Cached) (hard : Bool) (o : Seed) (m : Msg) (x : Seed) : Option (List UInt8) := do
  let sig ← candidate c o m
  let r := Runtime.finalize (publicKey c) x sig (if hard then some sig else none)
  if r.released then some r.buffer else none

theorem release_ok (c : Cached) (h : valid c) (hard : Bool) (o : Seed) (m : Msg) :
    release c hard o m (Runtime.selector c.k.publicSeed (Cache.salt c.k o m) m) =
      some (sign c.k o m) := by
  unfold release
  rw [candidate_ok _ h]
  simp only [Option.bind_eq_bind,Option.bind_some,public_ok c h]
  rw [← Runtime.finish,Runtime.finish_ok]
  rfl

def extra (c : Cached) (o : Seed) (m : Msg) :=
  Runtime.messageDigest c.k.publicSeed (Cache.salt c.k o m) m

/-- An error in message production skips the mix and the release step. -/
def session (c : Cached) (hard : Bool) (s : State) (os : Seed)
    (first second : Option Msg) : Option (State × Option (List UInt8)) := do
  let (t,o) ← coins s os
  match second, Runtime.twoPass c.k o first second with
  | some m,some d =>
    let (u,_) ← draw t (.mix d.d)
    let sig ← release c hard o m d.x
    return (u,some sig)
  | _,_ => return (t,none)

theorem success (c : Cached) (h : valid c) (hard : Bool) (s t u : State) (os o : Seed) (m : Msg)
    (hd : draw s (.sign os) = some (t,o.val))
    (hm : draw t (.mix (extra c o m)) = some (u,[])) :
    session c hard s os (some m) (some m) = some (u,some (sign c.k o m)) ∧
    u.count.val = s.count.val+2 ∧ verify (publicKey c) m (sign c.k o m) = true := by
  refine ⟨?_,?_,by rw [public_ok c h,sign_verify]⟩
  · unfold session
    rw [(coins_iff _ _ _ _).mpr hd]
    simp only [Option.bind_eq_bind,Option.bind_some,Runtime.stable,Runtime.derive]
    unfold extra at hm
    rw [hm]
    simp only [Option.bind_some,release_ok _ h]
    rfl
  · rw [next_count _ _ _ hm,next_count _ _ _ hd]

theorem producer_fail (c : Cached) (hard : Bool) (s t : State) (os o : Seed) (m : Option Msg)
    (hd : draw s (.sign os) = some (t,o.val)) :
    session c hard s os none m = some (t,none) ∧ session c hard s os m none = some (t,none) := by
  cases m <;> simp [session,(coins_iff _ _ _ _).mpr hd,Runtime.twoPass]

theorem spent (c : Cached) (hard : Bool) (s : State) (os : Seed) (m n : Option Msg)
    (h : s.count.val = 2^64-1) : session c hard s os m n = none := by
  simp [session,coins,(exhausted _ _).mpr h]

theorem mix_exhausted (c : Cached) (hard : Bool) (s t : State) (os o : Seed) (m : Msg)
    (hd : draw s (.sign os) = some (t,o.val)) (last : s.count.val = 2^64-2) :
    session c hard s os (some m) (some m) = none := by
  have endCount : t.count.val = 2^64-1 := by
    rw [next_count _ _ _ hd,last]
  simp only [session,(coins_iff _ _ _ _).mpr hd,Option.bind_eq_bind,Option.bind_some,Runtime.stable,
    (exhausted t _).mpr endCount,Option.bind_none]

theorem generated_key (s t : State) (a b : Seed) (k : Key)
    (h : generate s a b = some (t,k)) :
    publicKey (init k) = keyGen k ∧ t.count.val = s.count.val+1 ∧ t.run = s.run ∧
    t.gen.val ++ (pack k).val =
      (Blake3.keyed_hash (bytes s.gen.val) (bytes (a.val ++ b.val ++ le 8 s.count.val)) 96).data.toList := by
  have hd := (generate_iff _ _ _ _ _).mp h
  have hk := keygen_draw _ _ _ _ hd
  exact ⟨public_ok _ (init_ok k),next_count _ _ _ hd,hk.1,hk.2.2⟩

end Blincs.Host
#print axioms Blincs.Host.mix_exhausted
#print axioms Blincs.Host.generated_key
#print axioms Blincs.Host.generate_iff
#print axioms Blincs.Host.coins_iff
#print axioms Blincs.Host.init_ok
#print axioms Blincs.Host.public_ok
#print axioms Blincs.Host.candidate_ok
#print axioms Blincs.Host.release_ok
#print axioms Blincs.Host.success
#print axioms Blincs.Host.producer_fail
#print axioms Blincs.Host.spent
