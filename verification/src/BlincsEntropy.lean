import Blincs

/- Byte and state contracts for the serialized host RNG. The external world
   supplies OS read results. There is no claim that any source is uniform or
   independent, or that memory is physically erased. -/
namespace Blincs.Entropy
open SlincsV2EndToEnd SlincsV2Prob Sample Capped

def unpack (b : Bytes 64) : Key :=
  let h := b.property
  ⟨sliceBytes b.val 0 32 (by omega),sliceBytes b.val 32 32 (by omega)⟩

def pack (k : Key) : Bytes 64 :=
  ⟨k.secret.val ++ k.publicSeed.val, by
    rw [List.length_append,k.secret.property,k.publicSeed.property]⟩

theorem unpack_pack (k : Key) : unpack (pack k) = k := by
  rcases k with ⟨s,p⟩
  unfold unpack pack
  congr 1
  · apply Subtype.ext
    change (s.val ++ p.val).take 32 = s.val
    simpa only [s.property] using (List.take_left (l₁:=s.val) (l₂:=p.val))
  · apply Subtype.ext
    change ((s.val ++ p.val).drop 32).take 32 = p.val
    rw [show (s.val ++ p.val).drop 32 = p.val by simpa only [s.property] using (List.drop_left (l₁:=s.val) (l₂:=p.val))]
    exact List.take_of_length_le (by rw [p.property]; decide)

theorem pack_unpack (b : Bytes 64) : pack (unpack b) = b := by
  apply Subtype.ext
  change b.val.take 32 ++ (b.val.drop 32).take 32 = b.val
  rw [List.take_of_length_le (l:=b.val.drop 32) (by rw [List.length_drop,b.property]; decide),List.take_append_drop]

inductive Read where
  | data (bs : List UInt8)
  | interrupted
  | failed

/-- Linux read loop over a finite trace. A successful 32-byte fill returns
    the remaining trace. A zero, oversized, absent or failed read stops. -/
def fill (acc : List UInt8) (events : List Read) : Option (Seed × List Read) :=
  if h : acc.length = 32 then some (⟨acc,h⟩,events) else
   match events with
   | [] | .failed :: _ => none
   | .interrupted :: es => fill acc es
   | .data b :: es =>
       if 0 < b.length ∧ b.length ≤ 32-acc.length then fill (acc ++ b) es else none

def darwin (rc : Int) (b : List UInt8) : Option Seed :=
  if rc = 0 then if h : b.length = 32 then some ⟨b,h⟩ else none else none

theorem darwin_ok (rc : Int) (b : List UInt8) (s : Seed) :
    darwin rc b = some s ↔ rc = 0 ∧ b = s.val := by
  unfold darwin
  split
  · split
    · simp [*,Subtype.ext_iff]
    · have : b ≠ s.val := by intro e; subst b; simp [s.property] at *
      simp [this]
  · simp [*]

theorem one_read (s : Seed) (tail : List Read) :
    fill [] (.data s.val :: tail) = some (s,tail) := by
  rw [fill]
  simp only [List.length_nil,show ¬0=32 by decide,↓reduceDIte,s.property,
    Nat.sub_zero,show 0<32 by decide, Nat.le_refl, and_self,↓reduceIte,List.nil_append]
  rw [fill.eq_def]; simp [s.property]

theorem retry (a : List UInt8) (es : List Read) (ha : a.length < 32) :
    fill a (.interrupted :: es) = fill a es := by
  rw [fill]; simp [Nat.ne_of_lt ha]

theorem invalid_read (a b : List UInt8) (es : List Read) (ha : a.length < 32)
    (bad : b.length = 0 ∨ 32-a.length < b.length) :
    fill a (.data b :: es) = none := by
  rw [fill]
  simp [Nat.ne_of_lt ha,show ¬ (0 < b.length ∧ b.length ≤ 32-a.length) by omega]

theorem failed_read (a : List UInt8) (es : List Read) (ha : a.length < 32) :
    fill a (.failed :: es) = none ∧ fill a [] = none := by
  constructor <;> rw [fill] <;> simp [Nat.ne_of_lt ha]

def delivered : List Read → List UInt8
  | [] => []
  | .data b :: es => b ++ delivered es
  | _ :: es => delivered es

theorem fill_bytes (a : List UInt8) (es : List Read) (s : Seed) (tail : List Read)
    (ok : fill a es = some (s,tail)) :
    a ++ delivered es = s.val ++ delivered tail := by
  induction es generalizing a with
  | nil =>
    rw [fill] at ok
    split at ok <;> cases ok
    rfl
  | cons e es ih =>
    rw [fill.eq_def] at ok
    split at ok
    · cases ok; rfl
    · cases e with
      | failed => contradiction
      | interrupted => exact ih _ ok
      | data b =>
        dsimp only at ok
        split at ok <;> try contradiction
        rw [delivered,← List.append_assoc]
        exact ih _ ok

def le : Nat → Nat → List UInt8
  | 0, _ => []
  | n+1, x => x.toUInt8 :: le n (x/256)

theorem le_length (n x : Nat) : (le n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [le,List.length_cons,ih]

theorem le_ok (n x : Nat) (h : x < 256^n) : bytesToNatLE (le n x) = x := by
  induction n generalizing x with
  | zero => rw [le,bytesToNatLE]; omega
  | succ n ih =>
    have lt : x/256 < 256^n := by
      rw [Nat.pow_succ] at h; omega
    rw [le,bytesToNatLE,ih _ lt]
    exact Nat.mod_add_div x 256

theorem counter_ok (c : UInt64) : bytesToNatLE (le 8 c.toNat) = c.toNat :=
  le_ok 8 c.toNat c.toNat_lt

theorem output_size (r : Blake3.Node) (n : Nat) : (Blake3.output r n).size = n := by
  have length : ∀ (f : Nat → Vector UInt32 16) (xs : List Nat),
      (xs.map (fun i => (f i).toList)).flatten.length = xs.length * 16 := by
    intro f xs
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      rw [List.map_cons,List.flatten_cons,List.length_append,ih,Vector.length_toList,
        List.length_cons,Nat.succ_mul,Nat.add_comm]
  unfold Blake3.output
  rw [ByteArray.size_extract,size_words,length,List.length_range]
  omega

def xof (k : Seed) (b : List UInt8) (n : Nat) : Bytes n :=
  ⟨(Blake3.keyed_hash (bytes k.val) (bytes b) n).data.toList,by
    rw [Array.length_toList,ByteArray.size_data]
    exact output_size (root k b) n⟩

def derive (context : String) (material : List UInt8) : Seed :=
  ⟨(Blake3.derive_key context.toUTF8 (bytes material)).data.toList,by
    rw [Array.length_toList,ByteArray.size_data]
    unfold Blake3.derive_key Blake3.blake3
    apply output_size⟩


/-- Keys and the single counter while holding the Rust mutex. -/
structure State where
  run : Seed
  gen : Seed
  count : Fin (2^64)

def boot (prior os : Seed) (pid : UInt32) (clock : List UInt8) : Seed × State :=
  let material := [32] ++ prior.val ++ os.val ++ le 4 pid.toNat ++ clock
  let pool := derive "BLINCS 2026-12-08 randomness: mix" material
  let next := derive "BLINCS 2026-12-08 randomness: next seed" pool.val
  let run := derive "BLINCS 2026-12-08 randomness: key of this run" pool.val
  let gen := derive "BLINCS 2026-12-08 randomness: keygen key" pool.val
  (next,⟨run,gen,0⟩)

def startup (prior os : Option Seed) (pid : UInt32) (clock : List UInt8)
    (published : Bool) : Option (Seed × State) :=
  match prior,os with
  | some a,some b => if clock ≠ [] ∧ published then some (boot a b pid clock) else none
  | _,_ => none

theorem initialized (prior os : Option Seed) (pid : UInt32) (clock : List UInt8)
    (published : Bool) (v : Seed × State) (ok : startup prior os pid clock published = some v) :
    prior.isSome ∧ os.isSome ∧ clock ≠ [] ∧ published ∧ v.2.count.val = 0 := by
  cases prior <;> cases os <;> simp [startup] at ok
  rcases ok with ⟨⟨h,j⟩,rfl⟩
  exact ⟨rfl,rfl,h,j,rfl⟩

def parts (k : Seed) (input : List UInt8) (n : Nat) : Seed × Bytes n :=
  let out := xof k input (32+n)
  let len := out.property
  (sliceBytes out.val 0 32 (by omega),sliceBytes out.val 32 n (by omega))

theorem parts_ok (k : Seed) (b : List UInt8) (n : Nat) :
    (parts k b n).1.val ++ (parts k b n).2.val =
      (Blake3.keyed_hash (bytes k.val) (bytes b) (32+n)).data.toList := by
  let out := xof k b (32+n)
  change out.val.take 32 ++ (out.val.drop 32).take n = out.val
  rw [List.take_of_length_le (l:=out.val.drop 32) (by rw [List.length_drop,out.property]; omega),
      List.take_append_drop]

/-- Selected roles and sizes. Mix uses the message digest and emits no bytes. -/
inductive Request where
  | sign (os : Seed)
  | keygen (a b : Seed)
  | mix (d : Seed)

def update (s : State) (req : Request) : (Seed × Seed) × List UInt8 :=
  let ctr := le 8 s.count.val
  match req with
  | .sign os =>
    let (next,coins) := parts s.run (os.val ++ ctr) 32
    ((next,s.gen),coins.val)
  | .keygen a b =>
    let (next,seeds) := parts s.gen (a.val ++ b.val ++ ctr) 64
    ((s.run,next),seeds.val)
  | .mix d => ((digest s.run (d.val ++ ctr),digest s.gen (d.val ++ ctr)),[])

def draw (s : State) (req : Request) : Option (State × List UInt8) :=
  if h : s.count.val + 1 < 2^64 then
    let ((rk,gk),out) := update s req
    some (⟨rk,gk,⟨s.count.val+1,h⟩⟩,out)
  else none

theorem exhausted (s : State) (req : Request) :
    draw s req = none ↔ s.count.val = 2^64-1 := by
  unfold draw
  split <;> simp <;> omega

theorem next_count (s : State) (req : Request) (v : State × List UInt8)
    (ok : draw s req = some v) : v.1.count.val = s.count.val + 1 := by
  unfold draw at ok
  split at ok <;> cases ok
  rfl

theorem update_eq (s : State) (req : Request) (v : State × List UInt8)
    (ok : draw s req = some v) :
    v.1.run = (update s req).1.1 ∧ v.1.gen = (update s req).1.2 ∧ v.2 = (update s req).2 := by
  unfold draw at ok
  split at ok <;> cases ok
  exact ⟨rfl,rfl,rfl⟩

theorem signing_draw (s : State) (os : Seed) (v : State × List UInt8)
    (ok : draw s (.sign os) = some v) :
    v.1.gen = s.gen ∧ v.2.length = 32 ∧ v.1.run.val ++ v.2 =
    (Blake3.keyed_hash (bytes s.run.val) (bytes (os.val ++ le 8 s.count.val)) 64).data.toList := by
  obtain ⟨ha,hb,hc⟩ := update_eq _ _ _ ok
  simp only [ha,hb,hc,update]
  exact ⟨True.intro,(parts s.run (os.val ++ le 8 s.count.val) 32).2.property,parts_ok s.run (os.val ++ le 8 s.count.val) 32⟩

theorem keygen_draw (s : State) (a b : Seed) (v : State × List UInt8)
    (ok : draw s (.keygen a b) = some v) :
    v.1.run = s.run ∧ v.2.length = 64 ∧ v.1.gen.val ++ v.2 =
    (Blake3.keyed_hash (bytes s.gen.val) (bytes (a.val ++ b.val ++ le 8 s.count.val)) 96).data.toList := by
  obtain ⟨ha,hb,hc⟩ := update_eq _ _ _ ok
  simp only [ha,hb,hc,update]
  exact ⟨True.intro,(parts s.gen (a.val ++ b.val ++ le 8 s.count.val) 64).2.property,parts_ok s.gen (a.val ++ b.val ++ le 8 s.count.val) 64⟩

theorem mixing (s : State) (d : Seed) (v : State × List UInt8)
    (ok : draw s (.mix d) = some v) :
    v.1.run = digest s.run (d.val ++ le 8 s.count.val) ∧
    v.1.gen = digest s.gen (d.val ++ le 8 s.count.val) ∧ v.2 = [] := by
  obtain ⟨ha,hb,hc⟩ := update_eq _ _ _ ok
  simp only [ha,hb,hc,update]
  exact ⟨True.intro,True.intro,True.intro⟩

def sequence (s : State) : List Request → Option (State × List Nat)
  | [] => some (s,[])
  | r :: rs => do
    let (s',_) ← draw s r
    let (last,counts) ← sequence s' rs
    return (last,s.count.val :: counts)

theorem trace (s : State) (rs : List Request) (last : State) (cs : List Nat)
    (ok : sequence s rs = some (last,cs)) :
    cs = List.range' s.count.val rs.length ∧ last.count.val = s.count.val + rs.length := by
  induction rs generalizing s cs with
  | nil =>
    rw [sequence] at ok
    cases ok; exact ⟨rfl,rfl⟩
  | cons r rs ih =>
    rw [sequence] at ok
    cases h : draw s r with
    | none => simp [h] at ok
    | some v =>
      cases h' : sequence v.1 rs with
      | none => simp [h,h'] at ok
      | some p =>
        rcases p with ⟨last',tail⟩
        simp [h,h'] at ok
        rcases ok with ⟨rfl,rfl⟩
        have a := ih _ _ h'
        rw [List.length_cons,List.range'_succ,← next_count s r v h]
        exact ⟨congrArg _ a.1, by have := next_count s r v h; omega⟩

theorem counts_unique (s : State) (rs : List Request) (last : State) (cs : List Nat)
    (ok : sequence s rs = some (last,cs)) : cs.Nodup := by
  rw [(trace s rs last cs ok).1]
  exact List.nodup_range'

end Blincs.Entropy
#print axioms Blincs.Entropy.unpack_pack
#print axioms Blincs.Entropy.pack_unpack
#print axioms Blincs.Entropy.darwin_ok
#print axioms Blincs.Entropy.one_read
#print axioms Blincs.Entropy.retry
#print axioms Blincs.Entropy.invalid_read
#print axioms Blincs.Entropy.failed_read
#print axioms Blincs.Entropy.fill_bytes
#print axioms Blincs.Entropy.le_length
#print axioms Blincs.Entropy.le_ok
#print axioms Blincs.Entropy.counter_ok
#print axioms Blincs.Entropy.output_size
#print axioms Blincs.Entropy.initialized
#print axioms Blincs.Entropy.parts_ok
#print axioms Blincs.Entropy.exhausted
#print axioms Blincs.Entropy.next_count
#print axioms Blincs.Entropy.update_eq
#print axioms Blincs.Entropy.signing_draw
#print axioms Blincs.Entropy.keygen_draw
#print axioms Blincs.Entropy.mixing
#print axioms Blincs.Entropy.trace
#print axioms Blincs.Entropy.counts_unique
