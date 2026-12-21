import Blincs

/- Layer 2 binary heap. The host keeps heights 0..14. The compact signer
   recomputes the selected height-7 subtree and reads the upper siblings.
   The model assumes a stable read function. -/
namespace Blincs.Cache
open SlincsV2EndToEnd SlincsV2Prob Sample Capped
variable {N : Type}
abbrev Hash (N : Type) := Nat → Nat → N → N → N

def slot (h u : Nat) := (1 <<< (14 - h)) + u

theorem slot_decode {h u : Nat} (h₁ : h ≤ 14) (h₂ : u < 2^(14-h)) :
    14 - (slot h u).log2 = h ∧ slot h u - 2^(slot h u).log2 = u := by
  unfold slot
  rw [Nat.shiftLeft_eq,Nat.one_mul]
  have hp := Nat.two_pow_pos (14-h)
  have hl : (2^(14-h)+u).log2 = 14-h := by
    apply (Nat.log2_eq_iff (by omega)).mpr
    rw [Nat.pow_succ]
    omega
  rw [hl]
  omega

theorem slot_bounds {base h u : Nat} (lo : base ≤ h) (hi : h ≤ 14) (hu : u < 2^(14-h)) :
    1 ≤ slot h u ∧ slot h u < 2^(14-base+1) := by
  unfold slot
  rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.pow_succ]
  have := Nat.two_pow_pos (14-h)
  have := Nat.pow_le_pow_right (n:=2) (by decide) (show 14-h ≤ 14-base by omega)
  omega

/-- Extensionally specified heap contents, with slot zero unused. -/
def heap (H : Hash N) (leaf : Nat → N) (i : Nat) :=
  merkleBuild H leaf (14-i.log2) (i-2^i.log2)

def Valid (base : Nat) (H : Hash N) (leaf read : Nat → N) : Prop :=
  ∀ h u, base ≤ h → h ≤ 14 → u < 2^(14-h) → read (slot h u) = merkleBuild H leaf h u

theorem heap_valid (base : Nat) (H : Hash N) (leaf : Nat → N) :
    Valid base H leaf (heap H leaf) := by
  intro h u _ hi hu
  unfold heap
  rw [(slot_decode hi hu).1, (slot_decode hi hu).2]

theorem sibling (i : Nat) : i ^^^ 1 = if i%2 = 0 then i+1 else i-1 := by
  have h : (i ^^^ 1) / 2 = i / 2 := by
    rw [Nat.xor_div_two,show 1/2=0 by decide,Nat.xor_zero]
  have g := Nat.xor_mod_two_eq_one (a:=i) (b:=1)
  split <;> omega

def fetch (read : Nat → N) : Nat → Nat → Nat → List N
  | _, 0, _ => []
  | h, n+1, i => read (slot h (i ^^^ 1)) :: fetch read (h+1) n (i >>> 1)

theorem fetch_ok {base : Nat} {H : Hash N} {leaf read : Nat → N}
    (valid : Valid base H leaf read) (h n i : Nat) (lo : base ≤ h)
    (height : h+n=14) (bound : i < 2^n) :
    fetch read h n i = merkleAuthFrom H leaf h n i := by
  induction n generalizing h i with
  | zero => rfl
  | succ n ih =>
    have hi : i ^^^ 1 < 2^(14-h) := by
      rw [sibling,show 14-h=n+1 by omega,Nat.pow_succ]
      rw [Nat.pow_succ] at bound
      split <;> omega
    rw [fetch,valid h _ lo (by omega) hi, sibling, Nat.shiftRight_eq_div_pow]
    rw [ih (h+1) (i / 2) (by omega) (by omega) (by rw [Nat.pow_succ] at bound; omega)]
    rfl

theorem path_split (H : Hash N) (leaf : Nat → N) (h low high i : Nat) :
    merkleAuthFrom H leaf h (low+high) i =
      merkleAuthFrom H leaf h low i ++ merkleAuthFrom H leaf (h+low) high (i/2^low) := by
  induction low generalizing h i with
  | zero => simp [merkleAuthFrom]
  | succ n ih =>
    rw [Nat.succ_add,merkleAuthFrom,merkleAuthFrom,List.cons_append,ih,
        Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm 2 (2^n),
        show h+1+n = h+(n+1) by omega]

/-- Cache checks are ordered as in TopCache::auth_verified and CompactSignet::sign_once.
    Failure is an abstract stop. No assumption of hash injectivity is needed. -/
def host [DecidableEq N] (H : Hash N) (read : Nat → N) (root : N) (i : Nat) :
    Option (List N) :=
  if read 1 = root then
    let auth := fetch read 0 14 i
    if merkleEval H 0 i (read (slot 0 i)) auth = root then some auth else none
  else none

def compact [DecidableEq N] (H : Hash N) (leaf read : Nat → N) (root : N) (i : Nat) :
    Option (List N) :=
  if read 1 = root then
    let j := i >>> 7
    let sub := merkleBuild H leaf 7 j
    if sub = read (slot 7 j) then
      let high := fetch read 7 7 j
      if merkleEval H 7 j sub high = root then some (merkleAuth H leaf 7 i ++ high)
      else none
    else none
  else none

theorem host_ok [DecidableEq N] {H : Hash N} {leaf read : Nat → N}
    (valid : Valid 0 H leaf read) (i : Nat) (hi : i < 2^14) :
    host H read (merkleBuild H leaf 14 0) i = some (merkleAuth H leaf 14 i) := by
  have root : read 1 = merkleBuild H leaf 14 0 :=
    valid 14 0 (by decide) (by decide) (by decide)
  have a : fetch read 0 14 i = merkleAuth H leaf 14 i :=
    fetch_ok valid 0 14 i (by decide) (by decide) hi
  have l : read (slot 0 i) = leaf i := valid 0 i (by decide) (by decide) hi
  unfold host
  simp only [root,↓reduceIte,a,l,merkleEval_merkleAuth H leaf 14 i hi]

theorem compact_ok [DecidableEq N] {H : Hash N} {leaf read : Nat → N}
    (valid : Valid 7 H leaf read) (i : Nat) (hi : i < 2^14) :
    compact H leaf read (merkleBuild H leaf 14 0) i = some (merkleAuth H leaf 14 i) := by
  have root : read 1 = merkleBuild H leaf 14 0 :=
    valid 14 0 (by decide) (by decide) (by decide)
  have bound : i / 2^7 < 2^7 := by omega
  have sub := valid 7 (i / 2^7) (by decide) (by decide) bound
  have high := fetch_ok valid 7 7 (i / 2^7) (by decide) (by decide) bound
  have check := merkleEval_merkleAuthFrom H leaf 7 7 (i / 2^7)
  rw [Nat.div_eq_of_lt bound] at check
  unfold compact merkleAuth
  simp only [root,↓reduceIte,Nat.shiftRight_eq_div_pow,sub,high,check]
  rw [path_split H leaf 0 7 7 i]


theorem host_root_check [DecidableEq N] (H : Hash N) (read : Nat → N) (root : N) (i : Nat)
    (auth : List N) (ok : host H read root i = some auth) :
    read 1 = root ∧ merkleEval H 0 i (read (slot 0 i)) auth = root := by
  unfold host at ok
  split at ok <;> try contradiction
  dsimp only at ok
  split at ok <;> try contradiction
  cases ok
  exact ⟨by assumption,by assumption⟩

theorem compact_root_check [DecidableEq N] (H : Hash N) (leaf read : Nat → N) (root : N)
    (i : Nat) (auth : List N) (ok : compact H leaf read root i = some auth) :
    read 1 = root ∧ merkleBuild H leaf 7 (i >>> 7) = read (slot 7 (i >>> 7)) ∧
    merkleEval H 7 (i >>> 7) (merkleBuild H leaf 7 (i >>> 7)) (fetch read 7 7 (i >>> 7)) = root := by
  unfold compact at ok
  split at ok <;> try contradiction
  dsimp only at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  exact ⟨by assumption,by assumption,by assumption⟩

def hash (k : Key) := suite.htNode k.publicSeed 2 0
def tip (k : Key) :=
  wotsPkDigitOblivious suite k.publicSeed (suite.prfWots k.secret) 2 0
def top (k : Key) := merkleBuild (hash k) (tip k) 14 0

theorem key_ok (k : Key) :
    concreteEncVK (k.publicSeed,top k) = keyGen k := by rfl

def salt (k : Key) (opt : Seed) (m : Msg) :=
  suite.prfMsg (suite.prfSkPrf k.secret k.publicSeed) opt m

def index (k : Key) (r : Seed) (m : Msg) :=
  (suite.hMsg k.publicSeed r m).1 >>> 16

theorem index_bound (k : Key) (r : Seed) (m : Msg) : index k r m < 2^14 := by
  have := suite.hMsg_J_lt k.publicSeed r m
  unfold index
  rw [Nat.shiftRight_eq_div_pow]; omega

def unsigned (k : Key) (r : Seed) (m : Msg) :=
  signLazyG0 suite k.publicSeed (suite.prfFors k.secret) (suite.prfWots k.secret) r m

/-- Replace just the Layer 2 path. The signer's other fields are unchanged. -/
def replace (s : Sig128 Node Seed) (auth : List Node) : Sig128 Node Seed :=
  {s with htAuth := fun l => if l = 2 then auth else s.htAuth l}

theorem replace_eq (s : Sig128 Node Seed) : replace s (s.htAuth 2) = s := by
  unfold replace
  have h : (fun l : Fin 3 => if l = 2 then s.htAuth 2 else s.htAuth l) = s.htAuth := by
    funext l
    split
    · subst l; rfl
    · rfl
  rw [h]

theorem top_path (k : Key) (r : Seed) (m : Msg) :
    (unsigned k r m).htAuth 2 = merkleAuth (hash k) (tip k) 14 (index k r m) := by rfl

def cachedSign (k : Key) (opt : Seed) (m : Msg) (readPath : Nat → Option (List Node)) :=
  let r := salt k opt m
  (readPath (index k r m)).map (fun auth => concreteEncSig (replace (unsigned k r m) auth))

theorem cached_ok (k : Key) (opt : Seed) (m : Msg) (readPath : Nat → Option (List Node))
    (ok : ∀ i, i < 2^14 → readPath i = some (merkleAuth (hash k) (tip k) 14 i)) :
    cachedSign k opt m readPath = some (sign k opt m) := by
  unfold cachedSign
  simp only [ok _ (index_bound ..), Option.map_some, ← top_path, replace_eq]
  rfl

theorem host_bytes (k : Key) (opt : Seed) (m : Msg) (read : Nat → Node)
    (v : Valid 0 (hash k) (tip k) read) :
    cachedSign k opt m (host (hash k) read (top k)) = some (sign k opt m) :=
  cached_ok k opt m _ (host_ok v)

theorem compact_bytes (k : Key) (opt : Seed) (m : Msg) (read : Nat → Node)
    (v : Valid 7 (hash k) (tip k) read) :
    cachedSign k opt m (compact (hash k) (tip k) read (top k)) = some (sign k opt m) :=
  cached_ok k opt m _ (compact_ok v)

end Blincs.Cache
#print axioms Blincs.Cache.slot_decode
#print axioms Blincs.Cache.slot_bounds
#print axioms Blincs.Cache.heap_valid
#print axioms Blincs.Cache.sibling
#print axioms Blincs.Cache.fetch_ok
#print axioms Blincs.Cache.path_split
#print axioms Blincs.Cache.host_ok
#print axioms Blincs.Cache.compact_ok
#print axioms Blincs.Cache.host_root_check
#print axioms Blincs.Cache.compact_root_check
#print axioms Blincs.Cache.key_ok
#print axioms Blincs.Cache.index_bound
#print axioms Blincs.Cache.replace_eq
#print axioms Blincs.Cache.top_path
#print axioms Blincs.Cache.cached_ok
#print axioms Blincs.Cache.host_bytes
#print axioms Blincs.Cache.compact_bytes
