import BlincsCache

/- MerkleStack::push from src/compact.rs. Each frame has one pending
   left child. The extra 'written' field is a ghost record of on_node
   callbacks indexed by horizontal position. The base frame is the root. -/
namespace Blincs.Stack
open SlincsV2EndToEnd SlincsV2Prob Sample Capped

variable {N : Type}

structure Frame (N : Type) where
  pending : N
  written : Nat → Option N

abbrev Frames (N : Type) : Nat → Type
  | 0 => Frame N
  | n+1 => Frame N × Frames N n

def blank (x : N) : (n : Nat) → Frames N n
  | 0 => Frame.mk x (fun _ => none)
  | n+1 => (Frame.mk x (fun _ => none),blank x n)

def visit (f : Frame N) (i : Nat) (x : N) : Frame N :=
  ⟨f.pending,fun j => if j = i then some x else f.written j⟩

def push (H : Cache.Hash N) : (n h i : Nat) → N → Frames N n → Frames N n
  | 0, _, i, x, f => {visit f i x with pending := x}
  | n+1, h, i, x, (f,tail) =>
    let g := visit f i x
    if (i &&& 1) = 0 then ({g with pending := x},tail)
    else
      let j := i >>> 1
      (g,push H n (h+1) j (H (h+1) j f.pending x) tail)

def Complete (H : Cache.Hash N) (leaf : Nat → N) (h k : Nat) (f : Frame N) : Prop :=
  ∀ u, f.written u = if u < k then some (merkleBuild H leaf h u) else none

def Ready (H : Cache.Hash N) (leaf : Nat → N) : (n h k : Nat) → Frames N n → Prop
  | 0, h, k, f =>
    Complete H leaf h k f ∧ (k = 1 → (show Frame N from f).pending = merkleBuild H leaf h 0)
  | n+1, h, k, (f,tail) =>
    Complete H leaf h k f ∧
    (k % 2 = 1 → f.pending = merkleBuild H leaf h (k-1)) ∧
    Ready H leaf n (h+1) (k / 2) tail

theorem empty (H : Cache.Hash N) (leaf : Nat → N) (x : N) (n h : Nat) :
    Ready H leaf n h 0 (blank x n) := by
  induction n generalizing h with
  | zero => simp [Ready,blank,Complete]
  | succ n ih =>
    rw [blank,Ready]
    exact ⟨by simp [Complete],by simp,ih _⟩

theorem record {H : Cache.Hash N} {leaf : Nat → N} {h k : Nat} {f : Frame N}
    (ok : Complete H leaf h k f) (s : N) :
    Complete H leaf h (k+1) {visit f k (merkleBuild H leaf h k) with pending := s} := by
  intro u
  simp only [visit,ok u]
  split
  · subst u; simp
  · split <;> split <;> first | rfl | omega

theorem step (H : Cache.Hash N) (leaf : Nat → N) (n h k : Nat)
    (s : Frames N n) (ok : Ready H leaf n h k s) (bound : k < 2^n) :
    Ready H leaf n h (k+1) (push H n h k (merkleBuild H leaf h k) s) := by
  induction n generalizing h k with
  | zero =>
    have : k = 0 := by omega
    subst k
    rw [Ready] at ok
    rw [push]; apply And.intro
    · exact record ok.1 _
    · exact fun _ => rfl
  | succ n ih =>
    change Frame N × Frames N n at s
    rcases s with ⟨f,tail⟩
    rw [Ready] at ok
    rw [push,show k &&& 1 = k % 2 from Nat.and_two_pow_sub_one_eq_mod k 1]
    by_cases he : k % 2 = 0
    · rw [ite_eq_left he,Ready, show (k+1)/2 = k/2 by omega]
      exact ⟨record ok.1 _,fun _ => rfl,ok.2.2⟩
    · rw [ite_eq_right he]
      dsimp only
      have left := ok.2.1 (by omega)
      have lt : k / 2 < 2^n := by rw [Nat.pow_succ] at bound; omega
      have parent : H (h+1) (k >>> 1) f.pending (merkleBuild H leaf h k) =
          merkleBuild H leaf (h+1) (k/2) := by
        rw [left,Nat.shiftRight_eq_div_pow,merkleBuild,
          show 2 * (k/2) = k-1 by omega,show k-1+1=k by omega]
      rw [parent,Nat.shiftRight_eq_div_pow,Ready,show (k+1)/2=k/2+1 by omega]
      exact ⟨record ok.1 f.pending,by omega,ih _ _ _ ok.2.2 lt⟩

def stack (H : Cache.Hash N) (leaf : Nat → N) (x : N) (n k : Nat) : Frames N n :=
  (List.range k).foldl (fun s i => push H n 0 i (leaf i) s) (blank x n)

theorem invariant (H : Cache.Hash N) (leaf : Nat → N) (x : N) (n k : Nat) (hk : k ≤ 2^n) :
    Ready H leaf n 0 k (stack H leaf x n k) := by
  induction k with
  | zero => exact empty H leaf x n 0
  | succ k ih =>
    unfold stack
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact step H leaf n 0 k _ (ih (by omega)) hk


def peek : (n : Nat) → Frames N n → N
  | 0, f => f.pending
  | n+1, (_,tail) => peek n tail

def lookup : (n : Nat) → Frames N n → Nat → Nat → Option N
  | 0, f, _, u => f.written u
  | _+1, (f,_), 0, u => f.written u
  | n+1, (_,tail), l+1, u => lookup n tail l u

theorem root_of_ready (H : Cache.Hash N) (leaf : Nat → N) (n h : Nat)
    (s : Frames N n) (ok : Ready H leaf n h (2^n) s) :
    peek n s = merkleBuild H leaf (h+n) 0 := by
  induction n generalizing h with
  | zero =>
    rw [Ready] at ok
    exact ok.2 rfl
  | succ n ih =>
    rcases s with ⟨f,tail⟩
    rw [Ready,Nat.pow_succ,Nat.mul_div_cancel _ (by decide : 0<2)] at ok
    rw [peek,ih _ _ ok.2.2,show h+1+n=h+(n+1) by omega]

theorem lookup_of_ready (H : Cache.Hash N) (leaf : Nat → N) (n h k : Nat)
    (s : Frames N n) (ok : Ready H leaf n h k s) (l u : Nat) (hl : l ≤ n) :
    lookup n s l u =
      if u < k / 2^l then some (merkleBuild H leaf (h+l) u) else none := by
  induction n generalizing h k l with
  | zero =>
    have : l=0 := by omega
    subst l
    rw [Ready] at ok
    rw [Nat.pow_zero,Nat.div_one]
    exact ok.1 u
  | succ n ih =>
    rcases s with ⟨f,tail⟩
    rw [Ready] at ok
    cases l with
    | zero =>
      rw [Nat.pow_zero,Nat.div_one]
      exact ok.1 u
    | succ l =>
      rw [lookup, ih _ _ _ ok.2.2 _ (by omega), Nat.div_div_eq_div_mul, Nat.pow_succ,
        Nat.mul_comm 2 (2^l),show h+1+l=h+(l+1) by omega]

theorem root_ok (H : Cache.Hash N) (leaf : Nat → N) (x : N) (n : Nat) :
    peek n (stack H leaf x n (2^n)) = merkleBuild H leaf n 0 := by
  simpa only [Nat.zero_add] using root_of_ready H leaf n 0 _ (invariant H leaf x n _ (Nat.le_refl _))

theorem emitted (H : Cache.Hash N) (leaf : Nat → N) (x : N) (n h u : Nat)
    (hh : h ≤ n) (hu : u < 2^(n-h)) :
    lookup n (stack H leaf x n (2^n)) h u = some (merkleBuild H leaf h u) := by
  rw [lookup_of_ready H leaf n 0 (2^n) _ (invariant _ _ _ _ _ (Nat.le_refl _)) h u hh,Nat.zero_add]
  have p : 2^n / 2^h = 2^(n-h) := by
    have e : 2^n = 2^(n-h) * 2^h := by rw [← Nat.pow_add,Nat.sub_add_cancel hh]
    rw [e,Nat.mul_div_cancel _ (Nat.two_pow_pos h)]
  rw [p,ite_eq_left hu]

/-- Materialize the compact callback table using the same one-based slots.
    A default at unused entries is unobservable in the valid range. -/
def cache (base : Nat) (s : Frames N 14) (d : N) (i : Nat) :=
  let h := 14-i.log2
  if base ≤ h then (lookup 14 s h (i-2^i.log2)).getD d else d

theorem built_valid (H : Cache.Hash N) (leaf : Nat → N) (x : N) (base : Nat) :
    Cache.Valid base H leaf (cache base (stack H leaf x 14 (2^14)) x) := by
  intro h u lo hi hu
  unfold cache
  simp only [(Cache.slot_decode hi hu).1,(Cache.slot_decode hi hu).2,lo,↓reduceIte,
    emitted _ _ _ 14 h u hi hu,Option.getD_some]

def keyStack (k : Key) :=
  stack (Cache.hash k) (Cache.tip k) suite.defNode 14 (2^14)

def streamKey (k : Key) := concreteEncVK (k.publicSeed, peek 14 (keyStack k))

theorem key_bytes (k : Key) : streamKey k = keyGen k := by
  unfold streamKey keyStack
  rw [root_ok]; rfl

def withStack (k : Key) (o : Seed) (m : Msg) :=
  let s := keyStack k
  Cache.cachedSign k o m (Cache.compact (Cache.hash k) (Cache.tip k)
    (cache 7 s suite.defNode) (peek 14 s))

theorem compact_key_sign (k : Key) (o : Seed) (m : Msg) :
    withStack k o m = some (sign k o m) := by
  unfold withStack keyStack
  simp only [root_ok]
  exact Cache.compact_bytes k o m _ (built_valid _ _ _ _)

end Blincs.Stack
#print axioms Blincs.Stack.empty
#print axioms Blincs.Stack.record
#print axioms Blincs.Stack.step
#print axioms Blincs.Stack.invariant
#print axioms Blincs.Stack.root_of_ready
#print axioms Blincs.Stack.lookup_of_ready
#print axioms Blincs.Stack.root_ok
#print axioms Blincs.Stack.emitted
#print axioms Blincs.Stack.built_valid
#print axioms Blincs.Stack.key_bytes
#print axioms Blincs.Stack.compact_key_sign
