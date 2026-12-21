import BlincsSelector

/- Standalone verifier's table-free CNS update from crates/blincs-verify.
   Each step is u64 down to position 27, then u32 at 26..1. Wraps, the
   right shift, and both u32 conversions are explicit. -/
namespace Blincs.Cns
open SlincsV2S1 SlincsV2Prob Sample

def width (x : Nat) := if x ≤ 26 then 32 else 64

def tz (x : Nat) := (BitVec.ofNat 32 x).ctz.toNat

def oddInv (x : Nat) : Nat :=
  let modulus := 2^width x
  let d := x >>> tz x
  let round (i : Nat) := (i * ((2+modulus-(d*i)%modulus)%modulus))%modulus
  let first := ((3*d)%modulus) ^^^ 2
  let i := round (round (round first))
  if x ≤ 26 then i else round i

def coeff (x c factor : Nat) : Nat :=
  ((((c*factor)%2^width x) >>> tz x) * oddInv x) % 2^width x

/-- An exhaustive check over fixed loop positions and possible bucket
    sizes, independent of the input rank. -/
def cell (x m : Nat) : Bool :=
  let c := choose x m
  let modulus := 2^width x
  decide (tz x < width x ∧ c < modulus ∧ choose (x+1) m ≤ modulus ∧
    (m > 1 → coeff x c m = choose (x-1) (m-1)) ∧
    (0 < m → m ≤ x → coeff x c (x-m) = choose (x-1) m))

def row (x : Nat) : Bool := (List.range 24).all (cell x)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem table : (List.range 63).all (fun j => row (j+1)) = true := by decide +kernel


theorem cell_ok {x m : Nat} (lo : 0 < x) (hi : x ≤ 63) (hm : m ≤ 23) :
    tz x < width x ∧ choose x m < 2^width x ∧ choose (x+1) m ≤ 2^width x ∧
    (m > 1 → coeff x (choose x m) m = choose (x-1) (m-1)) ∧
    (0 < m → m ≤ x → coeff x (choose x m) (x-m) = choose (x-1) m) := by
  have h := List.all_eq_true.mp table (x-1) (List.mem_range.mpr (by omega))
  rw [show x-1+1=x by omega] at h
  have hc := List.all_eq_true.mp h m (List.mem_range.mpr (by omega))
  exact of_decide_eq_true hc

theorem impossible (n m : Nat) (h : m > n) : choose n m = 0 := by
  induction n generalizing m with
  | zero => cases m with
    | zero => omega
    | succ => rfl
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [choose,ih _ (by omega),ih _ (by omega)]

theorem narrowing (m r : Nat) (hm : m ≤ 23) (hr : r < choose 27 m) :
    choose 26 m < 2^25 ∧ r < 2^25 := by
  have cert : (List.range 24).all (fun j => decide (choose 27 j < 2^25)) = true := by decide +kernel
  have h : choose 27 m < 2^25 := of_decide_eq_true (List.all_eq_true.mp cert m
    (List.mem_range.mpr (by omega)))
  have := choose_mono_left (k:=m) (show 26 ≤ 27 by decide)
  omega

/-- Descending positions written to the output mask. Each iteration uses
    the previous coefficient, updated by the wrapping operations above. -/
def scan : Nat → Nat → Nat → Nat → List Nat
  | 0,m,_,_ => if 0 < m then [0] else []
  | x+1,m,r,c =>
    if 0 < m ∧ c ≤ r then
      (x+1) :: scan x (m-1) (r-c) (if m-1 > 0 then coeff (x+1) c m else 0)
    else
      scan x m r (if m > 0 then coeff (x+1) c ((x+1+2^32-m)%2^32) else 0)

theorem scan_zero (x r c : Nat) : scan x 0 r c = [] := by
  induction x generalizing c with
  | zero => rfl
  | succ x ih => rw [scan,ite_eq_right (by omega), ih]

theorem skip (x m r : Nat) (h : r < choose (x+1) (m+1)) :
    cnsUnrankDesc (x+1+1) (m+1) r = cnsUnrankDesc (x+1) (m+1) r := by
  rw [cnsUnrankDesc,cnsFindDigit,ite_eq_right (by omega)]
  rfl

theorem pick (x m r : Nat) (h : choose (x+1) (m+1) ≤ r) :
    cnsUnrankDesc (x+1+1) (m+1) r =
    (x+1) :: cnsUnrankDesc (x+1) m (r-choose (x+1) (m+1)) := by
  rw [cnsUnrankDesc,cnsFindDigit,ite_eq_left h]

theorem scan_ok (x m r c : Nat) (hx : x ≤ 63) (hm : m ≤ 23)
    (hr : r < choose (x+1) m) (hc : m > 0 → c = choose x m) :
    scan x m r c = cnsUnrankDesc (x+1) m r := by
  induction x generalizing m r c with
  | zero =>
    by_cases big : m > 1
    · rw [impossible 1 m big] at hr; omega
    have : m = 0 ∨ m = 1 := by omega
    rcases this with rfl|rfl <;> rfl
  | succ x ih =>
    cases m with
    | zero => rw [scan_zero,cnsUnrankDesc]
    | succ m =>
      have a := cell_ok (x:=x+1) (by omega) hx hm
      rw [hc (by omega),scan]
      by_cases taken : choose (x+1) (m+1) ≤ r
      · rw [ite_eq_left (And.intro (by omega) taken),pick x m r taken]
        congr 1
        rw [Nat.add_sub_cancel]
        rw [choose] at hr
        apply ih _ _ _ (by omega) (by omega) (by omega)
        intro h
        rw [ite_eq_left h]
        exact a.2.2.2.1 (by omega)
      · have small : m+1 ≤ x+1 := by
          apply Nat.le_of_not_gt; intro excess
          rw [impossible _ _ excess] at taken; omega
        rw [ite_eq_right (by omega),skip x m r (by omega)]
        apply ih _ _ _ (by omega) hm (by omega)
        intro h
        rw [ite_eq_left h, show (x+1+2^32-(m+1))%2^32 = x+1-(m+1) by omega]
        exact a.2.2.2.2 h small

def split128 (d : Nat) : Nat × Nat × Nat × Nat :=
  let lo := BitVec.ofNat 64 d
  let hi := BitVec.ofNat 64 (d/2^64)
  ((lo &&& 144115188075855871).toNat,
   (((lo >>> 57) ||| (hi <<< 7)) &&& 34359738367).toNat,
   (((hi >>> 28) &&& 16777215).setWidth 32).toNat,
   (((hi >>> 52) &&& 4095).setWidth 32).toNat)

theorem split_ok (d : Nat) (h : d < 2^128) :
    split128 d = (d%2^57,d/2^57%2^35,d/2^92%2^24,d/2^116%2^12) := by
  unfold split128
  have hh : d/2^64 < 2^64 := by omega
  have hl : d%2^64/2^57 < 2^7 := by omega
  simp only [Prod.mk.injEq,BitVec.toNat_and,BitVec.toNat_or,BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,Nat.mod_eq_of_lt hh,
    show (144115188075855871 : BitVec 64).toNat = 2^57-1 by decide,
    show (34359738367 : BitVec 64).toNat = 2^35-1 by decide,
    show (16777215 : BitVec 64).toNat = 2^24-1 by decide,
    show (4095 : BitVec 64).toNat = 2^12-1 by decide,Nat.and_two_pow_sub_one_eq_mod]
  have shift (x : Nat) : x * 2^7 % 2^64 = 2^7 * (x % 2^57) := by
    rw [Nat.mul_comm,show 2^64 = 2^7*2^57 by decide,Nat.mul_mod_mul_left]
  rw [shift,Nat.or_comm,← Nat.two_pow_add_eq_or_of_lt hl]
  omega

/-- Unsigned mask of all selected bit positions. -/
def mask : List Nat → Nat
  | [] => 0
  | i::is => (1 <<< i) ||| mask is

theorem mask_ok (ps : List Nat) (i : Nat) : (mask ps).testBit i = true ↔ i ∈ ps := by
  induction ps with
  | nil => simp [mask]
  | cons j js ih =>
    rw [mask,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,ih,List.mem_cons,eq_comm (a:=j)]

def group (x m r : Nat) := (scan x m r (Blincs.Fast.binom x m)).reverse

theorem group_ok (x m r : Nat) (hx : x ≤ 63) (hm : m ≤ 23) (hr : r < choose (x+1) m) :
    group x m r = (cnsUnrankDesc (x+1) m r).reverse := by
  unfold group
  rw [scan_ok x m r _ hx hm hr (fun _ => Blincs.Fast.binom_ok x m)]

def digits (b : Node) : List Nat :=
  let (r0,r1,r2,r3) := split128 (bytes16ToNat b)
  let w := mergeBucketAt 3 0 15 (group 14 9 r3) (List.replicate 6 4)
  let w := mergeBucketAt 2 0 27 (group 26 12 r2) w
  let w := mergeBucketAt 1 0 41 (group 40 14 r1) w
  mergeBucketAt 0 0 64 (group 63 23 r0) w

theorem digits_ok (b : Node) : digits b = wotsMtBytes b := by
  obtain ⟨h0,h1,h2,h3,_⟩ := s1_slice_capacities
  unfold digits
  rw [split_ok _ (bytes16ToNat_lt b)]
  dsimp only
  rw [group_ok 14 9 _ (by decide) (by decide) (Nat.lt_trans (Nat.mod_lt _ (by decide)) h3),
      group_ok 26 12 _ (by decide) (by decide) (Nat.lt_trans (Nat.mod_lt _ (by decide)) h2),
      group_ok 40 14 _ (by decide) (by decide) (Nat.lt_trans (Nat.mod_lt _ (by decide)) h1),
      group_ok 63 23 _ (by decide) (by decide) (Nat.lt_trans (Nat.mod_lt _ (by decide)) h0)]
  rfl

/- Host step2_binom preloads two candidates for the next coefficient.
   The result is independent of which one is loaded first. The mask
   representation below records positions in descending order. -/
def step (x m r c : Nat) : List Nat × Nat × Nat :=
  if m > 0 ∧ r ≥ c then ([x],m-1,r-c) else ([],m,r)

def serial : Nat → Nat → Nat → List Nat
  | 0,m,_ => if 0 < m then [0] else []
  | x+1,m,r =>
    let (p,m',r') := step (x+1) m r (Blincs.Fast.binom (x+1) m)
    p ++ serial x m' r'

theorem serial_ok (x m r : Nat) (hr : r < choose (x+1) m) :
    serial x m r = cnsUnrankDesc (x+1) m r := by
  induction x generalizing m r with
  | zero =>
    by_cases big : m > 1
    · rw [impossible 1 m big] at hr; omega
    have : m = 0 ∨ m = 1 := by omega
    rcases this with rfl|rfl <;> rfl
  | succ x ih =>
    rw [serial,Blincs.Fast.binom_ok,step]
    cases m with
    | zero =>
      rw [ite_eq_right (by omega)]
      dsimp only
      rw [List.nil_append,ih _ _ (by simpa only [choose] using hr),cnsUnrankDesc,cnsUnrankDesc]
    | succ m =>
      by_cases taken : choose (x+1) (m+1) ≤ r
      · rw [ite_eq_left (And.intro (by omega) taken),pick x m r taken]
        dsimp only
        rw [List.singleton_append,Nat.add_sub_cancel]
        rw [choose] at hr
        rw [ih _ _ (by omega)]
      · rw [ite_eq_right (by omega),skip x m r (by omega)]
        dsimp only
        rw [List.nil_append,ih _ _ (by omega)]

def pair (x m r : Nat) : List Nat × Nat × Nat :=
  let c0 := Blincs.Fast.binom (x+1) m
  let c1s := Blincs.Fast.binom x m
  let c1p := Blincs.Fast.binom x (m-1)
  let p0 := m > 0 ∧ c0 ≤ r
  let q := if p0 then r-c0 else r
  let k := if p0 then m-1 else m
  let c1 := if p0 then c1p else c1s
  let (ps,l,t) := step x k q c1
  ((if p0 then [x+1] else []) ++ ps,l,t)

theorem pair_ok (x m r : Nat) :
    pair x m r =
      let (a,k,q) := step (x+1) m r (Blincs.Fast.binom (x+1) m)
      let (b,l,t) := step x k q (Blincs.Fast.binom x k)
      (a++b,l,t) := by
  by_cases take : m > 0 ∧ Blincs.Fast.binom (x+1) m ≤ r
  · simp only [pair,step,ge_iff_le,take,true_and,↓reduceIte]
  · simp only [pair,step,ge_iff_le,take,↓reduceIte]

def paired : Nat → Nat → Nat → List Nat
  | 0,m,r => serial 0 m r
  | n+1,m,r =>
    let (ps,k,q) := pair (2*n+1) m r
    ps ++ paired n k q

theorem paired_ok (n m r : Nat) : paired n m r = serial (2*n) m r := by
  induction n generalizing m r with
  | zero => rfl
  | succ n ih =>
    rw [paired,pair_ok,Nat.mul_succ,serial]
    dsimp only
    rw [ih,serial.eq_2 _ _ (2*n),List.append_assoc]

def host63 (r : Nat) :=
  let (p,m,q) := step 63 23 r (Blincs.Fast.binom 63 23)
  p ++ paired 31 m q

theorem host63_ok (r : Nat) : host63 r = serial 63 23 r := by
  unfold host63
  dsimp only
  rw [paired_ok,serial.eq_2 _ _ 62]

/-- Positions selected by the host two-step loop and the 12-bit final table.
    The final lookup is represented by the loop used to construct its entry. -/
def hostDigits (b : Node) : List Nat :=
  let (r0,r1,r2,r3) := split128 (bytes16ToNat b)
  let w := mergeBucketAt 3 0 15 (serial 14 9 r3).reverse (List.replicate 6 4)
  let w := mergeBucketAt 2 0 27 (paired 13 12 r2).reverse w
  let w := mergeBucketAt 1 0 41 (paired 20 14 r1).reverse w
  mergeBucketAt 0 0 64 (host63 r0).reverse w

theorem host_digits_ok (b : Node) : hostDigits b = wotsMtBytes b := by
  obtain ⟨h0,h1,h2,h3,_⟩ := s1_slice_capacities
  unfold hostDigits
  rw [split_ok _ (bytes16ToNat_lt b)]
  dsimp only
  rw [host63_ok,paired_ok,paired_ok]
  simp only [show 2*20=40 by decide,show 2*13=26 by decide]
  rw [serial_ok 14 9 _ (Nat.lt_trans (Nat.mod_lt _ (by decide)) h3),
      serial_ok 26 12 _ (Nat.lt_trans (Nat.mod_lt _ (by decide)) h2),
      serial_ok 40 14 _ (Nat.lt_trans (Nat.mod_lt _ (by decide)) h1),
      serial_ok 63 23 _ (Nat.lt_trans (Nat.mod_lt _ (by decide)) h0)]
  rfl

end Blincs.Cns
#print axioms Blincs.Cns.table
#print axioms Blincs.Cns.cell_ok
#print axioms Blincs.Cns.impossible
#print axioms Blincs.Cns.narrowing
#print axioms Blincs.Cns.scan_zero
#print axioms Blincs.Cns.skip
#print axioms Blincs.Cns.pick
#print axioms Blincs.Cns.scan_ok
#print axioms Blincs.Cns.split_ok
#print axioms Blincs.Cns.mask_ok
#print axioms Blincs.Cns.group_ok
#print axioms Blincs.Cns.digits_ok
#print axioms Blincs.Cns.serial_ok
#print axioms Blincs.Cns.pair_ok
#print axioms Blincs.Cns.paired_ok
#print axioms Blincs.Cns.host63_ok
#print axioms Blincs.Cns.host_digits_ok
