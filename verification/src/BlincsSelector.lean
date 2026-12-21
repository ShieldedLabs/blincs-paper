import Blincs

/- Fixed-width reading of the 16 FORS windows and the hypertree index.
   See crates/blincs-verify/src/lib.rs, parse_selector and ht_coords.
   Bounds are proved separately so the default byte is never used. -/
namespace Blincs.Selector
open SlincsV2Prob Sample Capped SlincsV2EndToEnd

def byte (b : List UInt8) (i : Nat) : BitVec 32 :=
  BitVec.ofNat 32 (b[i]?.getD 0).toNat

def three (b : List UInt8) (n : Nat) : BitVec 32 :=
  byte b n ||| (byte b (n+1) <<< 8) ||| (byte b (n+2) <<< 16)

def four (b : List UInt8) (n : Nat) : BitVec 32 :=
  three b n ||| (byte b (n+3) <<< 24)

theorem drop_le (xs : List UInt8) (n : Nat) :
    bytesToNatLE (xs.drop n) = bytesToNatLE xs / 2^(8*n) := by
  induction n generalizing xs with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm (8*n) 8,Nat.pow_add,← Nat.div_div_eq_div_mul]
    cases xs with
    | nil => simp [bytesToNatLE]
    | cons x xs =>
      rw [List.drop_succ_cons,ih,bytesToNatLE]
      have := x.toNat_lt
      congr 1; omega

theorem next_byte (b : List UInt8) (n : Nat) :
    bytesToNatLE (b.drop n) = (byte b n).toNat + 256 * bytesToNatLE (b.drop (n+1)) := by
  unfold byte
  rw [show b[n]? = (b.drop n)[0]? by simp, ← List.drop_drop]
  cases b.drop n with
  | nil => rfl
  | cons x xs =>
    change x.toNat + _ = (x.toNat % 2^32) + 256 * bytesToNatLE xs
    have := x.toNat_lt
    omega

theorem fits (b : List UInt8) (i : Nat) : (byte b i).toNat < 256 := by
  unfold byte
  rw [BitVec.toNat_ofNat]
  have := (b[i]?.getD 0).toNat_lt
  omega

theorem put {x : BitVec 32} (n : Nat) (h : x.toNat < 2^n)
    (y : BitVec 32) (hy : y.toNat * 2^n < 2^32) :
    (x ||| (y <<< n)).toNat = x.toNat + 2^n * y.toNat := by
  rw [BitVec.toNat_or,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.mod_eq_of_lt hy,
    Nat.or_comm,Nat.mul_comm,← Nat.two_pow_add_eq_or_of_lt h,Nat.add_comm]

theorem three_expand (b : List UInt8) (n : Nat) :
    (three b n).toNat =
      (byte b n).toNat + 256 * (byte b (n+1)).toNat + 65536 * (byte b (n+2)).toNat := by
  have x := fits b n
  have y := fits b (n+1)
  have z := fits b (n+2)
  unfold three
  have xy := put 8 x (byte b (n+1)) (by omega)
  rw [put 16 (by rw [xy]; omega) _ (by omega), xy]
  <;> rfl

theorem three_ok (b : List UInt8) (n : Nat) :
    (three b n).toNat = bytesToNatLE (b.drop n) % 2^24 := by
  rw [three_expand, next_byte b n, next_byte b (n+1), next_byte b (n+2)]
  have := fits b n
  have := fits b (n+1)
  have := fits b (n+2)
  omega

theorem four_ok (b : List UInt8) (n : Nat) :
    (four b n).toNat = bytesToNatLE (b.drop n) % 2^32 := by
  have := fits b n
  have := fits b (n+1)
  have := fits b (n+2)
  have := fits b (n+3)
  unfold four
  rw [put 24 (by rw [three_expand]; omega) _ (by omega),three_expand,
      next_byte b n, next_byte b (n+1), next_byte b (n+2), next_byte b (n+3)]
  omega

theorem low_window (x s k w : Nat) (h : s + k ≤ w) :
    ((x % 2^w) >>> s) % 2^k = x / 2^s % 2^k := by
  rw [Nat.shiftRight_eq_div_pow,
      ← Nat.mod_mul_right_div_self,← Nat.pow_add,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h),
      Nat.pow_add,Nat.mod_mul_right_div_self]

def slot (b : List UInt8) (i : Fin 16) : BitVec 32 :=
  let bit := i.val * 11
  (three b (bit >>> 3) >>> (bit &&& 7)) &&& 2047

def index (b : List UInt8) : BitVec 32 :=
  four b 22 &&& 1073741823

theorem slot_ok (b : List UInt8) (i : Fin 16) :
    (slot b i).toNat = bytesToNatLE b / 2^(11*i.val) % 2^11 := by
  unfold slot
  simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, three_ok,
    show (2047 : BitVec 32).toNat = 2^11-1 by decide,
    show 7 = 2^3-1 by decide, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow (i.val * 11) 3]
  rw [low_window _ _ _ _ (by omega),drop_le,Nat.div_div_eq_div_mul,← Nat.pow_add]
  rw [show 8*(i.val * 11 / 2^3) + i.val * 11 % 2^3 = 11*i.val by omega]

theorem index_ok (b : List UInt8) :
    (index b).toNat = bytesToNatLE b / 2^176 % 2^30 := by
  unfold index
  rw [BitVec.toNat_and,four_ok,drop_le,
      show (1073741823 : BitVec 32).toNat = 2^30-1 by decide,Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide))]

theorem access_ok (b : Seed) (i : Fin 16) :
    (i.val*11 >>> 3)+2 < b.val.length ∧ 25 < b.val.length ∧
    i.val*11 < 2^32 ∧ i.val*11 &&& 7 < 8 ∧
    (slot b.val i).toNat < 2^11 ∧ (index b.val).toNat < 2^30 := by
  rw [b.property, Nat.shiftRight_eq_div_pow,show 7 = 2^3-1 by decide,
    Nat.and_two_pow_sub_one_eq_mod,slot_ok,index_ok]
  omega

def parse (b : Seed) : Nat × (Fin 16 → Nat) :=
  ((index b.val).toNat, fun i => ((slot b.val i).setWidth 16).toNat)

theorem parse_ok (b : Seed) :
    parse b = (bytesToNatLE b.val / 2^176 % 2^30,
      fun i : Fin 16 => bytesToNatLE b.val / 2^(11*i.val) % 2^11) := by
  apply Prod.ext (index_ok b.val)
  funext i
  change ((slot b.val i).setWidth 16).toNat = _
  rw [BitVec.toNat_setWidth,slot_ok]
  exact Nat.mod_eq_of_lt (by omega)

theorem message_selector (p r : Seed) (m : Msg) :
    parse (short p (digest (short p r.val SlincsV2S1.tKMsg) m.val).val SlincsV2S1.tHMsgFin) =
      suite.hMsg p r m := by
  rw [parse_ok]; rfl

def coords (j : BitVec 32) : Fin 3 → Nat × Nat
  | ⟨0, _⟩ => ((j >>> 8).toNat, ((j &&& 255).setWidth 16).toNat)
  | ⟨1, _⟩ => (((j >>> 8) >>> 8).toNat, (((j >>> 8) &&& 255).setWidth 16).toNat)
  | ⟨2, _⟩ => (0, (((j >>> 8) >>> 8).setWidth 16).toNat)

theorem coords_ok (j : BitVec 32) (h : j.toNat < 2^30) (l : Fin 3) :
    coords j l = (htTree j.toNat l, htLeaf j.toNat l) ∧
    (coords j l).1 < 2^22 ∧ (coords j l).2 < 2^(htHeight l) := by
  rcases l with ⟨l,hl⟩
  have : l=0 ∨ l=1 ∨ l=2 := by omega
  rcases this with rfl|rfl|rfl <;>
    simp only [coords,htTree,htLeaf,htHeight,BitVec.toNat_setWidth,BitVec.toNat_and,
      show (255 : BitVec 32).toNat = 2^8-1 by decide, Nat.and_two_pow_sub_one_eq_mod,
      BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,Prod.mk.injEq,true_and] <;> omega

end Blincs.Selector

#print axioms Blincs.Selector.drop_le
#print axioms Blincs.Selector.next_byte
#print axioms Blincs.Selector.three_ok
#print axioms Blincs.Selector.four_ok
#print axioms Blincs.Selector.low_window
#print axioms Blincs.Selector.slot_ok
#print axioms Blincs.Selector.index_ok
#print axioms Blincs.Selector.access_ok
#print axioms Blincs.Selector.parse_ok
#print axioms Blincs.Selector.message_selector
#print axioms Blincs.Selector.coords_ok
