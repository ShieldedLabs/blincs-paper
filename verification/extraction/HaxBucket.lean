import HaxOdd
import HaxComb
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1

/- One accumulator at a program point. The current bit x is the next
   position to be processed. The already produced prefix is in p. -/
structure Bucket where
  c : Nat
  m : Nat
  r : Nat
  p : Nat

def Bucket.Valid (b : Bucket) (x : Nat) : Prop :=
  b.m ≤ 23 ∧ b.r < choose (x+1) b.m ∧ b.c = (if b.m > 0 then choose x b.m else 0)

def Bucket.done (b : Bucket) (x : Nat) : U64 :=
  un64 (b.p ||| Cns.mask (Cns.scan x b.m b.r b.c))

def Bucket.advance (b : Bucket) (x : Nat) : Bucket :=
  if b.m > 0 ∧ b.c ≤ b.r then
    ⟨if b.m-1 > 0 then Cns.coeff x b.c b.m else 0,b.m-1,b.r-b.c,b.p ||| (1 <<< x)⟩
  else
    ⟨if b.m > 0 then Cns.coeff x b.c ((x+2^32-b.m)%2^32) else 0,b.m,b.r,b.p⟩

theorem Bucket.advance_valid (b : Bucket) (x : Nat) (hx : x < 63) (h : b.Valid (x+1)) :
    (b.advance (x+1)).Valid x := by
  rcases b with ⟨c,m,r,p⟩
  simp only [Valid,advance] at *
  rcases h with ⟨hm,hr,hc⟩
  cases m with
  | zero =>
    have hr' : r < 1 := by simpa only [choose] using hr
    simp only [Nat.lt_irrefl,false_and,ite_false,choose]
    exact ⟨by omega,hr',trivial⟩
  | succ m =>
    rw [ite_eq_left (by omega)] at hc
    subst c
    have a := Cns.cell_ok (x:=x+1) (by omega) (by omega) hm
    by_cases pick : choose (x+1) (m+1) ≤ r
    · rw [ite_eq_left (And.intro (by omega) pick)]
      rw [choose] at hr
      simp only [Nat.add_sub_cancel]
      refine ⟨by omega,by omega,?_⟩
      split
      · exact a.2.2.2.1 (by omega)
      · rfl
    · rw [ite_eq_right (by omega)]
      dsimp only
      have small : m+1 ≤ x+1 := by
        apply Nat.le_of_not_gt; intro excess
        rw [Cns.impossible _ _ excess] at pick; omega
      refine ⟨hm,by omega,?_⟩
      simp only [ite_eq_left (show m+1 > 0 by omega),
          show (x+1+2^32-(m+1))%2^32 = x+1-(m+1) by omega]
      exact a.2.2.2.2 (by omega) small

theorem Bucket.advance_done (b : Bucket) (x : Nat) :
    (b.advance (x+1)).done x = b.done (x+1) := by
  unfold advance done
  rw [Cns.scan]
  by_cases pick : b.m > 0 ∧ b.c ≤ b.r
  · rw [ite_eq_left pick,ite_eq_left pick]
    simp only [Cns.mask,Nat.or_assoc]
  · rw [ite_eq_right pick,ite_eq_right pick]

theorem Bucket.bounds (b : Bucket) (x : Nat) (lo : 1 ≤ x) (hi : x ≤ 63) (h : b.Valid x) :
    b.c < 2^Cns.width x ∧ b.m < 2^32 ∧ b.r < 2^Cns.width x := by
  rcases h with ⟨hm,hr,hc⟩
  have z := Cns.cell_ok lo hi hm
  refine ⟨?_,by omega,Nat.lt_of_lt_of_le hr z.2.2.1⟩
  rw [hc]
  split
  · exact z.2.1
  · exact Nat.two_pow_pos _

abbrev Slots (w : UScalarTy) := UScalar w × U32 × UScalar w × U64
def Bucket.words (b : Bucket) (w : UScalarTy) : Slots w :=
  (num w b.c,un32 b.m,num w b.r,un64 b.p)

theorem un64_or (x y : Nat) : un64 x ||| un64 y = un64 (x ||| y) := by
  change UScalar.mk (ty:=.U64) (BitVec.ofNat 64 x ||| BitVec.ofNat 64 y) =
    UScalar.mk (ty:=.U64) (BitVec.ofNat 64 (x ||| y))
  rw [BitVec.ofNat_or]

end Blincs.Direct
#print axioms Blincs.Direct.Bucket.advance_valid
#print axioms Blincs.Direct.Bucket.advance_done
#print axioms Blincs.Direct.Bucket.bounds
#print axioms Blincs.Direct.un64_or
