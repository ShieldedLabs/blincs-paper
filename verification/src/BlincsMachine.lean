import BlincsRust

/- Register result semantics for the straight-line leaf routines observed
   in the counter objects. Register file entries carry all 64 bits including
   any high bits left unspecified by the argument ABI. No memory access,
   flags, PC, call/return, or ABI preservation claim is included. -/
namespace Blincs.Machine
open Codegen

abbrev Regs := Nat → Word
def low (n : Nat) (x : Word) : Word := (x.setWidth n).setWidth 64
def put (s : Regs) (d : Nat) (x : Word) : Regs := fun i => if i = d then x else s i

inductive Inst where
  | literal (d : Nat) (c : Word)
  | copyLow (d r width : Nat)
  | shl (d r bits : Nat)
  | shl32 (d r bits : Nat)
  | insertZero (d r lsb width : Nat)
  | masked (d r : Nat) (c : Word)
  | bor (d p q : Nat)
  | borLit (d r : Nat) (c : Word)
  | borShift (d p q bits : Nat)

def step (s : Regs) : Inst → Regs
  | .literal d c => put s d c
  | .copyLow d r n => put s d (low n (s r))
  | .shl d r n => put s d (s r <<< n)
  | .shl32 d r n => put s d (low 32 (s r <<< n))
  | .insertZero d r n w => put s d (low w (s r) <<< n)
  | .masked d r c => put s d (s r &&& c)
  | .bor d p q => put s d (s p ||| s q)
  | .borLit d r c => put s d (s r ||| c)
  | .borShift d p q n => put s d (s p ||| (s q <<< n))

def run : List Inst → Regs → Regs
  | [], s => s
  | op :: rest, s => run rest (step s op)

theorem low_bound (w : Nat) (x : Word) : (low w x).toNat < 2^w := by
  unfold low
  rw [BitVec.toNat_setWidth]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (x.setWidth w).isLt

theorem low_eq {w : Nat} {x : Word} (h : x.toNat < 2^w) : low w x = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [low,BitVec.toNat_setWidth,Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt x.isLt]

theorem shl32_exact {w n : Nat} (x : Word) (h : w+n ≤ 32) :
    low 32 (low w x <<< n) = low w x <<< n := by
  apply low_eq
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  apply Nat.lt_of_le_of_lt (Nat.mod_le _ _)
  apply Nat.lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0<2) h)
  rw [Nat.pow_add]
  exact Nat.mul_lt_mul_of_pos_right (low_bound w x) (Nat.two_pow_pos _)

theorem mask_exact (x : Word) (w : Nat) (h : w < 64) :
    x &&& BitVec.ofNat 64 (2^w-1) = low w x := by
  apply BitVec.eq_of_toNat_eq
  have lt : 2^w < 2^64 := Nat.pow_lt_pow_right (by decide) h
  rw [BitVec.toNat_and,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 2^w-1<2^64),
      Nat.and_two_pow_sub_one_eq_mod]
  unfold low
  rw [BitVec.toNat_setWidth,BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by have := Nat.mod_lt x.toNat (Nat.two_pow_pos w);omega : x.toNat % 2^w < 2^64)]

theorem mask8 (x : Word) : x &&& 255#64 = low 8 x := mask_exact x 8 (by decide)
theorem mask16 (x : Word) : x &&& 65535#64 = low 16 x := mask_exact x 16 (by decide)

theorem generated (s : Regs) (p : List Inst) (rho : Nat → Word) (e : Expr)
    (h : run p s 0 = eval rho e) :
    execute rho (lower e) [] = some [run p s 0] := by
  rw [result,h]

end Blincs.Machine
#print axioms Blincs.Machine.low_bound
#print axioms Blincs.Machine.low_eq
#print axioms Blincs.Machine.shl32_exact
#print axioms Blincs.Machine.mask_exact
#print axioms Blincs.Machine.mask8
#print axioms Blincs.Machine.mask16
#print axioms Blincs.Machine.generated
