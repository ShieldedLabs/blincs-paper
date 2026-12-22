import BlincsDecode
import SlincsV2Prob

/- Executable semantics for the straight-line integer comparisons in
   blake3_servil_core::ct::eq_32. Addresses wrap modulo 2^64. The immutable
   memory must provide the two readable 32-byte ranges. The ranges may
   overlap and no alignment is required. The observed events are the
   logical eight-byte loads, including both parts of each LDP. -/
namespace Blincs.Equality
open SlincsV2Prob Machine Codegen

abbrev Mem := Word → UInt8

def addr (p : Word) (k : Nat) := p + BitVec.ofNat 64 k

def region (m : Mem) (p : Word) (n : Nat) : List UInt8 :=
  (List.range n).map fun i => m (addr p i)

def load (m : Mem) (p : Word) : Word :=
  BitVec.ofNat 64 (bytesToNatLE (region m p 8))

theorem region_length (m : Mem) (p : Word) (n : Nat) : (region m p n).length = n := by
  simp [region]

theorem load_exact (m : Mem) (p q : Word) :
    load m p = load m q ↔ region m p 8 = region m q 8 := by
  have bounded (a : Word) : bytesToNatLE (region m a 8) < 2^64 := by
    have h := bytesToNatLE_lt (region m a 8)
    rw [region_length] at h;exact h
  unfold load
  rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (bounded p),Nat.mod_eq_of_lt (bounded q)]
  exact ⟨bytesToNatLE_inj (by rw [region_length,region_length]),congrArg _⟩

theorem region_split (m : Mem) (p : Word) (n k : Nat) :
    region m p (n+k) = region m p n ++ region m (addr p n) k := by
  simp only [region,List.range_add,List.map_append,List.map_map,Function.comp_def,
    addr,BitVec.ofNat_add,BitVec.add_assoc]

theorem equal_words (m : Mem) (p q : Word) :
    (load m p = load m q ∧ load m (addr p 8) = load m (addr q 8) ∧
      load m (addr p 16) = load m (addr q 16) ∧
      load m (addr p 24) = load m (addr q 24)) ↔ region m p 32 = region m q 32 := by
  simp only [load_exact]
  have parts (r : Word) :
      region m r 32 = ((region m r 8 ++ region m (addr r 8) 8) ++
        region m (addr r 16) 8) ++ region m (addr r 24) 8 := by
    rw [region_split m r 24 8, region_split m r 16 8, region_split m r 8 8]
  rw [parts,parts]
  have join (a b c d : List UInt8) (h : a.length = c.length) :
      a ++ b = c ++ d ↔ a = c ∧ b = d := by
    constructor
    · intro e;exact List.append_inj e h
    · rintro ⟨rfl,rfl⟩;rfl
  rw [join _ _ _ _ (by simp [region_length]),join _ _ _ _ (by simp [region_length]),
    join _ _ _ _ (by simp [region_length])]
  simp only [and_assoc]

inductive Op where
  | read (dst base off : Nat)
  | xorAt (dst base off : Nat)
  | pair (lo hi base off : Nat)
  | eor (d a b : Nat)
  | bor (d a b : Nat) (flags : Bool)
  | testZero (x : Nat) (byte : Bool)
  | set (dst : Nat) (eq byte : Bool)
  deriving DecidableEq, Repr

structure State where
  r : Regs
  z : Bool
  reads : List Word

def flag8 (b : Bool) : BitVec 8 := if b then 1 else 0

def flag64 (b : Bool) : Word := if b then 1 else 0

def write8 (old : Word) (b : Bool) : Word :=
  old.extractLsb' 8 56 ++ flag8 b

theorem write8_low (old : Word) (b : Bool) :
    (write8 old b).setWidth 8 = flag8 b := by
  unfold write8
  erw [BitVec.setWidth_append (w:=56) (v:=8)]
  simp

def execute (m : Mem) (s : State) : Op → State
  | .read d a k =>
    let p := addr (s.r a) k
    ⟨put s.r d (load m p),s.z,s.reads ++ [p]⟩
  | .xorAt d a k =>
    let p := addr (s.r a) k
    let x := s.r d ^^^ load m p
    ⟨put s.r d x,x == 0,s.reads ++ [p]⟩
  | .pair d e a k =>
    let p := addr (s.r a) k
    let q := addr (s.r a) (k+8)
    ⟨put (put s.r d (load m p)) e (load m q),s.z,s.reads ++ [p,q]⟩
  | .eor d a b => {s with r := put s.r d (s.r a ^^^ s.r b)}
  | .bor d a b f =>
    let x := s.r a ||| s.r b
    {s with r := put s.r d x, z := if f then x == 0 else s.z}
  | .testZero x byte =>
    {s with z := if byte then (s.r x).setWidth 8 == 0 else s.r x == 0}
  | .set d eq byte =>
    let b := if eq then s.z else !s.z
    {s with r := put s.r d (if byte then write8 (s.r d) b else flag64 b)}

def runOps (m : Mem) : List Op → State → State
  | [], s => s
  | op::ops,s => runOps m ops (execute m s op)

def start (r : Regs) (z : Bool) : State := ⟨r,z,[]⟩

def x86Program : List Op :=
  [.read 0 7 0, .xorAt 0 6 0,
   .read 1 7 8, .xorAt 1 6 8, .bor 0 0 1 true,
   .read 1 7 16, .xorAt 1 6 16, .bor 0 0 1 true,
   .read 1 7 24, .xorAt 1 6 24, .bor 0 0 1 true,
   .testZero 0 false, .set 2 true true,
   .testZero 2 true, .set 0 false true]

def armProgram : List Op :=
  [.pair 8 9 0 0, .pair 10 11 1 0,
   .eor 8 8 10, .eor 9 9 11, .bor 8 8 9 false,
   .pair 9 10 0 16, .pair 11 12 1 16,
   .eor 9 9 11, .eor 10 10 12, .bor 9 9 10 false, .bor 8 8 9 false,
   .testZero 8 false, .set 13 true false,
   .testZero 13 false, .set 0 false false]

def x86Reads (p q : Word) : List Word :=
  [p,q,addr p 8,addr q 8,addr p 16,addr q 16,addr p 24,addr q 24]

def armReads (p q : Word) : List Word :=
  [p,addr p 8,q,addr q 8,addr p 16,addr p 24,addr q 16,addr q 24]

theorem zero_addr (p : Word) : addr p 0 = p := by simp [addr]

def diff (m : Mem) (p q : Word) (k : Nat) : Word :=
  load m (addr p k) ^^^ load m (addr q k)

theorem compare_x86 (m : Mem) (p q : Word) :
    (((diff m p q 0 ||| diff m p q 8) ||| diff m p q 16) ||| diff m p q 24 == 0#64) =
      decide (region m p 32 = region m q 32) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,BitVec.or_eq_zero_iff,diff,BitVec.xor_eq_zero_iff,zero_addr,
    decide_eq_true_eq,and_assoc]
  exact equal_words m p q

theorem compare_arm (m : Mem) (p q : Word) :
    ((diff m p q 0 ||| diff m p q 8) ||| (diff m p q 16 ||| diff m p q 24) == 0#64) =
      decide (region m p 32 = region m q 32) := by
  rw [← BitVec.or_assoc]
  exact compare_x86 m p q

theorem flag8_nonzero (b : Bool) : (!(flag8 b == 0#8)) = b := by cases b <;> rfl

theorem flag64_nonzero (b : Bool) : (!(flag64 b == 0#64)) = b := by cases b <;> rfl

theorem x86_result (m : Mem) (r : Regs) (z : Bool) :
    let s := runOps m x86Program (start r z)
    (s.r 0).setWidth 8 = flag8 (decide (region m (r 7) 32 = region m (r 6) 32)) ∧
    s.reads = x86Reads (r 7) (r 6) := by
  dsimp only
  rw [← compare_x86]
  simp [x86Program,runOps,execute,start,put,write8_low,flag8_nonzero,diff,x86Reads,zero_addr]

theorem arm_result (m : Mem) (r : Regs) (z : Bool) :
    let s := runOps m armProgram (start r z)
    s.r 0 = flag64 (decide (region m (r 0) 32 = region m (r 1) 32)) ∧
    s.reads = armReads (r 0) (r 1) := by
  dsimp only
  rw [← compare_arm]
  simp [armProgram,runOps,execute,start,put,flag64_nonzero,diff,armReads,zero_addr]

end Blincs.Equality
#print axioms Blincs.Equality.region_length
#print axioms Blincs.Equality.load_exact
#print axioms Blincs.Equality.region_split
#print axioms Blincs.Equality.equal_words
#print axioms Blincs.Equality.write8_low
#print axioms Blincs.Equality.zero_addr
#print axioms Blincs.Equality.compare_x86
#print axioms Blincs.Equality.compare_arm
#print axioms Blincs.Equality.flag8_nonzero
#print axioms Blincs.Equality.flag64_nonzero
#print axioms Blincs.Equality.x86_result
#print axioms Blincs.Equality.arm_result
