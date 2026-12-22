import BlincsEquality

/- The decoders recognize only the instruction forms used by the comparison
   symbols. ModRM memory operands use RSI/RDI without a displacement or with
   a nonnegative disp8. On Arm, LDP uses scaled nonnegative offsets.
   The return marker must end the symbol exactly. -/
namespace Blincs.Equality
open Machine Codegen

def memoryAt (op m : Nat) (bs : List Nat) : Option (Op × List Nat) := do
  let d := m/8%8
  let a := m%8
  if a ≠ 7 ∧ a ≠ 6 then none else
  let loadOp := if op = 0x8b then Op.read d a else Op.xorAt d a
  if m < 64 then some (loadOp 0,bs)
  else if m < 128 then
    match bs with
    | k::rest => if k < 128 then some (loadOp k,rest) else none
    | [] => none
  else none

def test (m : Nat) (byte : Bool) (bs : List Nat) : Option (Op × List Nat) :=
  let r := m%8
  if 192 ≤ m ∧ m/8%8 = r ∧ (byte → r < 4) then some (.testZero r byte,bs) else none

def takeX : List Nat → Option (Op × List Nat)
  | 0x48::0x8b::m::bs => memoryAt 0x8b m bs
  | 0x48::0x33::m::bs => memoryAt 0x33 m bs
  | 0x48::0x09::m::bs =>
    if 192 ≤ m then some (.bor (m%8) (m%8) (m/8%8) true,bs) else none
  | 0x48::0x85::m::bs => test m false bs
  | 0x84::m::bs => test m true bs
  | 0x0f::cc::m::bs =>
    if (cc = 0x94 ∨ cc = 0x95) ∧ 192 ≤ m ∧ m < 196 then some (.set (m%8) (cc == 0x94) true,bs)
    else none
  | _ => none

def armInst (w : Nat) : Option Op :=
  let d := w%32
  let a := w/32%32
  let b := w/65536%32
  let t := w/1024%32
  if w/2^21 = 0xa9400000/2^21 ∧ d ≠ t ∧ d < 31 ∧ t < 31 ∧ a < 31 then
    some (.pair d t a (w/32768%128*8))
  else if w/2^21 = 0xca000000/2^21 ∧ w/1024%64 = 0 ∧ d < 31 ∧ a < 31 ∧ b < 31 then
    some (.eor d a b)
  else if w/2^21 = 0xaa000000/2^21 ∧ w/1024%64 = 0 ∧ d < 31 ∧ a < 31 ∧ b < 31 then
    some (.bor d a b false)
  else if w/1024 = 0xf1000000/1024 ∧ d = 31 ∧ a < 31 then
    some (.testZero a false)
  else if w/32 = 0x9a9f17e0/32 ∧ d < 31 then some (.set d true false)
  else if w/32 = 0x1a9f07e0/32 ∧ d < 31 then some (.set d false false)
  else none

def takeA : List Nat → Option (Op × List Nat)
  | a::b::c::d::bs => (armInst (le [a,b,c,d])).map (·,bs)
  | _ => none

def loopDecode (next : List Nat → Option (Op × List Nat)) (ret : List Nat) :
    Nat → List Nat → Option (List Op)
  | 0,_ => none
  | n+1,bs =>
    if bs = ret then some []
    else do
      let (i,tail) ← next bs
      let ops ← loopDecode next ret n tail
      return i::ops

def decodeEq (isa : Isa) (bs : List Nat) : Option (List Op) :=
  if bs.all (· < 256) then
    match isa with
    | .x86 => loopDecode takeX [0xc3] bs.length bs
    | .arm => loopDecode takeA [0xc0,0x03,0x5f,0xd6] bs.length bs
  else none

def observe (isa : Isa) (bs : List Nat) (m : Mem) (r : Regs) (z : Bool) :
    Option (BitVec 8 × List Word) :=
  (decodeEq isa bs).map fun p =>
    let s := runOps m p (start r z)
    ((s.r 0).setWidth 8,s.reads)

theorem decoded_x (bs : List Nat) (h : decodeEq .x86 bs = some x86Program)
    (m : Mem) (r : Regs) (z : Bool) :
    observe .x86 bs m r z =
      some (flag8 (decide (region m (r 7) 32 = region m (r 6) 32)),x86Reads (r 7) (r 6)) := by
  simp only [observe,h,Option.map_some,(x86_result m r z).1,(x86_result m r z).2]

theorem decoded_a (bs : List Nat) (h : decodeEq .arm bs = some armProgram)
    (m : Mem) (r : Regs) (z : Bool) :
    observe .arm bs m r z =
      some (flag8 (decide (region m (r 0) 32 = region m (r 1) 32)),armReads (r 0) (r 1)) := by
  have low (b : Bool) : (flag64 b).setWidth 8 = flag8 b := by cases b <;> rfl
  simp only [observe,h,Option.map_some,(arm_result m r z).1,(arm_result m r z).2,low]

end Blincs.Equality
#print axioms Blincs.Equality.decoded_x
#print axioms Blincs.Equality.decoded_a
