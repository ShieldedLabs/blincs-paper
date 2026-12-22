import BlincsMachine
/- Bounded decoders for the exact instruction forms in the isolated counter
   objects. The final return is a terminator. Any trailing bytes or unsupported
   forms fail the decode. Inputs are little-endian octets. -/
namespace Blincs.Machine
open Codegen
deriving instance DecidableEq, Repr for Inst

def modRM (b : Nat) (k : Nat → Nat → Inst) : Option Inst :=
  if b ≥ 192 then some (k ((b/8)%8) (b%8)) else none

def movzx (b extra w : Nat) (rex : Bool) : Option Inst :=
  if w = 8 ∧ !rex ∧ b%8 ≥ 4 then none
  else modRM b (fun d s => .copyLow d (extra+s) w)

def le : List Nat → Nat
  | [] => 0
  | b::bs => b + 256 * le bs

def shl (b k : Nat) (wide : Bool) : Option Inst :=
  if b/8 = 28 then
    if wide then some (.shl (b%8) (b%8) (k%64))
    else some (.shl32 (b%8) (b%8) (k%32))
  else none

def takeX86 : List Nat → Option (Inst × List Nat)
  | 0x89::m::bs => (modRM m (fun r d => .copyLow d r 32)).map (·,bs)
  | 0x0f::0xb6::m::bs => (movzx m 0 8 false).map (·,bs)
  | 0x0f::0xb7::m::bs => (movzx m 0 16 false).map (·,bs)
  | 0x40::0x0f::0xb6::m::bs => (movzx m 0 8 true).map (·,bs)
  | 0x41::0x0f::0xb6::m::bs => (movzx m 8 8 true).map (·,bs)
  | 0x48::0x09::m::bs => (modRM m (fun s d => .bor d d s)).map (·,bs)
  | 0x48::0xc1::m::k::bs => (shl m k true).map (·,bs)
  | 0xc1::m::k::bs => (shl m k false).map (·,bs)
  | 0x48::0xb8::a::b::c::d::e::f::g::h::tail =>
    some (.literal 0 (BitVec.ofNat 64 (le [a,b,c,d,e,f,g,h])),tail)
  | _ => none

def armOp (w : Nat) : Option Inst :=
  let d := w%32
  let a := w/32%32
  let b := w/65536%32
  let k := w/1024%64
  let rot := w/65536%64
  let hi := (w/1024)*1024
  if d = 31 then none
  else if w/2^21 = 0xd2e00000/2^21 then
    some (.literal d (BitVec.ofNat 64 ((w/32%65536)*2^48)))
  else if w/2^21 = 0x2a000000/2^21 ∧ a = 31 ∧ k = 0 ∧ b < 31 then
    some (.copyLow d b 32)
  else if a = 31 then none
  else if hi = 0x12001c00 ∨ hi = 0x92401c00 then some (.masked d a 255)
  else if hi = 0x92403c00 then some (.masked d a 65535)
  else if w/2^21 = 0xaa000000/2^21 ∧ b < 31 then
    if k = 0 then some (.bor d a b) else some (.borShift d a b k)
  else if w/2^22 = 0xd3400000/2^22 ∧ k < rot then
    if k+1 = rot then some (.shl d a (64-rot)) else some (.insertZero d a (64-rot) (k+1))
  else if w/2^22 = 0xb2400000/2^22 ∧ k < 63 ∧ k < rot then
    some (.borLit d a (BitVec.ofNat 64 ((2^(k+1)-1)*2^(64-rot))))
  else none

def takeArm : List Nat → Option (Inst × List Nat)
  | a::b::c::d::bs => (armOp (le [a,b,c,d])).map (·,bs)
  | _ => none

inductive Isa where | x86 | arm

def decodeAux (next : List Nat → Option (Inst × List Nat)) (ret : List Nat) :
    Nat → List Nat → Option (List Inst)
  | 0,_ => none
  | fuel+1,bs =>
    if bs = ret then some []
    else do
      let (i,tail) ← next bs
      let r ← decodeAux next ret fuel tail
      return i::r

def decode (isa : Isa) (bs : List Nat) : Option (List Inst) :=
  if bs.all (· < 256) then
    match isa with
    | .x86 => decodeAux takeX86 [0xc3] bs.length bs
    | .arm => decodeAux takeArm [0xc0,0x03,0x5f,0xd6] bs.length bs
  else none

def value (isa : Isa) (bs : List Nat) (s : Regs) : Option Word :=
  (decode isa bs).map fun p => run p s 0

theorem from_bytes (isa : Isa) (bs : List Nat) (s : Regs) (code : List Inst)
    (rho : Nat → Word) (e : Expr) (hd : decode isa bs = some code)
    (hr : run code s 0 = eval rho e) :
    value isa bs s = some (eval rho e) ∧
    execute rho (lower e) [] = (value isa bs s).map (fun w => [w]) := by
  simp only [value,hd,Option.map_some,hr,result,and_self]

end Blincs.Machine
#print axioms Blincs.Machine.from_bytes
