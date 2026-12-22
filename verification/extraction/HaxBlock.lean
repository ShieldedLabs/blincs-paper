import HaxScans
import HaxIndex
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2Prob Sample

def nodeOf (x : ShortBlock) : Node :=
  ⟨x.val.map (fun b => b.val.toUInt8), by rw [List.length_map,x.property];simp⟩

def atByte (x : ShortBlock) (n : Nat) : U8 := x.val[n]?.getD 0#u8

theorem atByte_ok (x : ShortBlock) (i : Usize) (hi : i.val < 16) :
    Array.index_usize x i = ok (atByte x i.val) := by
  have h : i.val < x.val.length := by rw [x.property];simpa
  simp only [Array.index_usize,Array.getElem?_Usize_eq,atByte,List.getElem?_eq_getElem h]
  rfl

def halfBlock (x : ShortBlock) (i : Nat) : Std.Array U8 8#usize :=
  Array.make 8#usize [atByte x i,atByte x (i+1),atByte x (i+2),atByte x (i+3),
    atByte x (i+4),atByte x (i+5),atByte x (i+6),atByte x (i+7)]

def little64 (x : ShortBlock) (i : Nat) := Aeneas.Std.core.num.U64.from_le_bytes (halfBlock x i)

theorem beginWords_ok (x : ShortBlock) (k : U64 → U64 → RustM Masks) :
    beginWords x k = k (little64 x 0) (little64 x 8) := by
  simp only [beginWords,bind_ok,core.num.U64.from_le_bytes,
    rust_primitives.arithmetic.from_le_bytes_u64,
    atByte_ok x 0#usize (by simp),
    atByte_ok x 1#usize (by simp),
    atByte_ok x 2#usize (by simp),
    atByte_ok x 3#usize (by simp),
    atByte_ok x 4#usize (by simp),
    atByte_ok x 5#usize (by simp),
    atByte_ok x 6#usize (by simp),
    atByte_ok x 7#usize (by simp),
    atByte_ok x 8#usize (by simp),
    atByte_ok x 9#usize (by simp),
    atByte_ok x 10#usize (by simp),
    atByte_ok x 11#usize (by simp),
    atByte_ok x 12#usize (by simp),
    atByte_ok x 13#usize (by simp),
    atByte_ok x 14#usize (by simp),
    atByte_ok x 15#usize (by simp)]
  simp only [show (0#usize).val=0 by simp,
    show (1#usize).val=1 by simp,
    show (2#usize).val=2 by simp,
    show (3#usize).val=3 by simp,
    show (4#usize).val=4 by simp,
    show (5#usize).val=5 by simp,
    show (6#usize).val=6 by simp,
    show (7#usize).val=7 by simp,
    show (8#usize).val=8 by simp,
    show (9#usize).val=9 by simp,
    show (10#usize).val=10 by simp,
    show (11#usize).val=11 by simp,
    show (12#usize).val=12 by simp,
    show (13#usize).val=13 by simp,
    show (14#usize).val=14 by simp,
    show (15#usize).val=15 by simp]
  rfl

def fromOctets (xs : List U8) := bytesToNatLE (xs.map (fun b => b.val.toUInt8))

theorem fromOctets_ok (xs : List U8) :
    (BitVec.fromLEBytes (xs.map U8.bv)).toNat = fromOctets xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons,step_le,ih]
    have v : a.val.toUInt8.toNat = a.val := Nat.mod_eq_of_lt a.bv.isLt
    simp only [fromOctets,List.map_cons,bytesToNatLE,v]
    rfl

theorem fromOctets_join (xs ys : List U8) :
    fromOctets (xs ++ ys) = fromOctets xs + 256^xs.length * fromOctets ys := by
  unfold fromOctets
  induction xs with
  | nil => simp [bytesToNatLE]
  | cons a xs ih =>
    rw [List.cons_append,List.map_cons,bytesToNatLE,ih,List.map_cons,bytesToNatLE,
      List.length_cons,Nat.pow_succ,Nat.mul_add,Nat.add_assoc,Nat.mul_comm _ 256,Nat.mul_assoc]

theorem half_ok (x : ShortBlock) (i : Nat) :
    (little64 x i).val = fromOctets (halfBlock x i).val := by
  change (little64 x i).bv.toNat = _
  unfold little64 Aeneas.Std.core.num.U64.from_le_bytes
  rw [BitVec.toNat_cast,fromOctets_ok]

theorem block_eq (x : ShortBlock) :
    x.val = (halfBlock x 0).val ++ (halfBlock x 8).val := by
  have part : x.val = List.ofFn (fun i : Fin 16 => atByte x i.val) := by
    apply List.ext_getElem
    · rw [x.property,List.length_ofFn];simp
    intro i h1 h2
    rw [List.getElem_ofFn]
    simp only [atByte,List.getElem?_eq_getElem h1,Option.getD_some]
  rw [part]
  simp only [List.ofFn_succ,List.ofFn_zero,Fin.val_zero,Fin.val_succ]
  rfl

theorem split_le (x : ShortBlock) :
    little64 x 0 = un64 (bytes16ToNat (nodeOf x)) ∧
    little64 x 8 = un64 (bytes16ToNat (nodeOf x)/2^64) := by
  have e : bytes16ToNat (nodeOf x) =
      (little64 x 0).val + 2^64 * (little64 x 8).val := by
    change fromOctets x.val = _
    rw [block_eq,fromOctets_join,half_ok,half_ok]
    rw [show (halfBlock x 0).val.length = 8 by rw [(halfBlock x 0).property];simp,
      show (256:Nat)^8 = 2^64 by decide]
  have h : (little64 x 0).val < 2^64 := (little64 x 0).bv.isLt
  rw [e]
  constructor
  · apply UScalar.eq_of_val_eq
    change _ = (_ + _)%2^64
    omega
  · apply num_same
    omega

end Blincs.Direct
#print axioms Blincs.Direct.atByte_ok
#print axioms Blincs.Direct.beginWords_ok
#print axioms Blincs.Direct.fromOctets_ok
#print axioms Blincs.Direct.fromOctets_join
#print axioms Blincs.Direct.half_ok
#print axioms Blincs.Direct.block_eq
#print axioms Blincs.Direct.split_le
