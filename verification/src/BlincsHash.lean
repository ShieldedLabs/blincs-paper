import BlincsFast
import Blake3
import BlincsPad

/- Use the same C2SP definitions as the pinned Servil assembly harness.
   A keyed root block at offset 64*t is sufficient for every structured
   call. The raw message hash takes block zero of the keyed tree. -/
namespace Blincs
open SlincsV2Prob Sample Capped

def bytes (b : List UInt8) : ByteArray := ⟨b.toArray⟩

theorem size_words (ws : List UInt32) : (Blake3.bytesLE ws).size = ws.length * 4 := by
  change ((ws.flatMap _).toArray).size = _
  rw [List.size_toArray]
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.flatMap_cons,List.length_append,ih,List.length_cons,List.length_nil,Nat.succ_mul]
    omega

def folded (v : Vector UInt32 16) : Seed :=
  ⟨((Blake3.bytesLE v.toList).extract 0 32).data.toList, by
    rw [Array.length_toList, ByteArray.size_data, ByteArray.size_extract, size_words, Vector.length_toList]
    decide⟩

def root (k : Seed) (b : List UInt8) : Blake3.Node :=
  let input := bytes b
  let key := Blake3.wordsLE (bytes k.val) 0 8
  let count := max 1 ((input.size + 1023) / 1024)
  let chunks := (Array.range count).map fun i =>
    Blake3.chunkNode key Blake3.KEYED_HASH (input.extract (1024 * i) (1024 * (i+1))) i
  Blake3.tree key Blake3.KEYED_HASH chunks

def block (v : Blake3.Node) (t : UInt64) : Seed :=
  folded (Blake3.BLAKE3_COMPRESS v.h v.m t v.len (v.flags ||| Blake3.ROOT))

def short (k : Seed) (b : List UInt8) (t : Nat) : Seed :=
  block (root k b) t.toUInt64

def digest (k : Seed) (b : List UInt8) : Seed := short k b 0

theorem output_zero (f : Nat → Vector UInt32 16) :
    (folded (f 0)).val =
    ((Blake3.bytesLE ((List.range ((32+63)/64)).map (fun i => (f i).toList)).flatten).extract 0 32).data.toList := by
  unfold folded
  simp only [show (32+63)/64 = 1 by decide, List.range_one, List.map_cons, List.map_nil,
    List.flatten_cons, List.flatten_nil, List.append_nil]

theorem block_zero (r : Blake3.Node) :
    (block r (Nat.toUInt64 0)).val = (Blake3.output r 32).data.toList :=
  output_zero (fun i => Blake3.BLAKE3_COMPRESS r.h r.m i.toUInt64 r.len (r.flags ||| Blake3.ROOT))

theorem digest_eq (k : Seed) (b : List UInt8) :
    (digest k b).val = (Blake3.keyed_hash (bytes k.val) (bytes b) 32).data.toList := by
  exact block_zero (root k b)

theorem seek_exact (t : Nat) (h : t < 2^58) :
    (64*t).toUInt64.toNat / 64 = t ∧ (64*t).toUInt64.toNat % 64 = 0 ∧ t.toUInt64.toNat = t := by
  simp only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show 64*t < 2^64 by omega),
    Nat.mod_eq_of_lt (show t < 2^64 by omega)]
  simp

def suite := packed short digest
def fastSuite := Fast.replace suite Fast.digits Fast.digits_ok
@[csimp] theorem fast_eq : suite = fastSuite := (Fast.replace_ok ..).symm

end Blincs
#print axioms Blincs.size_words
#print axioms Blincs.output_zero
#print axioms Blincs.block_zero
#print axioms Blincs.digest_eq
#print axioms Blincs.seek_exact
#print axioms Blincs.fast_eq
