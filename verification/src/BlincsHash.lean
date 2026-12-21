import SlincsV2Wire

/- Executable reference for the two hash parameters of Capped.packed.
   Only the low half of a compression output is ever consumed. -/
namespace Blincs
open SlincsV2EndToEnd SlincsV2Prob.Sample

abbrev Words := Array UInt32

@[inline] def rotate (w k : UInt32) : UInt32 :=
  (w >>> k) ||| (w <<< (32 - k))

structure Lane where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32
  deriving DecidableEq, Inhabited

@[inline] def mix (v : Lane) (x y : UInt32) : Lane :=
  let a := v.a + v.b + x
  let d := rotate (v.d ^^^ a) 16
  let c := v.c + d
  let b := rotate (v.b ^^^ c) 12
  let a := a + b + y
  let d := rotate (d ^^^ a) 8
  let c := c + d
  let b := rotate (b ^^^ c) 7
  ⟨a,b,c,d⟩

@[inline] def g (v : Words) (a b c d : Nat) (x y : UInt32) : Words :=
  let w := mix ⟨v[a]!,v[b]!,v[c]!,v[d]!⟩ x y
  (((v.set! a w.a).set! b w.b).set! c w.c).set! d w.d

def round (s m : Words) : Words :=
  let s := g s 0 4  8 12 m[0]!  m[1]!
  let s := g s 1 5  9 13 m[2]!  m[3]!
  let s := g s 2 6 10 14 m[4]!  m[5]!
  let s := g s 3 7 11 15 m[6]!  m[7]!
  let s := g s 0 5 10 15 m[8]!  m[9]!
  let s := g s 1 6 11 12 m[10]! m[11]!
  let s := g s 2 7  8 13 m[12]! m[13]!
  g s 3 4 9 14 m[14]! m[15]!

def permute (m : Words) : Words :=
  #[2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8].map fun i => m[i]!

def load32 (b : Array UInt8) (i : Nat) : UInt32 :=
  (b[i]?.getD 0).toUInt32 |||
  ((b[i+1]?.getD 0).toUInt32 <<< 8) ||| ((b[i+2]?.getD 0).toUInt32 <<< 16) |||
  ((b[i+3]?.getD 0).toUInt32 <<< 24)

def words (n : Nat) (bs : List UInt8) : Words :=
  let a := bs.toArray
  (Array.range n).map (fun i => load32 a (4*i))

def store32 (x : UInt32) : List UInt8 :=
  [x.toUInt8, (x >>> 8).toUInt8, (x >>> 16).toUInt8, (x >>> 24).toUInt8]

def output (w : Words) : Seed :=
  ⟨store32 w[0]! ++ store32 w[1]! ++ store32 w[2]! ++ store32 w[3]! ++
   store32 w[4]! ++ store32 w[5]! ++ store32 w[6]! ++ store32 w[7]!, by simp [store32]⟩

def compress (cv m : Words) (t len : Nat) (flags : UInt32) : Words := Id.run do
  let mut v := cv ++ #[0x6A09E667,0xBB67AE85,0x3C6EF372,0xA54FF53A,
    t.toUInt32,(t >>> 32).toUInt32,len.toUInt32,flags]
  let mut schedule := m
  for _ in [:7] do
    v := round v schedule
    schedule := permute schedule
  return (Array.range 8).map fun i => v[i]! ^^^ v[i+8]!

def short (k : Seed) (b : List UInt8) (t : Nat) : Seed :=
  output (compress (words 8 k.val) (words 16 b) t b.length 27)

def chunk (key : Words) (b : List UInt8) (idx : Nat) (rootFlag : UInt32) : Words := Id.run do
  let n := max 1 ((b.length + 63) / 64)
  let mut cv := key
  let mut rest := b
  for i in [:n] do
    let block := rest.take 64
    let flags := 16 + (if i = 0 then 1 else 0) + (if i+1 = n then 2 + rootFlag else 0)
    cv := compress cv (words 16 block) idx block.length flags
    rest := rest.drop 64
  return cv

-- Split at the largest power of two chunks strictly below the chunk count.
def subtree (key : Words) (b : List UInt8) (idx : Nat) (rootFlag : UInt32) : Words :=
  if h : b.length ≤ 1024 then chunk key b idx rootFlag
  else
    let k := (b.length-1) / 1024
    let n := 2 ^ k.log2
    let left := subtree key (b.take (1024*n)) idx 0
    let right := subtree key (b.drop (1024*n)) (idx+n) 0
    compress key (left ++ right) 0 64 (20 + rootFlag)
termination_by b.length
decreasing_by
  · have := Nat.log2_self_le (n := (b.length-1)/1024) (by omega)
    simp only [List.length_take]; omega
  · have hp : 0 < 2 ^ ((b.length-1) / 1024).log2 := Nat.pow_pos (by decide)
    rw [List.length_drop]; omega

def digest (k : Seed) (b : List UInt8) : Seed :=
  output (subtree (words 8 k.val) b 0 8)

def suite := SlincsV2Prob.Capped.packed short digest
end Blincs
