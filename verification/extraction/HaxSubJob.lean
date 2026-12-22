import HaxSubAuth
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open BlincsViews blake3_servil_core throughput
open ControlFlow


variable {S E : Type}
open blincs.compact BlincsNodes blincs.one_time
variable {H : Usize}

/-- All input bounds needed by the compact subtree, including trees
    with a nonzero starting leaf in the top layer. -/
structure SubJob (H : Usize) where
  sk : SecretKey
  p : Seed
  l : U8
  t : U32
  base : Usize
  target : Usize
  d : ShortBlock
  hl : l.val < 3
  ht : t.val < 2^22
  pos : 0 < H.val
  bound : H.val ≤ 14
  room : base.val + 2^H.val ≤ 2^14
  idx : target.val < 2^H.val

def SubJob.a (u : SubJob H) := htAddress u.l u.t u.base.val
def SubJob.f (u : SubJob H) := subHash u.p u.l u.t u.base.val
def SubJob.leaf (u : SubJob H) (i : Nat) :=
  wotsPkDigitOblivious suite u.p (suite.prfWots (bytesOf u.sk.sk_seed)) ⟨u.l.val,u.hl⟩
    u.t.val (u.base.val+i)
def SubJob.atLeaf (u : SubJob H) (i : Nat) (hi : i < 2^H.val) : WotsAt :=
  ⟨u.l,u.t,num .U16 (u.base.val+i),u.hl,u.ht,by
    have := u.room
    rw [num_val .U16 (u.base.val+i) (show u.base.val+i < 65536 by omega)];omega⟩
def SubJob.capture (u : SubJob H) : Capture :=
  ⟨u.atLeaf u.target.val u.idx,u.sk,u.p,nodeOf u.d⟩

theorem sub_leaf (u : SubJob H) (i : Nat) (hi : i < 2^H.val) :
    (u.atLeaf i hi).pk u.sk u.p = u.leaf i := by
  have := u.room
  simp only [SubJob.atLeaf,SubJob.leaf,WotsAt.pk,WotsAt.layer,
    num_val .U16 (u.base.val+i) (show u.base.val+i < 65536 by omega)]

theorem sub_contract (u : SubJob H) : ParentContract u.p u.a u.f H.val :=
  subtree_contract u.p u.l u.t u.base.val H.val (Nat.lt_trans u.hl (by decide)) u.ht u.bound u.room

theorem capture_len (c : Capture) : c.wire.length = 1024 := by
  rw [Capture.wire,wire16_len,List.length_ofFn]

def SubJob.signed (u : SubJob H) : Slice U8 :=
  Slice.from u.capture.wire (by rw [capture_len];have := space;omega)

theorem sub_capture (u : SubJob H) (buf : Slice U8) (len : buf.val.length = 1024) :
    wots_sign_capture_single u.sk (engineFor u.p) u.l u.t
      (num .U16 (u.base.val+u.target.val)) u.d buf =
        ok (shortOf (u.leaf u.target.val),u.signed) := by
  obtain ⟨w,run,eq⟩ := wots_sign_capture_single_correct (u.atLeaf _ u.idx) u.sk u.p u.d buf len
  have e : w = u.signed := by
    apply Slice.ext
    rw [SubJob.signed,Slice.from_val]
    exact eq
  rw [sub_leaf,e] at run
  exact run

theorem sub_public (u : SubJob H) (i : Nat) (hi : i < 2^H.val) :
    wots_pk_single_core u.sk (engineFor u.p) u.l u.t (num .U16 (u.base.val+i)) =
      ok (shortOf (u.leaf i)) := by
  rw [← sub_leaf u i hi]
  exact wots_pk_single_core_correct (u.atLeaf i hi) u.sk u.p

end Blincs.Direct
#print axioms Blincs.Direct.sub_leaf
#print axioms Blincs.Direct.sub_contract
#print axioms Blincs.Direct.capture_len
#print axioms Blincs.Direct.sub_capture
#print axioms Blincs.Direct.sub_public
