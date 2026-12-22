import HaxField
import HaxFors
import HaxKeyInputs
import HaxIdBytes
import HaxRangeUse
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
open blincs.few_time

/-- One of the sixteen signed FORS trees. The index is the exact
    16-bit word used by the Rust iterator. -/
structure FSign where
  sk : SecretKey
  p : Seed
  j : U32
  hj : j.val < 2^30
  i : Fin 16
  idx : U16
  bound : idx.val < 2048

def FSign.t (u : FSign) := un8 u.i.val
def FSign.target (u : FSign) := us u.idx.val
def FSign.start (u : FSign) := 2+u.i.val*12
def FSign.base (u : FSign) := us (u.start*16)
def FSign.raw (u : FSign) := suite.prfFors (bytesOf u.sk.sk_seed) u.j.val u.i
def FSign.leaf (u : FSign) (k : Nat) :=
  suite.forsLeaf u.p u.j.val u.i.val k (u.raw k)
def FSign.hash (u : FSign) := suite.forsNode u.p u.j.val u.i.val
def FSign.root (u : FSign) := merkleBuild u.hash u.leaf 11 0
def FSign.path (u : FSign) := merkleAuth u.hash u.leaf 11 u.idx.val
def FSign.opening (u : FSign) := shortOf (u.raw u.idx.val)
def FSign.piece (u : FSign) : ForsPiece :=
  ⟨u.idx,u.bound,u.opening,u.path.map shortOf,by
    rw [List.length_map,FSign.path,merkleAuth,merkleAuthFrom_length]⟩

theorem sign_tree (u : FSign) : u.t.val = u.i.val :=
  num_val _ _ (show u.i.val < 256 by omega)
theorem sign_target (u : FSign) : u.target.val = u.idx.val :=
  usval _ (by have := u.bound;omega)
theorem sign_span (u : FSign) : 2 ≤ u.start ∧ u.start+12 ≤ 194 := by
  unfold FSign.start;omega
theorem sign_base (u : FSign) : u.base.val = u.start*16 :=
  usval _ (by have := sign_span u;omega)

def FSign.addr (u : FSign) := forsAddress u.j u.t
def FSign.stack (u : FSign) (i : Nat) := built u.p u.addr 11#usize u.leaf i

theorem sign_contract (u : FSign) : ParentContract u.p u.addr u.hash 11 := by
  have h := fors_contract u.p u.j u.t u.hj (by rw [sign_tree];exact u.i.isLt)
  rw [sign_tree] at h
  exact h

theorem sign_root (u : FSign) : (u.stack 2048).state.root = shortOf u.root := by
  have e := built_root (H:=11#usize) u.p u.addr u.hash (sign_contract u) (by decide) u.leaf
  change nodeOf (u.stack 2048).state.root = u.root at e
  rw [← e,short_inverse]

theorem sign_auth (u : FSign) (h : Nat) (hh : h < 11) :
    valuesAt h (siblingOf u.idx.val h) (u.stack 2048).events =
      [merkleBuild u.hash u.leaf h (siblingOf u.idx.val h)] :=
  complete_once (H:=11#usize) u.p u.addr u.hash (sign_contract u) (by decide) u.leaf h _
    (Nat.le_of_lt hh) (sibling_bound 11 _ _ u.bound hh)

theorem fors_height : blincs_verify.__internal.FORS_A = 11#usize := by
  rw [blincs_verify.__internal.FORS_A,blincs_verify.FORS_A]
theorem fors_offset : blincs_verify.__internal.WIRE_FORS_OFF = 32#usize := by
  rw [blincs_verify.__internal.WIRE_FORS_OFF,blincs_verify.WIRE_FORS_OFF]

end Blincs.Direct
#print axioms Blincs.Direct.sign_tree
#print axioms Blincs.Direct.sign_target
#print axioms Blincs.Direct.sign_span
#print axioms Blincs.Direct.sign_base
#print axioms Blincs.Direct.sign_contract
#print axioms Blincs.Direct.sign_root
#print axioms Blincs.Direct.sign_auth
#print axioms Blincs.Direct.fors_height
#print axioms Blincs.Direct.fors_offset
