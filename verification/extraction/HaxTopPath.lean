import HaxTopDef
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd
open BlincsViews blake3_servil_core throughput
open ControlFlow


variable {S E : Type}
variable {U M : Type}
open Capped

def nodeReads (xs : List ShortBlock) : List (List U8) := xs.map fun x => x.val

theorem requests_nodes (f : InputReader S E) (s u : S) (xs : List ShortBlock)
    (read : Requests f s (nodeReads xs) (.ok u)) : Reads16 f s xs u := by
  induction xs generalizing s with
  | nil => cases read; exact .stop _
  | cons x xs ih =>
    cases read with
    | more first rest => exact .more (supplies_node first) (ih _ rest)

theorem requests_failed (f : InputReader S E) (s u : S) (e : E) (xs : List ShortBlock)
    (read : Requests f s (nodeReads xs) (.error (e,u))) :
    ∃ t ys, Reads16 f s ys t ∧ ys.length < xs.length ∧ Fails16 f t e u := by
  induction xs generalizing s with
  | nil => cases read
  | cons x xs ih =>
    cases read with
    | fault err => exact ⟨s,[],.stop s,by simp,faults_node err⟩
    | more first rest =>
      obtain ⟨t,ys,h,n,z⟩ := ih _ rest
      exact ⟨t,x::ys,.more (supplies_node first) h,by simp [n],z⟩

theorem requests_path (M : Type) (f : InputReader S E) (p : Seed) (a : WotsAt)
    (height : Usize) (hh : height.val ≤ 14) (cur : ShortBlock)
    (xs : List ShortBlock) (len : xs.length = height.val)
    (s : S) (res : Except (E × S) S) (read : Requests f s (nodeReads xs) res) :
    let y := merkleEval (suite.htNode p a.l.val a.t.val) 0 a.b.val (nodeOf cur) (xs.map nodeOf)
    stream_ht_path M f (keyed p) a.l a.t a.b height cur s =
      ok (streamOutcome M (shortOf y) res) := by
  have hl : a.l.val < 4 := lt_trans a.hl (by decide)
  cases res with
  | ok u =>
    obtain ⟨out,z,val⟩ := stream_ht_path_correct M f p a.l a.t a.b height cur
      (requests_nodes f s u xs read) len hl a.ht a.hb hh
    simp only [streamOutcome,z,← val,short_inverse]
  | error q =>
    rcases q with ⟨e,u⟩
    obtain ⟨t,ys,h,n,z⟩ := requests_failed f s u e xs read
    exact stream_ht_path_failed M f p a.l a.t a.b height cur e h (by omega) z hl a.ht a.hb hh

end Blincs.Direct
#print axioms Blincs.Direct.requests_nodes
#print axioms Blincs.Direct.requests_failed
#print axioms Blincs.Direct.requests_path
