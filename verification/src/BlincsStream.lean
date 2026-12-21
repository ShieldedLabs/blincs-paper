import BlincsSelector

/- Functional model of crates/blincs-verify/src/lib.rs. Read effects are
   represented by a schedule and its concatenated transcript. This deliberately
   makes no space, lifetime, side channel, compiler or I/O claims. -/
namespace Blincs.Stream
open SlincsV2EndToEnd SlincsV2Prob Sample Capped

variable {N : Type}

def path (H : Nat → Nat → N → N → N) : Nat → Nat → N → List N → N
  | _, _, cur, [] => cur
  | h, i, cur, sib :: tail =>
    let (l,r) := if (i &&& 1) != 0 then (sib,cur) else (cur,sib)
    let j := i >>> 1
    path H (h+1) j (H (h+1) j l r) tail

theorem path_ok (H : Nat → Nat → N → N → N) (h i : Nat) (cur : N) (sibs : List N) :
    path H h i cur sibs = merkleEval H h i cur sibs := by
  induction sibs generalizing h i cur with
  | nil => rfl
  | cons s t ih =>
    rw [path,merkleEval]
    have hbit : i &&& 1 = i % 2 := Nat.and_two_pow_sub_one_eq_mod i 1
    rw [hbit, Nat.shiftRight_eq_div_pow]
    have : i % 2 = 0 ∨ i % 2 = 1 := by omega
    rcases this with e|e <;> simp [e,ih]

/-- One of the sixteen independent lanes, with the exact Rust activation test. -/
def lane (step : Nat → N → N) (v : Nat) (x : N) : N :=
  [0,1,2,3].foldl (fun cur s => if v ≥ 4 - s then step s cur else cur) x

theorem lane_ok (step : Nat → N → N) (v : Nat) (x : N) (hv : v ≤ 4) :
    lane step v x = chainIter step (4-v) v x := by
  have : v=0 ∨ v=1 ∨ v=2 ∨ v=3 ∨ v=4 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl <;> rfl

abbrev Quad (N : Type) := Nat → Nat → N → N → N → N → N

def mid (H : Quad N) (group : Fin 4) (xs : Fin 16 → N) : N :=
  let q (i : Fin 4) :=
    H 0 (group.val * 4 + i.val) (xs ⟨4*i.val,by omega⟩) (xs ⟨4*i.val+1,by omega⟩)
      (xs ⟨4*i.val+2,by omega⟩) (xs ⟨4*i.val+3,by omega⟩)
  H 1 group.val (q 0) (q 1) (q 2) (q 3)

def chunks (H : Quad N) (xs : Fin 64 → N) : N :=
  let g (i : Fin 4) := mid H i (fun j => xs ⟨16*i.val+j.val,by omega⟩)
  H 2 0 (g 0) (g 1) (g 2) (g 3)

set_option maxRecDepth 3000 in
theorem mid_ok (H : Quad N) (d : N) (xs : Fin 16 → N) :
    mid H 0 xs = quadFold16 H d (List.ofFn xs) := by rfl

set_option maxRecDepth 3000 in
set_option maxHeartbeats 2000000 in
theorem chunks_ok (H : Quad N) (d : N) (xs : Fin 64 → N) :
    chunks H xs = quadFold64 H d (List.ofFn xs) := by rfl

def fors (p : Seed) (j : Nat) (f : Fin 16 → Nat) (s : Sig128 Node Seed) : Node :=
  mid (suite.forsQuad p j) 0 fun i =>
    let first := suite.forsLeaf p j i.val (f i) (s.forsSk i)
    path (suite.forsNode p j i.val) 0 (f i) first (s.forsAuth i)

theorem fors_ok (p : Seed) (j : Nat) (f : Fin 16 → Nat) (s : Sig128 Node Seed) :
    fors p j f s = verifyForsPk suite p j f s := by
  unfold fors verifyForsPk
  simp only [path_ok,mid_ok _ suite.defNode]

def layer (p : Seed) (j : BitVec 32) (l : Fin 3) (m : Node) (s : Sig128 Node Seed) : Node :=
  let (tree,leaf) := Selector.coords j l
  let wpk := chunks (suite.wotsQuad p l.val tree leaf) fun c =>
    lane (suite.wotsStep p l.val tree leaf c.val) (verStepOf suite m c) (s.wotsSig l c)
  path (suite.htNode p l.val tree) 0 leaf wpk (s.htAuth l)

theorem layer_ok (p : Seed) (j : BitVec 32) (hj : j.toNat < 2^30) (l : Fin 3)
    (m : Node) (s : Sig128 Node Seed) :
    layer p j l m s = verifyHtLayer suite p j.toNat l m s := by
  unfold layer verifyHtLayer verifyWotsPk
  rw [(Selector.coords_ok j hj l).1]
  simp only [path_ok,chunks_ok _ suite.defNode,cutPointOf,lane_ok _ _ _ (verStepOf_le4 ..)]

def recover (p : Seed) (m : Msg) (s : Sig128 Node Seed) : Node :=
  let key := short p s.rand.val SlincsV2S1.tKMsg
  let x := short p (digest key m.val).val SlincsV2S1.tHMsgFin
  let (j,f) := Selector.parse x
  let w := BitVec.ofNat 32 j
  let v := fors p j f s
  let v := layer p w 0 v s
  let v := layer p w 1 v s
  layer p w 2 v s

theorem recover_ok (p : Seed) (m : Msg) (s : Sig128 Node Seed) :
    recover p m s = verifyRoot suite p m s := by
  unfold recover verifyRoot
  simp only [Selector.message_selector]
  let j := (suite.hMsg p s.rand m).1
  have h : j < 2^30 := suite.hMsg_J_lt _ _ _
  have hj : (BitVec.ofNat 32 j).toNat = j :=
    Nat.mod_eq_of_lt (by omega)
  have h32 : (BitVec.ofNat 32 j).toNat < 2^30 := by rw [hj]; exact h
  unfold j at hj h32
  simp only [layer_ok p _ h32,hj,fors_ok]
  rfl


def decideBytes (vk : List UInt8) (m : Msg) (sig : List UInt8) : Bool :=
  match concreteDecVK vk, concreteDecSig sig with
  | some (p,root), some s => decide (recover p m s = root)
  | _, _ => false

theorem decide_ok (vk : List UInt8) (m : Msg) (sig : List UInt8) :
    decideBytes vk m sig = verify vk m sig := by
  unfold decideBytes verify
  cases concreteDecVK vk <;> cases concreteDecSig sig <;> simp only [recover_ok]

def schedule : List Nat :=
  let layerReads (h : Nat) : List Nat := List.replicate 4 256 ++ List.replicate h 16
  [32] ++ List.replicate (16*12) 16 ++ layerReads 8 ++ layerReads 8 ++ layerReads 14

theorem schedule_size : schedule.length = 235 ∧ schedule.sum = 6656 := by
  simp only [schedule,List.length_append,List.length_replicate,List.sum_append,List.sum_replicate_nat]
  decide

/-- Model a successful read_exact callback, recording all consumed bytes for the proof. -/
def transcript : List Nat → List UInt8 → Option (List UInt8 × List UInt8)
  | [], bs => some ([],bs)
  | n :: ns, bs =>
    if n ≤ bs.length then
      (transcript ns (bs.drop n)).map fun (acc,rest) => (bs.take n ++ acc, rest)
    else none

theorem transcript_ok (ns : List Nat) (bs : List UInt8) :
    transcript ns bs =
      if ns.sum ≤ bs.length then some (bs.take ns.sum,bs.drop ns.sum) else none := by
  induction ns generalizing bs with
  | nil => simp [transcript]
  | cons n ns ih =>
    rw [transcript,ih,List.sum_cons,List.length_drop]
    by_cases hs : n + ns.sum ≤ bs.length
    · simp only [ite_eq_left hs,ite_eq_left (show n ≤ bs.length by omega),
        ite_eq_left (show ns.sum ≤ bs.length-n by omega),Option.map_some,
        List.take_add, List.drop_drop]
    · by_cases h : n ≤ bs.length
      · simp [h,hs,show ¬ ns.sum ≤ bs.length - n by omega]
      · simp [h,hs]

def check (vk : List UInt8) (m : Msg) (bs : List UInt8) : Option (Bool × List UInt8) :=
  (transcript schedule bs).map fun (sig,rest) => (decideBytes vk m sig,rest)

theorem check_ok (vk : List UInt8) (m : Msg) (bs : List UInt8) :
    check vk m bs = if 6656 ≤ bs.length then
        some (verify vk m (bs.take 6656),bs.drop 6656) else none := by
  rw [check,transcript_ok,schedule_size.2]
  split <;> simp [decide_ok]

theorem complete_frame (vk : List UInt8) (m : Msg) (sig tail : List UInt8)
    (len : sig.length = 6656) :
    check vk m (sig ++ tail) = some (verify vk m sig,tail) := by
  rw [check_ok,ite_eq_left (by rw [List.length_append,len]; omega), ← len,List.take_left,List.drop_left]

theorem truncated_frame (vk : List UInt8) (m : Msg) (bs : List UInt8)
    (len : bs.length < 6656) : check vk m bs = none := by
  rw [check_ok,ite_eq_right (by omega)]

theorem signed_frame (k : Key) (opt : Seed) (m : Msg) (tail : List UInt8) :
    check (keyGen k) m (sign k opt m ++ tail) = some (true,tail) := by
  rw [complete_frame _ _ _ _ (signature_length ..), sign_verify]

end Blincs.Stream

#print axioms Blincs.Stream.path_ok
#print axioms Blincs.Stream.lane_ok
#print axioms Blincs.Stream.mid_ok
#print axioms Blincs.Stream.chunks_ok
#print axioms Blincs.Stream.fors_ok
#print axioms Blincs.Stream.layer_ok
#print axioms Blincs.Stream.recover_ok
#print axioms Blincs.Stream.decide_ok
#print axioms Blincs.Stream.schedule_size
#print axioms Blincs.Stream.transcript_ok
#print axioms Blincs.Stream.check_ok
#print axioms Blincs.Stream.complete_frame
#print axioms Blincs.Stream.truncated_frame
#print axioms Blincs.Stream.signed_frame
