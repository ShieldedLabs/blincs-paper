/-!
# BLINCS (`BLINCS-BLAKE3-q40-7-7-7-7-14`, `PID = 0x56`) — Structural Forgery Classification in Lean 4

Standalone Lean 4.36.0 formalization (core `Init` only; zero external dependencies, zero `sorry`).
Models the `PID = 0x56` BLINCS specification (`BLINCS_SPEC.tex` v1.0 with fixed 32-byte `ctx32`,
abstracting 32-byte digests/contexts as `Hash32 := Nat` and proving layout injectivity over `List Nat`):
- `b = 42`, FORS `15 × 2^12`, 5 uniform W64 hypertree layers `[7, 7, 7, 7, 14]`.
- Classic base-64 Winternitz checksum encoding (`L = 24`: 22 six-bit message digits + 2 checksum digits),
  with executable `encodeChecksum`, kernel-checked `encodeChecksum_antichain`, exact verifier step-sum
  identity `encodeChecksum_sum_formula` (`V = 1386 - 63 * (s / 64)`), exact bounds `63 ≤ V ≤ 1386`,
  and exact boundary vectors (`encodeChecksum_zero`, `encodeChecksum_max`).
- Single-compression 128-bit binary tree folds (`foldTree` / `FoldTreeMerge`) for BOTH
  `WOTS_OTK` (24-leaf L-tree over `wotsOtkNode`) and `H_COMMIT` (16-leaf 4-level tree over `commitNode`),
  so every 128-bit public hash in the model is a single compression.
- Single-pass message pipeline keyed by the full verifying key `vk` over message–context pairs `CtxMsg := (ctx32, M)`:
    Message hash: `mu = hMsg(vk, R, (ctx32, M))`, `J = mu % 2^b` (`J` omitted from `Signature`, derived by verifier).
    Subset: `S = hSubset(vk, J, K_J, mu)` (`R` is excluded from `hSubset`).
- Standalone `PID = 0x56` layout injectivity and tag disjointness (`packHdr16_injective`,
  `packKdfSalt128_injective`, `packKdfMsg96_injective`, `packHSubset60_injective`,
  `fors_parent_idx_injective`, `tag_groups_disjoint`, `kdfSalt_kdfMsg_hSubset_disjoint`).
- Deterministic `EUF-CMA` and `SUF-CMA` forgery classification (`ufors_forgery_classification`,
  `ufors_fresh_message_classification`, `ctx_separation_fresh`), `MBS` distinct-input collision
  classification (`blincs56_mbs_collision`), honest completeness (`honestSig_verifies`,
  `honest_record_valid`), and concrete non-vacuity (`classification_hypotheses_satisfiable`,
  `paramsUfors42_classification_inhabited`).
-/

namespace Ufors

abbrev Hash16 := Fin (2 ^ 128)
abbrev Salt32 := Fin (2 ^ 256)
abbrev Hash32 := Nat

/-- Message–context pair `(ctx32, M)` authenticated by BLINCS (`PID = 0x56`). -/
structure CtxMsg where
  ctx32 : Hash32
  msg   : Nat
  deriving DecidableEq

/-! ## Section 1: Classic Base-64 Winternitz Checksum Encoding (`L = 24`) and Antichain -/

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

theorem listSum_append (xs ys : List Nat) :
    listSum (xs ++ ys) = listSum xs + listSum ys := by
  induction xs with
  | nil => simp [listSum]
  | cons a t ih => simp only [List.cons_append, listSum, ih]; omega

theorem listSum_le_of_pointwise :
    ∀ (xs ys : List Nat), xs.length = ys.length →
      (∀ (i : Nat) (h1 : i < xs.length) (h2 : i < ys.length), xs[i]'h1 ≤ ys[i]'h2) →
      listSum xs ≤ listSum ys
  | [], [], _, _ => Nat.le_refl 0
  | a :: xs, b :: ys, hlen, hle => by
      have hab : a ≤ b := hle 0 (by simp) (by simp)
      have htl : listSum xs ≤ listSum ys :=
        listSum_le_of_pointwise xs ys (by simp at hlen; exact hlen) fun i h1 h2 =>
          hle (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
      simp only [listSum]
      omega

theorem listSum_lt_of_pointwise_and_strict :
    ∀ (xs ys : List Nat), xs.length = ys.length →
      (∀ (i : Nat) (h1 : i < xs.length) (h2 : i < ys.length), xs[i]'h1 ≤ ys[i]'h2) →
      (∃ (i : Nat) (h1 : i < xs.length) (h2 : i < ys.length), xs[i]'h1 < ys[i]'h2) →
      listSum xs < listSum ys
  | [], [], _, _, ⟨_, h1, _, _⟩ => absurd h1 (Nat.not_lt_zero _)
  | a :: xs, b :: ys, hlen, hle, ⟨i, h1, h2, hlt⟩ => by
      have hab : a ≤ b := hle 0 (by simp) (by simp)
      cases i with
      | zero =>
          have htl : listSum xs ≤ listSum ys :=
            listSum_le_of_pointwise xs ys (by simp at hlen; exact hlen) fun j hj1 hj2 =>
              hle (j + 1) (Nat.succ_lt_succ hj1) (Nat.succ_lt_succ hj2)
          simp only [listSum]
          simp only [List.getElem_cons_zero] at hlt
          omega
      | succ j =>
          have htl : listSum xs < listSum ys :=
            listSum_lt_of_pointwise_and_strict xs ys (by simp at hlen; exact hlen)
              (fun k hk1 hk2 => hle (k + 1) (Nat.succ_lt_succ hk1) (Nat.succ_lt_succ hk2))
              ⟨j, Nat.lt_of_succ_lt_succ h1, Nat.lt_of_succ_lt_succ h2, hlt⟩
          simp only [listSum]
          omega

theorem listSum_complement :
    ∀ (xs : List Nat),
      (∀ (i : Nat) (h : i < xs.length), xs[i]'h ≤ 63) →
      listSum (xs.map fun d => 63 - d) + listSum xs = 63 * xs.length
  | [], _ => by simp [listSum]
  | a :: xs, hbnd => by
      have ha : a ≤ 63 := hbnd 0 (by simp)
      have ih := listSum_complement xs fun i hi => hbnd (i + 1) (Nat.succ_lt_succ hi)
      simp only [List.map_cons, listSum, List.length_cons]
      omega

/-- The 22 base-64 digits of a natural number `y` (little-endian: digit `i` is `(y / 64^i) % 64`). -/
def msgDigits22 (y : Nat) : List Nat :=
  (List.range 22).map fun i => (y / (64 ^ i)) % 64

/-- Classic Winternitz base-64 checksum `sum_{i=0..21} (63 - d_i)`. -/
def checksumVal (y : Nat) : Nat :=
  listSum ((msgDigits22 y).map fun d => 63 - d)

/-- Classic base-64 Winternitz checksum encoding (`L = 24` digits in `0..63`):
    verifier step counts `v[0..23]` for a 128-bit value `x`. -/
def encodeChecksum (x : Hash16) : List Nat :=
  msgDigits22 x.val ++ [checksumVal x.val % 64, checksumVal x.val / 64]

theorem msgDigits22_length (y : Nat) : (msgDigits22 y).length = 22 := by
  simp [msgDigits22]

theorem encodeChecksum_length (x : Hash16) : (encodeChecksum x).length = 24 := by
  simp [encodeChecksum, msgDigits22]

theorem msgDigits22_get (y i : Nat) (hi : i < 22) :
    (msgDigits22 y)[i]'(by rw [msgDigits22_length]; exact hi) = (y / (64 ^ i)) % 64 := by
  simp [msgDigits22]

theorem msgDigits22_bound (y : Nat) (i : Nat) (hi : i < (msgDigits22 y).length) :
    (msgDigits22 y)[i]'hi ≤ 63 := by
  have hi22 : i < 22 := by rw [msgDigits22_length] at hi; exact hi
  have hget : (msgDigits22 y)[i]'hi = (y / (64 ^ i)) % 64 := by
    simp [msgDigits22]
  rw [hget]
  have hlt : (y / (64 ^ i)) % 64 < 64 := Nat.mod_lt _ (by decide)
  omega

theorem checksumVal_add_msgSum (y : Nat) :
    checksumVal y + listSum (msgDigits22 y) = 22 * 63 := by
  unfold checksumVal
  have h := listSum_complement (msgDigits22 y) (msgDigits22_bound y)
  rw [msgDigits22_length] at h
  omega

theorem checksumVal_le (y : Nat) : checksumVal y ≤ 22 * 63 := by
  have h := checksumVal_add_msgSum y
  omega

/-- Because `x < 2^128 = 4 * 64^21`, the top message digit `v_21` satisfies `v_21 ≤ 3`. -/
theorem msgDigits22_last_le (x : Hash16) :
    (msgDigits22 x.val)[21]'(by rw [msgDigits22_length]; decide) ≤ 3 := by
  rw [msgDigits22_get x.val 21 (by decide)]
  have hdiv : x.val / 64 ^ 21 < 4 := by
    have hpow : 2 ^ 128 = 4 * 64 ^ 21 := by decide
    have hx' : x.val < 4 * 64 ^ 21 := Nat.lt_of_lt_of_eq x.isLt hpow
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 64 ^ 21)).mpr (by omega)
  have hmod : (x.val / 64 ^ 21) % 64 = x.val / 64 ^ 21 := Nat.mod_eq_of_lt (by omega)
  omega

/-- Helper: any single element of a list is at most its `listSum`. -/
theorem getElem_le_listSum : ∀ (l : List Nat) (i : Nat) (hi : i < l.length),
    l[i]'hi ≤ listSum l
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | a :: xs, 0, _ => by simp [listSum]
  | a :: xs, i + 1, hi => by
      have hi' : i < xs.length := Nat.lt_of_succ_lt_succ hi
      have h := getElem_le_listSum xs i hi'
      simp only [List.getElem_cons_succ, listSum]
      omega

/-- Since `v_21 ≤ 3`, the checksum `s = ∑ (63 - v_c)` is always at least `63 - 3 = 60`. -/
theorem checksumVal_ge (x : Hash16) : 60 ≤ checksumVal x.val := by
  unfold checksumVal
  have hlen : 21 < ((msgDigits22 x.val).map (fun d => 63 - d)).length := by
    rw [List.length_map, msgDigits22_length]; decide
  have hmem := getElem_le_listSum ((msgDigits22 x.val).map (fun d => 63 - d)) 21 hlen
  rw [List.getElem_map] at hmem
  have hlast := msgDigits22_last_le x
  omega

/-- Exact base-64 Winternitz verifier step-sum identity: `V(y) = 1386 - 63 * (s(y) / 64)`. -/
theorem encodeChecksum_sum_formula (x : Hash16) :
    listSum (encodeChecksum x) = 1386 - 63 * (checksumVal x.val / 64) := by
  unfold encodeChecksum
  rw [listSum_append]
  simp only [listSum, Nat.add_zero]
  have hsum := checksumVal_add_msgSum x.val
  have hmod := Nat.div_add_mod (checksumVal x.val) 64
  omega

/-- Machine-checked exact verifier chain-step bounds per layer: `63 ≤ V(y) ≤ 1386`. -/
theorem encodeChecksum_sum_bounds (x : Hash16) :
    63 ≤ listSum (encodeChecksum x) ∧ listSum (encodeChecksum x) ≤ 1386 := by
  rw [encodeChecksum_sum_formula]
  have hle := checksumVal_le x.val
  have hge := checksumVal_ge x
  omega

/-- Exact Winternitz boundary vectors from `BLINCS_SPEC.tex` §6.3. -/
theorem encodeChecksum_zero :
    encodeChecksum ⟨0, by decide⟩ = List.replicate 22 0 ++ [42, 21] := by
  decide

theorem encodeChecksum_max :
    encodeChecksum ⟨2 ^ 128 - 1, by decide⟩ = List.replicate 21 63 ++ [3, 60, 0] := by
  decide

theorem encodeChecksum_bound (x : Hash16) (i : Nat) (hi : i < (encodeChecksum x).length) :
    (encodeChecksum x)[i]'hi ≤ 63 := by
  have hi24 : i < 24 := by rw [encodeChecksum_length] at hi; exact hi
  by_cases h22 : i < 22
  · have hlen : i < (msgDigits22 x.val).length := by rw [msgDigits22_length]; exact h22
    have heq : (encodeChecksum x)[i]'hi = (msgDigits22 x.val)[i]'hlen := by
      unfold encodeChecksum
      exact List.getElem_append_left hlen
    rw [heq]
    exact msgDigits22_bound x.val i hlen
  · by_cases h22eq : i = 22
    · subst h22eq
      have heq : (encodeChecksum x)[22]'hi = checksumVal x.val % 64 := by
        simp [encodeChecksum, List.getElem_append_right, msgDigits22_length]
      rw [heq]
      have hlt : checksumVal x.val % 64 < 64 := Nat.mod_lt _ (by decide)
      omega
    · have h23 : i = 23 := by omega
      subst h23
      have heq : (encodeChecksum x)[23]'hi = checksumVal x.val / 64 := by
        simp [encodeChecksum, List.getElem_append_right, msgDigits22_length]
      rw [heq]
      have hle := checksumVal_le x.val
      omega

theorem base64_digits_inj :
    ∀ (k a b : Nat), a < 64 ^ k → b < 64 ^ k →
      (∀ i, i < k → (a / (64 ^ i)) % 64 = (b / (64 ^ i)) % 64) → a = b
  | 0, a, b, ha, hb, _ => by
      simp only [Nat.pow_zero] at ha hb
      omega
  | k + 1, a, b, ha, hb, hdig => by
      have h0 : a % 64 = b % 64 := by
        have h := hdig 0 (Nat.zero_lt_succ k)
        simp only [Nat.pow_zero, Nat.div_one] at h
        exact h
      have hpow : 64 ^ (k + 1) = 64 * 64 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have ha' : a / 64 < 64 ^ k := by
        rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 64)]
        rw [Nat.mul_comm]
        rw [← hpow]
        exact ha
      have hb' : b / 64 < 64 ^ k := by
        rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 64)]
        rw [Nat.mul_comm]
        rw [← hpow]
        exact hb
      have htail : ∀ i, i < k → ((a / 64) / (64 ^ i)) % 64 = ((b / 64) / (64 ^ i)) % 64 := by
        intro i hi
        have h := hdig (i + 1) (Nat.succ_lt_succ hi)
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
        have hp : 64 * 64 ^ i = 64 ^ (i + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hp]
        exact h
      have hq : a / 64 = b / 64 := base64_digits_inj k (a / 64) (b / 64) ha' hb' htail
      have hda := Nat.div_add_mod a 64
      have hdb := Nat.div_add_mod b 64
      omega

theorem pow2_128_lt_pow64_22 : 2 ^ 128 < 64 ^ 22 := by decide

theorem msgDigits22_inj (x y : Hash16) (h : msgDigits22 x.val = msgDigits22 y.val) : x = y := by
  apply Fin.ext
  apply base64_digits_inj 22 x.val y.val
    (Nat.lt_trans x.isLt pow2_128_lt_pow64_22)
    (Nat.lt_trans y.isLt pow2_128_lt_pow64_22)
  intro i hi
  have hget := congrArg (fun l => l[i]?.getD 0) h
  have h1 : (msgDigits22 x.val)[i]?.getD 0 = (x.val / (64 ^ i)) % 64 := by
    unfold msgDigits22
    rw [List.getElem?_map, List.getElem?_range hi]
    rfl
  have h2 : (msgDigits22 y.val)[i]?.getD 0 = (y.val / (64 ^ i)) % 64 := by
    unfold msgDigits22
    rw [List.getElem?_map, List.getElem?_range hi]
    rfl
  rw [h1, h2] at hget
  exact hget

/-- **Checksum Winternitz antichain.** For any two distinct 128-bit values `xH ≠ xS`, there is a
    coordinate `c < 24` where `encodeChecksum xH` is strictly smaller than `encodeChecksum xS`. -/
theorem encodeChecksum_antichain (xH xS : Hash16) (hne : xH ≠ xS) :
    ∃ (c : Nat) (hc : c < 24),
      (encodeChecksum xH)[c]'(by rw [encodeChecksum_length]; exact hc) <
      (encodeChecksum xS)[c]'(by rw [encodeChecksum_length]; exact hc) := by
  apply Classical.byContradiction
  intro hno
  have hleAll : ∀ (c : Nat) (hc : c < 24),
      (encodeChecksum xS)[c]'(by rw [encodeChecksum_length]; exact hc) ≤
      (encodeChecksum xH)[c]'(by rw [encodeChecksum_length]; exact hc) := by
    intro c hc
    apply Classical.byContradiction
    intro hgt
    exact hno ⟨c, hc, by omega⟩
  have hleMsg : ∀ (i : Nat) (h1 : i < (msgDigits22 xS.val).length) (h2 : i < (msgDigits22 xH.val).length),
      (msgDigits22 xS.val)[i]'h1 ≤ (msgDigits22 xH.val)[i]'h2 := by
    intro i h1 h2
    have hi22 : i < 22 := by rw [msgDigits22_length] at h1; exact h1
    have hi24 : i < 24 := by omega
    have hstep := hleAll i hi24
    have eS : (encodeChecksum xS)[i]'(by rw [encodeChecksum_length]; exact hi24) =
        (msgDigits22 xS.val)[i]'h1 := by
      unfold encodeChecksum; exact List.getElem_append_left h1
    have eH : (encodeChecksum xH)[i]'(by rw [encodeChecksum_length]; exact hi24) =
        (msgDigits22 xH.val)[i]'h2 := by
      unfold encodeChecksum; exact List.getElem_append_left h2
    rw [eS, eH] at hstep
    exact hstep
  have hmsgNe : msgDigits22 xS.val ≠ msgDigits22 xH.val := fun h => hne (msgDigits22_inj xH xS h.symm)
  have hexStrict : ∃ (i : Nat) (h1 : i < (msgDigits22 xS.val).length) (h2 : i < (msgDigits22 xH.val).length),
      (msgDigits22 xS.val)[i]'h1 < (msgDigits22 xH.val)[i]'h2 := by
    apply Classical.byContradiction
    intro hnoStrict
    apply hmsgNe
    apply List.ext_getElem (by rw [msgDigits22_length, msgDigits22_length])
    intro i h1 h2
    have hle := hleMsg i h1 h2
    have hnotlt : ¬ ((msgDigits22 xS.val)[i]'h1 < (msgDigits22 xH.val)[i]'h2) :=
      fun hlt => hnoStrict ⟨i, h1, h2, hlt⟩
    omega
  have hsumLt : listSum (msgDigits22 xS.val) < listSum (msgDigits22 xH.val) :=
    listSum_lt_of_pointwise_and_strict (msgDigits22 xS.val) (msgDigits22 xH.val)
      (by rw [msgDigits22_length, msgDigits22_length]) hleMsg hexStrict
  have hcsH := checksumVal_add_msgSum xH.val
  have hcsS := checksumVal_add_msgSum xS.val
  have hcsLt : checksumVal xH.val < checksumVal xS.val := by omega
  have h22 := hleAll 22 (by decide)
  have h23 := hleAll 23 (by decide)
  have eS22 : (encodeChecksum xS)[22]'(by rw [encodeChecksum_length]; decide) = checksumVal xS.val % 64 := by
    unfold encodeChecksum
    have hlen : (msgDigits22 xS.val).length = 22 := msgDigits22_length xS.val
    rw [List.getElem_append_right (by omega)]; simp [hlen]
  have eH22 : (encodeChecksum xH)[22]'(by rw [encodeChecksum_length]; decide) = checksumVal xH.val % 64 := by
    unfold encodeChecksum
    have hlen : (msgDigits22 xH.val).length = 22 := msgDigits22_length xH.val
    rw [List.getElem_append_right (by omega)]; simp [hlen]
  have eS23 : (encodeChecksum xS)[23]'(by rw [encodeChecksum_length]; decide) = checksumVal xS.val / 64 := by
    unfold encodeChecksum
    have hlen : (msgDigits22 xS.val).length = 22 := msgDigits22_length xS.val
    rw [List.getElem_append_right (by omega)]; simp [hlen]
  have eH23 : (encodeChecksum xH)[23]'(by rw [encodeChecksum_length]; decide) = checksumVal xH.val / 64 := by
    unfold encodeChecksum
    have hlen : (msgDigits22 xH.val).length = 22 := msgDigits22_length xH.val
    rw [List.getElem_append_right (by omega)]; simp [hlen]
  rw [eS22, eH22] at h22
  rw [eS23, eH23] at h23
  have hdS := Nat.div_add_mod (checksumVal xS.val) 64
  have hdH := Nat.div_add_mod (checksumVal xH.val) 64
  omega

/-- No-forward-forgery consequence: for `xS ≠ xH`, at some coordinate `c < 24` the forged signing
    position `63 - vS[c]` sits strictly below the honest released position `63 - vH[c]`. -/
theorem encodeChecksum_no_forward_forge (xH xS : Hash16) (hne : xS ≠ xH) :
    ∃ (c : Nat) (hc : c < 24),
      63 - (encodeChecksum xS)[c]'(by rw [encodeChecksum_length]; exact hc) <
      63 - (encodeChecksum xH)[c]'(by rw [encodeChecksum_length]; exact hc) := by
  rcases encodeChecksum_antichain xH xS (Ne.symm hne) with ⟨c, hc, hlt⟩
  have hbS := encodeChecksum_bound xS c (by rw [encodeChecksum_length]; exact hc)
  have hbH := encodeChecksum_bound xH c (by rw [encodeChecksum_length]; exact hc)
  exact ⟨c, hc, by omega⟩

/-! ## Section 2: Generic Single-Compression Binary Tree Fold (Change 2: L-tree and H_COMMIT) -/

/-- One level of an L-tree / binary fold: hash adjacent pairs `(2i, 2i+1)` with `f height i`,
    promoting an unpaired trailing element unchanged. -/
def foldStep (f : Nat → Nat → Hash16 → Hash16 → Hash16) (height idx : Nat) :
    List Hash16 → List Hash16
  | [] => []
  | [a] => [a]
  | a :: b :: rest => f height idx a b :: foldStep f height (idx + 1) rest

theorem foldStep_length (f : Nat → Nat → Hash16 → Hash16 → Hash16) (height : Nat) :
    ∀ (idx : Nat) (xs : List Hash16),
      (foldStep f height idx xs).length = (xs.length + 1) / 2
  | _, [] => rfl
  | _, [_] => by simp [foldStep]
  | idx, _ :: _ :: rest => by
      simp only [foldStep, List.length_cons, foldStep_length f height (idx + 1) rest]
      omega

/-- Definite single-compression merge during one fold level: at some pair index `idx`, the two
    child pairs differ and produce the same 16-byte hash. -/
def FoldStepMerge (f : Nat → Nat → Hash16 → Hash16 → Hash16) (height idx : Nat) :
    List Hash16 → List Hash16 → Prop
  | a1 :: b1 :: r1, a2 :: b2 :: r2 =>
      ((a1 ≠ a2 ∨ b1 ≠ b2) ∧ f height idx a1 b1 = f height idx a2 b2) ∨
      FoldStepMerge f height (idx + 1) r1 r2
  | _, _ => False

theorem foldStep_merge (f : Nat → Nat → Hash16 → Hash16 → Hash16) (height : Nat) :
    ∀ (idx : Nat) (xs ys : List Hash16),
      xs.length = ys.length → xs ≠ ys →
      foldStep f height idx xs = foldStep f height idx ys →
      FoldStepMerge f height idx xs ys
  | _, [], [], _, hne, _ => absurd rfl hne
  | _, [a1], [a2], _, hne, heq => by
      simp only [foldStep, List.cons.injEq, and_true] at heq
      exact absurd (congrArg (fun x => [x]) heq) hne
  | idx, a1 :: b1 :: r1, a2 :: b2 :: r2, hlen, hne, heq => by
      simp only [foldStep, List.cons.injEq] at heq
      rcases heq with ⟨hhead, htail⟩
      unfold FoldStepMerge
      by_cases hab : a1 = a2 ∧ b1 = b2
      · right
        rcases hab with ⟨ha, hb⟩
        have hrne : r1 ≠ r2 := fun hr => hne (by rw [ha, hb, hr])
        have hrlen : r1.length = r2.length := by simp at hlen; omega
        exact foldStep_merge f height (idx + 1) r1 r2 hrlen hrne htail
      · left
        have hor : a1 ≠ a2 ∨ b1 ≠ b2 := by
          apply Classical.byContradiction
          intro hno
          apply hab
          exact ⟨Classical.byContradiction (fun h => hno (Or.inl h)),
                 Classical.byContradiction (fun h => hno (Or.inr h))⟩
        exact ⟨hor, hhead⟩
  | _, [], _ :: _, hlen, _, _ => by simp at hlen
  | _, _ :: _, [], hlen, _, _ => by simp at hlen
  | _, [_], _ :: _ :: _, hlen, _, _ => by simp at hlen
  | _, _ :: _ :: _, [_], hlen, _, _ => by simp at hlen

theorem foldStepMerge_irrefl (f : Nat → Nat → Hash16 → Hash16 → Hash16) (height : Nat) :
    ∀ (idx : Nat) (xs : List Hash16), ¬ FoldStepMerge f height idx xs xs
  | _, [] => fun h => h
  | _, [_] => fun h => h
  | idx, _ :: _ :: rest => fun h => by
      unfold FoldStepMerge at h
      rcases h with ⟨hneq, _⟩ | hrest
      · rcases hneq with h1 | h2
        · exact h1 rfl
        · exact h2 rfl
      · exact foldStepMerge_irrefl f height (idx + 1) rest hrest

/-- Fuel-bounded L-tree / binary fold. With `fuel ≥ xs.length` every list reduces to length `≤ 1`. -/
def foldTreeAux (f : Nat → Nat → Hash16 → Hash16 → Hash16) :
    Nat → Nat → List Hash16 → Hash16
  | 0, _, xs => xs.headD 0
  | fuel + 1, height, xs =>
      if xs.length ≤ 1 then xs.headD 0
      else foldTreeAux f fuel (height + 1) (foldStep f height 0 xs)

def foldTree (f : Nat → Nat → Hash16 → Hash16 → Hash16) (xs : List Hash16) : Hash16 :=
  foldTreeAux f xs.length 0 xs

/-- Definite single-compression merge anywhere in a binary fold comparing two equal-length leaf lists. -/
def FoldTreeMerge (f : Nat → Nat → Hash16 → Hash16 → Hash16) :
    Nat → Nat → List Hash16 → List Hash16 → Prop
  | 0, _, _, _ => False
  | fuel + 1, height, xs, ys =>
      if xs.length ≤ 1 then False
      else FoldStepMerge f height 0 xs ys ∨
           FoldTreeMerge f fuel (height + 1) (foldStep f height 0 xs) (foldStep f height 0 ys)

theorem foldTreeAux_merge (f : Nat → Nat → Hash16 → Hash16 → Hash16) :
    ∀ (fuel height : Nat) (xs ys : List Hash16),
      xs.length ≤ fuel → xs.length = ys.length → xs ≠ ys →
      foldTreeAux f fuel height xs = foldTreeAux f fuel height ys →
      FoldTreeMerge f fuel height xs ys
  | 0, _, xs, ys, hfuel, hlen, hne, _ => by
      have h0 : xs.length = 0 := by omega
      have h1 : ys.length = 0 := by omega
      cases xs <;> cases ys <;> simp at h0 h1 hne
  | fuel + 1, height, xs, ys, hfuel, hlen, hne, heq => by
      by_cases h1 : xs.length ≤ 1
      · have hy1 : ys.length ≤ 1 := by omega
        simp only [foldTreeAux, ite_eq_left_iff.mpr (fun h => absurd h1 h),
          ite_eq_left_iff.mpr (fun h => absurd hy1 h)] at heq
        cases xs with
        | nil =>
            cases ys with
            | nil => exact absurd rfl hne
            | cons _ _ => simp at hlen
        | cons a tx =>
            cases tx with
            | nil =>
                cases ys with
                | nil => simp at hlen
                | cons b ty =>
                    cases ty with
                    | nil =>
                        simp only [List.headD_cons] at heq
                        exact absurd (congrArg (fun z => [z]) heq) hne
                    | cons _ _ => simp at hlen
            | cons _ _ => simp at h1
      · have hy1 : ¬ ys.length ≤ 1 := by omega
        simp only [foldTreeAux, ite_eq_right_iff.mpr (fun h => absurd h h1),
          ite_eq_right_iff.mpr (fun h => absurd h hy1)] at heq
        unfold FoldTreeMerge
        rw [ite_eq_right_iff.mpr (fun h => absurd h h1)]
        by_cases hstep : foldStep f height 0 xs = foldStep f height 0 ys
        · left
          exact foldStep_merge f height 0 xs ys hlen hne hstep
        · right
          have hslen : (foldStep f height 0 xs).length = (xs.length + 1) / 2 :=
            foldStep_length f height 0 xs
          have hslenY : (foldStep f height 0 ys).length = (ys.length + 1) / 2 :=
            foldStep_length f height 0 ys
          have hltFuel : (foldStep f height 0 xs).length ≤ fuel := by omega
          exact foldTreeAux_merge f fuel (height + 1)
            (foldStep f height 0 xs) (foldStep f height 0 ys)
            hltFuel (by rw [hslen, hslenY, hlen]) hstep heq

theorem foldTree_merge (f : Nat → Nat → Hash16 → Hash16 → Hash16) (xs ys : List Hash16)
    (hlen : xs.length = ys.length) (hne : xs ≠ ys) (heq : foldTree f xs = foldTree f ys) :
    FoldTreeMerge f xs.length 0 xs ys := by
  unfold foldTree at heq
  rw [← hlen] at heq
  exact foldTreeAux_merge f xs.length 0 xs ys (Nat.le_refl _) hlen hne heq

theorem foldTreeMerge_irrefl (f : Nat → Nat → Hash16 → Hash16 → Hash16) :
    ∀ (fuel height : Nat) (xs : List Hash16), ¬ FoldTreeMerge f fuel height xs xs
  | 0, _, _ => fun h => h
  | fuel + 1, height, xs => fun h => by
      unfold FoldTreeMerge at h
      by_cases h1 : xs.length ≤ 1
      · rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn)] at h; exact h
      · rw [ite_eq_right_iff.mpr (fun hn => absurd hn h1)] at h
        rcases h with hs | ht
        · exact foldStepMerge_irrefl f height 0 xs hs
        · exact foldTreeMerge_irrefl f fuel (height + 1) (foldStep f height 0 xs) ht

/-! ## Section 3: Small list facts, Draft 5.0 Parameters, Oracles, Chains, and Merkle Climbs -/

theorem lt_length_of_getElem?_eq_some {α : Type} (l : List α) (i : Nat) (a : α)
    (h : l[i]? = some a) : i < l.length := by
  apply Classical.byContradiction
  intro hge
  have hnone : l[i]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hge)
  rw [hnone] at h
  cases h

/-- Suite parameters for Draft 5.0 (fixed uniform W64 checksum `L = 24`). -/
structure Params where
  b  : Nat          -- hypertree height: 2^b leaves
  k  : Nat          -- number of FORS trees per leaf
  a  : Nat          -- height of each FORS tree
  d  : Nat          -- number of hypertree layers
  hL : Nat → Nat    -- height of layer l

/-- Draft 5.0 flagship suite `UFORS-42`: `b = 42`, FORS `15 × 2^12`, five W64 checksum layers
    of heights `[7, 7, 7, 7, 14]`. -/
def paramsUfors42 : Params :=
  { b := 42, k := 15, a := 12, d := 5, hL := fun l => if l = 4 then 14 else 7 }

theorem paramsUfors42_height_sum :
    (List.range paramsUfors42.d).foldl (fun acc j => acc + paramsUfors42.hL j) 0 = paramsUfors42.b := by
  decide

/-- Abstract hash functions for One-Pass BLINCS.
    Every 128-bit public hash (`forsLeaf`, `chainStep`, `wotsOtkNode`, `node`, `commitNode`) is
    modeled as a single compression (`≤ 48 B` input, 16-byte output).
    `hMsg` and `hSubset` are keyed by the full verifying key `vk` (`KDF_MSG+H_MSG` and
    single-compression 60-byte `H_SUBSET` with index extraction). Note `hSubset` takes ONLY
    `(vk, J, K_J, mu)` — salt `R` never enters `hSubset`. -/
structure Oracles where
  forsLeaf    : Hash32 → Nat → Nat → Hash16 → Hash16                                -- (pkKey, J, g, secret)
  chainStep   : Hash32 → Nat → Nat → Nat → Nat → Nat → Hash16 → Hash16              -- (pkKey, layer, chain, tr, lf, pos, val)
  wotsOtkNode : Hash32 → Nat → Nat → Nat → Nat → Nat → Hash16 → Hash16 → Hash16     -- (pkKey, layer, height, tr, lf, idx, l, r)
  node        : Hash32 → Nat → Nat → Nat → Nat → Hash16 → Hash16 → Hash16           -- (pkKey, layer, height, tree, idx, l, r)
  commitNode  : Hash32 → Nat → Nat → Nat → Hash16 → Hash16 → Hash16                 -- (pkKey, height, J, idx, l, r)
  hMsg        : Hash32 → Salt32 → CtxMsg → Hash32                                   -- (vk, R, (ctx32, M)) -> mu
  hSubset     : Hash32 → Nat → Hash16 → Hash32 → List Nat                           -- (vk, J, K_J, mu) -> k FORS indices

/-- Concrete Change-2 L-tree fold for a Winternitz public key (`L = 24` chain tops). -/
def wotsOtk (O : Oracles) (pkKey : Hash32) (layer tr lf : Nat) (tops : List Hash16) : Hash16 :=
  foldTree (fun h idx l r => O.wotsOtkNode pkKey layer h tr lf idx l r) tops

/-- Concrete Change-2 4-level binary tree fold for `H_COMMIT` on `K_J :: forsRoots`. -/
def hCommit (O : Oracles) (pkKey : Hash32) (J : Nat) (kJ : Hash16) (roots : List Hash16) : Hash16 :=
  foldTree (fun h idx l r => O.commitNode pkKey h J idx l r) (kJ :: roots)

def walkChain (O : Oracles) (pkKey : Hash32) (layer chain tree leaf startStep : Nat) :
    Nat → Hash16 → Hash16
  | 0, x => x
  | s + 1, x =>
      walkChain O pkKey layer chain tree leaf (startStep + 1) s
        (O.chainStep pkKey layer chain tree leaf startStep x)

theorem walkChain_add (O : Oracles) (pkKey : Hash32) (layer chain tree leaf : Nat) :
    ∀ a b start x,
      walkChain O pkKey layer chain tree leaf (startStep := start + a) b
        (walkChain O pkKey layer chain tree leaf start a x) =
      walkChain O pkKey layer chain tree leaf start (a + b) x
  | 0, b, start, x => by simp [walkChain]
  | a + 1, b, start, x => by
      have h1 : start + (a + 1) = (start + 1) + a := by omega
      have h2 : a + 1 + b = (a + b) + 1 := by omega
      rw [h1, h2]
      simp only [walkChain]
      exact walkChain_add O pkKey layer chain tree leaf a b (start + 1)
        (O.chainStep pkKey layer chain tree leaf start x)

/-- Definite single-compression merge comparing two chain walks from the same `(pos, steps)`.
    At some concrete step along the walk, two distinct 16-byte inputs map to the same output
    of `O.chainStep`. -/
def ChainMerge (O : Oracles) (pkKey : Hash32) (layer chain tree leaf : Nat) :
    Nat → Nat → Hash16 → Hash16 → Prop
  | _, 0, _, _ => False
  | pos, s + 1, u1, u2 =>
      (u1 ≠ u2 ∧
        O.chainStep pkKey layer chain tree leaf pos u1 =
        O.chainStep pkKey layer chain tree leaf pos u2) ∨
      ChainMerge O pkKey layer chain tree leaf (pos + 1) s
        (O.chainStep pkKey layer chain tree leaf pos u1)
        (O.chainStep pkKey layer chain tree leaf pos u2)

theorem walkChain_merge (O : Oracles) (pkKey : Hash32) (layer chain tree leaf : Nat) :
    ∀ (pos s : Nat) (u1 u2 : Hash16),
      u1 ≠ u2 →
      walkChain O pkKey layer chain tree leaf pos s u1 =
      walkChain O pkKey layer chain tree leaf pos s u2 →
      ChainMerge O pkKey layer chain tree leaf pos s u1 u2
  | _, 0, u1, u2, hne, heq => by
      simp only [walkChain] at heq
      exact absurd heq hne
  | pos, s + 1, u1, u2, hne, heq => by
      simp only [walkChain] at heq
      unfold ChainMerge
      by_cases hstep : O.chainStep pkKey layer chain tree leaf pos u1 =
                       O.chainStep pkKey layer chain tree leaf pos u2
      · left; exact ⟨hne, hstep⟩
      · right
        exact walkChain_merge O pkKey layer chain tree leaf (pos + 1) s _ _ hstep heq

theorem chainMerge_irrefl (O : Oracles) (pkKey : Hash32) (layer chain tree leaf : Nat) :
    ∀ (pos s : Nat) (u : Hash16), ¬ ChainMerge O pkKey layer chain tree leaf pos s u u
  | _, 0, _ => fun h => h
  | pos, s + 1, u => fun h => by
      unfold ChainMerge at h
      rcases h with ⟨hne, _⟩ | hrest
      · exact hne rfl
      · exact chainMerge_irrefl O pkKey layer chain tree leaf (pos + 1) s _ hrest

def wotsVerifyTops (O : Oracles) (pkKey : Hash32) (layer tree leaf : Nat)
    (v : List Nat) (sigElems : List Hash16) : List Hash16 :=
  (List.range v.length).map fun c =>
    let vc := v[c]?.getD 0
    let elem := sigElems[c]?.getD 0
    walkChain O pkKey layer c tree leaf (63 - vc) vc elem

def wotsHonestTops (O : Oracles) (pkKey : Hash32) (layer tree leaf : Nat)
    (sks : List Hash16) : List Hash16 :=
  (List.range sks.length).map fun c =>
    walkChain O pkKey layer c tree leaf 0 63 (sks[c]?.getD 0)

def wotsSignElems (O : Oracles) (pkKey : Hash32) (layer tree leaf : Nat)
    (v : List Nat) (sks : List Hash16) : List Hash16 :=
  (List.range v.length).map fun c =>
    let vc := v[c]?.getD 0
    walkChain O pkKey layer c tree leaf 0 (63 - vc) (sks[c]?.getD 0)

theorem wots_layer_complete (O : Oracles) (pkKey : Hash32) (layer tree leaf : Nat)
    (x : Hash16) (sks : List Hash16) (hlen : sks.length = 24) :
    wotsVerifyTops O pkKey layer tree leaf (encodeChecksum x)
      (wotsSignElems O pkKey layer tree leaf (encodeChecksum x) sks) =
    wotsHonestTops O pkKey layer tree leaf sks := by
  unfold wotsVerifyTops wotsSignElems wotsHonestTops
  have hvl : (encodeChecksum x).length = sks.length := by rw [encodeChecksum_length, hlen]
  rw [hvl]
  apply List.map_congr_left
  intro c hc
  rw [List.mem_range] at hc
  have hcv : c < (encodeChecksum x).length := by omega
  have hvb : (encodeChecksum x)[c]'hcv ≤ 63 := encodeChecksum_bound x c hcv
  have hget_v : ((encodeChecksum x)[c]?.getD 0) = (encodeChecksum x)[c]'hcv := by
    simp [List.getElem?_eq_getElem hcv]
  have hget_s : (sks[c]?.getD 0) = sks[c]'hc := by simp [List.getElem?_eq_getElem hc]
  dsimp only
  rw [List.getElem?_map, List.getElem?_range hc]
  simp only [Option.map_some, Option.getD_some, hget_v, hget_s]
  have hadd := walkChain_add O pkKey layer c tree leaf (63 - (encodeChecksum x)[c]'hcv)
    ((encodeChecksum x)[c]'hcv) 0 (sks[c]'hc)
  have h0 : 0 + (63 - (encodeChecksum x)[c]'hcv) = 63 - (encodeChecksum x)[c]'hcv := Nat.zero_add _
  have hsum : (63 - (encodeChecksum x)[c]'hcv) + (encodeChecksum x)[c]'hcv = 63 := Nat.sub_add_cancel hvb
  rw [h0, hsum] at hadd
  exact hadd

/-- Concrete Merkle climb. -/
def climbMerkle (O : Oracles) (pkKey : Hash32) (layer tree : Nat) :
    Nat → Nat → Hash16 → List Hash16 → Hash16
  | _, _, node, [] => node
  | height, idx, node, sib :: rest =>
      let parent :=
        if idx % 2 = 0 then O.node pkKey layer height tree (idx / 2) node sib
        else O.node pkKey layer height tree (idx / 2) sib node
      climbMerkle O pkKey layer tree (height + 1) (idx / 2) parent rest

/-- Definite single-compression merge comparing two equal-length Merkle climbs from one address. -/
def ClimbMerge (O : Oracles) (pkKey : Hash32) (layer tree : Nat) :
    Nat → Nat → Hash16 → List Hash16 → Hash16 → List Hash16 → Prop
  | height, idx, n1, s1 :: r1, n2, s2 :: r2 =>
      ((n1 ≠ n2 ∨ s1 ≠ s2) ∧
        (if idx % 2 = 0 then O.node pkKey layer height tree (idx / 2) n1 s1
         else O.node pkKey layer height tree (idx / 2) s1 n1) =
        (if idx % 2 = 0 then O.node pkKey layer height tree (idx / 2) n2 s2
         else O.node pkKey layer height tree (idx / 2) s2 n2)) ∨
      ClimbMerge O pkKey layer tree (height + 1) (idx / 2)
        (if idx % 2 = 0 then O.node pkKey layer height tree (idx / 2) n1 s1
         else O.node pkKey layer height tree (idx / 2) s1 n1) r1
        (if idx % 2 = 0 then O.node pkKey layer height tree (idx / 2) n2 s2
         else O.node pkKey layer height tree (idx / 2) s2 n2) r2
  | _, _, _, [], _, _ => False
  | _, _, _, _ :: _, _, [] => False

theorem climbMerkle_merge (O : Oracles) (pkKey : Hash32) (layer tree : Nat) :
    ∀ (height idx : Nat) (n1 n2 : Hash16) (a1 a2 : List Hash16),
      a1.length = a2.length → (n1 ≠ n2 ∨ a1 ≠ a2) →
      climbMerkle O pkKey layer tree height idx n1 a1 =
      climbMerkle O pkKey layer tree height idx n2 a2 →
      ClimbMerge O pkKey layer tree height idx n1 a1 n2 a2
  | _, _, n1, n2, [], [], _, hne, heq => by
      simp only [climbMerkle] at heq
      rcases hne with h1 | h2
      · exact absurd heq h1
      · exact absurd rfl h2
  | _, _, _, _, [], _ :: _, hlen, _, _ => by simp at hlen
  | _, _, _, _, _ :: _, [], hlen, _, _ => by simp at hlen
  | height, idx, n1, n2, s1 :: r1, s2 :: r2, hlen, hne, heq => by
      simp only [climbMerkle] at heq
      let p1 := if idx % 2 = 0 then O.node pkKey layer height tree (idx / 2) n1 s1
                else O.node pkKey layer height tree (idx / 2) s1 n1
      let p2 := if idx % 2 = 0 then O.node pkKey layer height tree (idx / 2) n2 s2
                else O.node pkKey layer height tree (idx / 2) s2 n2
      unfold ClimbMerge
      by_cases hns : n1 = n2 ∧ s1 = s2
      · right
        rcases hns with ⟨hn, hs⟩
        have hrne : r1 ≠ r2 := by
          intro hr
          rcases hne with h1 | h2
          · exact h1 hn
          · exact h2 (by rw [hs, hr])
        exact climbMerkle_merge O pkKey layer tree (height + 1) (idx / 2) p1 p2 r1 r2
          (by simp at hlen; exact hlen) (Or.inr hrne) heq
      · have hor : n1 ≠ n2 ∨ s1 ≠ s2 := by
          apply Classical.byContradiction
          intro hno
          exact hns ⟨Classical.byContradiction (fun h => hno (Or.inl h)),
                     Classical.byContradiction (fun h => hno (Or.inr h))⟩
        by_cases hp : p1 = p2
        · left; exact ⟨hor, hp⟩
        · right
          exact climbMerkle_merge O pkKey layer tree (height + 1) (idx / 2) p1 p2 r1 r2
            (by simp at hlen; exact hlen) (Or.inl hp) heq

theorem climbMerge_irrefl (O : Oracles) (pkKey : Hash32) (layer tree : Nat) :
    ∀ (height idx : Nat) (n : Hash16) (a : List Hash16),
      ¬ ClimbMerge O pkKey layer tree height idx n a n a
  | _, _, _, [] => fun h => h
  | height, idx, n, s :: r => fun h => by
      unfold ClimbMerge at h
      rcases h with ⟨hneq, _⟩ | hrest
      · rcases hneq with h1 | h2
        · exact h1 rfl
        · exact h2 rfl
      · exact climbMerge_irrefl O pkKey layer tree (height + 1) (idx / 2) _ r hrest

def treeNode (O : Oracles) (pkKey : Hash32) (layer tree : Nat) (leafFn : Nat → Hash16) :
    Nat → Nat → Hash16
  | 0, idx => leafFn idx
  | h + 1, idx =>
      O.node pkKey layer h tree idx
        (treeNode O pkKey layer tree leafFn h (2 * idx))
        (treeNode O pkKey layer tree leafFn h (2 * idx + 1))

def treeAuth (O : Oracles) (pkKey : Hash32) (layer tree : Nat) (leafFn : Nat → Hash16) :
    Nat → Nat → Nat → List Hash16
  | 0, _, _ => []
  | rem + 1, h, idx =>
      let sibIdx := if idx % 2 = 0 then idx + 1 else idx - 1
      treeNode O pkKey layer tree leafFn h sibIdx ::
        treeAuth O pkKey layer tree leafFn rem (h + 1) (idx / 2)

theorem treeAuth_length (O : Oracles) (pkKey : Hash32) (layer tree : Nat) (leafFn : Nat → Hash16) :
    ∀ (rem h idx : Nat), (treeAuth O pkKey layer tree leafFn rem h idx).length = rem
  | 0, _, _ => rfl
  | rem + 1, h, idx => by simp [treeAuth, treeAuth_length O pkKey layer tree leafFn rem (h + 1) (idx / 2)]

theorem climb_treeAuth (O : Oracles) (pkKey : Hash32) (layer tree : Nat) (leafFn : Nat → Hash16) :
    ∀ (rem h idx : Nat),
      climbMerkle O pkKey layer tree h idx
        (treeNode O pkKey layer tree leafFn h idx)
        (treeAuth O pkKey layer tree leafFn rem h idx) =
      treeNode O pkKey layer tree leafFn (h + rem) (idx / (2 ^ rem))
  | 0, h, idx => by simp [treeAuth, climbMerkle]
  | rem + 1, h, idx => by
      simp only [treeAuth, climbMerkle]
      have hpar :
          (if idx % 2 = 0 then
              O.node pkKey layer h tree (idx / 2)
                (treeNode O pkKey layer tree leafFn h idx)
                (treeNode O pkKey layer tree leafFn h (if idx % 2 = 0 then idx + 1 else idx - 1))
           else
              O.node pkKey layer h tree (idx / 2)
                (treeNode O pkKey layer tree leafFn h (if idx % 2 = 0 then idx + 1 else idx - 1))
                (treeNode O pkKey layer tree leafFn h idx)) =
          treeNode O pkKey layer tree leafFn (h + 1) (idx / 2) := by
        by_cases hev : idx % 2 = 0
        · rw [ite_eq_left_iff.mpr (fun hn => absurd hev hn)]
          rw [ite_eq_left_iff.mpr (fun hn => absurd hev hn)]
          have h2 : 2 * (idx / 2) = idx := by omega
          simp only [treeNode, h2]
        · rw [ite_eq_right_iff.mpr (fun hn => absurd hn hev)]
          rw [ite_eq_right_iff.mpr (fun hn => absurd hn hev)]
          have h2 : 2 * (idx / 2) = idx - 1 := by omega
          have h21 : idx - 1 + 1 = idx := by omega
          simp only [treeNode, h2, h21]
      rw [hpar]
      have ih := climb_treeAuth O pkKey layer tree leafFn rem (h + 1) (idx / 2)
      have hh : h + 1 + rem = h + (rem + 1) := by omega
      have hdiv : (idx / 2) / (2 ^ rem) = idx / (2 ^ (rem + 1)) := by
        rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
      rw [hh, hdiv] at ih
      exact ih

/-! ## Section 4: Events at One Winternitz Address (with Single-Compression L-tree Fold Merge) -/

theorem wots_same_value_event (O : Oracles) (pkKey : Hash32)
    (layer tree leaf : Nat) (x : Hash16) (sks sig : List Hash16)
    (hlen_sig : sig.length = 24) (hlen_sk : sks.length = 24)
    (hne : sig ≠ wotsSignElems O pkKey layer tree leaf (encodeChecksum x) sks)
    (htops : wotsVerifyTops O pkKey layer tree leaf (encodeChecksum x) sig =
             wotsHonestTops O pkKey layer tree leaf sks) :
    ∃ (c : Nat) (e : Hash16) (dh : Nat) (skc : Hash16),
      sig[c]? = some e ∧ (encodeChecksum x)[c]? = some dh ∧ sks[c]? = some skc ∧
      e ≠ walkChain O pkKey layer c tree leaf 0 (63 - dh) skc ∧
      walkChain O pkKey layer c tree leaf (63 - dh) dh e =
        walkChain O pkKey layer c tree leaf 0 63 skc := by
  have hvl : (encodeChecksum x).length = 24 := encodeChecksum_length x
  have hlen_hon : (wotsSignElems O pkKey layer tree leaf (encodeChecksum x) sks).length = 24 := by
    simp [wotsSignElems, hvl]
  have hex : ∃ (c : Nat) (_ : c < 24),
      sig[c]?.getD 0 ≠ (wotsSignElems O pkKey layer tree leaf (encodeChecksum x) sks)[c]?.getD 0 := by
    apply Classical.byContradiction
    intro hno; apply hne
    apply List.ext_getElem (by omega)
    intro i hi1 hi2
    have hiv : i < 24 := by omega
    apply Classical.byContradiction
    intro hne_i
    apply hno
    refine ⟨i, hiv, ?_⟩
    simp only [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2, Option.getD_some]
    exact hne_i
  rcases hex with ⟨c, hc, hdiff_c⟩
  have hcv : c < (encodeChecksum x).length := by omega
  have hcs : c < sks.length := by omega
  have hcg : c < sig.length := by omega
  have hidx := congrArg (fun l => l[c]?.getD 0) htops
  unfold wotsVerifyTops wotsHonestTops at hidx
  rw [List.getElem?_map, List.getElem?_range hcv, List.getElem?_map, List.getElem?_range hcs] at hidx
  simp only [Option.map_some, Option.getD_some, List.getElem?_eq_getElem hcv] at hidx
  have hhon_c : (wotsSignElems O pkKey layer tree leaf (encodeChecksum x) sks)[c]?.getD 0 =
      walkChain O pkKey layer c tree leaf 0 (63 - (encodeChecksum x)[c]'hcv) (sks[c]?.getD 0) := by
    unfold wotsSignElems
    rw [List.getElem?_map, List.getElem?_range hcv]
    simp only [Option.map_some, Option.getD_some, List.getElem?_eq_getElem hcv]
  rw [hhon_c] at hdiff_c
  refine ⟨c, sig[c]?.getD 0, (encodeChecksum x)[c]'hcv, sks[c]?.getD 0, ?_,
    List.getElem?_eq_getElem hcv, ?_, hdiff_c, hidx⟩
  · rw [List.getElem?_eq_getElem hcg]; rfl
  · rw [List.getElem?_eq_getElem hcs]; rfl

theorem wots_diff_value_event (O : Oracles) (pkKey : Hash32)
    (layer tree leaf : Nat) (sks : List Hash16) (xH xS : Hash16) (sig : List Hash16)
    (hlen_sk : sks.length = 24) (hlen_sig : sig.length = 24) (hne_x : xS ≠ xH)
    (htops : wotsVerifyTops O pkKey layer tree leaf (encodeChecksum xS) sig =
             wotsHonestTops O pkKey layer tree leaf sks) :
    ∃ (c : Nat) (e : Hash16) (ds dh : Nat) (skc : Hash16),
      sig[c]? = some e ∧
      (encodeChecksum xS)[c]? = some ds ∧
      (encodeChecksum xH)[c]? = some dh ∧
      sks[c]? = some skc ∧
      63 - ds < 63 - dh ∧
      walkChain O pkKey layer c tree leaf (63 - ds) ds e =
        walkChain O pkKey layer c tree leaf 0 63 skc := by
  rcases encodeChecksum_no_forward_forge xH xS hne_x with ⟨c, hc, hlt⟩
  have hcS : c < (encodeChecksum xS).length := by rw [encodeChecksum_length]; exact hc
  have hcH : c < (encodeChecksum xH).length := by rw [encodeChecksum_length]; exact hc
  have hcK : c < sks.length := by omega
  have hcG : c < sig.length := by omega
  have hidx := congrArg (fun l => l[c]?.getD 0) htops
  unfold wotsVerifyTops wotsHonestTops at hidx
  rw [List.getElem?_map, List.getElem?_range hcS, List.getElem?_map, List.getElem?_range hcK] at hidx
  simp only [Option.map_some, Option.getD_some, List.getElem?_eq_getElem hcS] at hidx
  refine ⟨c, sig[c]?.getD 0, (encodeChecksum xS)[c]'hcS, (encodeChecksum xH)[c]'hcH,
    sks[c]?.getD 0, ?_, List.getElem?_eq_getElem hcS, List.getElem?_eq_getElem hcH, ?_, hlt, hidx⟩
  · rw [List.getElem?_eq_getElem hcG]; rfl
  · rw [List.getElem?_eq_getElem hcK]; rfl

/-- Exact hidden-state recovery at a Winternitz address: the forged signed value `xS` differs
    from the honest value `xH`, and at some chain `c` the forged element sits strictly below
    the honest released position (`63 - ds < 63 - dh`) and equals the exact earlier honest
    chain state `walkChain 0 (63 - ds) skc` (requiring no compression collision at all). -/
def EarlierHonestState (O : Oracles) (pkKey : Hash32) (layer tr lf : Nat)
    (sks : List Hash16) (xH xS : Hash16) (sig : List Hash16) : Prop :=
  xS ≠ xH ∧ ∃ (c : Nat) (e : Hash16) (ds dh : Nat) (skc : Hash16),
    sig[c]? = some e ∧
    (encodeChecksum xS)[c]? = some ds ∧
    (encodeChecksum xH)[c]? = some dh ∧
    sks[c]? = some skc ∧
    63 - ds < 63 - dh ∧
    e = walkChain O pkKey layer c tr lf 0 (63 - ds) skc

theorem earlierHonestState_honest_false (O : Oracles) (pkKey : Hash32) (layer tr lf : Nat)
    (sks : List Hash16) (x : Hash16) (sig : List Hash16) :
    ¬ EarlierHonestState O pkKey layer tr lf sks x x sig :=
  fun ⟨hne, _⟩ => hne rfl

/-- Events at one Winternitz address, cleanly separated into single-compression differing-input
    merges versus exact hidden-state recovery (`EarlierHonestState`):
    (a) a definite single-compression `FoldTreeMerge` in the 24-leaf `WOTS_OTK_NODE` L-tree;
    (b) a definite single-compression `ChainMerge` on `O.chainStep` where a forged element at
        position `63 - ds` merges into the honest chain at some concrete step `pos ∈ [63 - ds, 62]`;
    (c) `EarlierHonestState` (`xS ≠ xH` with exact recovery of an unreleased honest chain state). -/
def WotsEvent (O : Oracles) (pkKey : Hash32) (layer tr lf : Nat)
    (sks : List Hash16) (xH xS : Hash16) (sig : List Hash16) : Prop :=
  FoldTreeMerge (fun h idx l r => O.wotsOtkNode pkKey layer h tr lf idx l r) 24 0
      (wotsVerifyTops O pkKey layer tr lf (encodeChecksum xS) sig)
      (wotsHonestTops O pkKey layer tr lf sks)
  ∨ (∃ (c : Nat) (e : Hash16) (ds : Nat) (skc : Hash16),
        sig[c]? = some e ∧
        (encodeChecksum xS)[c]? = some ds ∧
        sks[c]? = some skc ∧
        ChainMerge O pkKey layer c tr lf (63 - ds) ds e
          (walkChain O pkKey layer c tr lf 0 (63 - ds) skc))
  ∨ EarlierHonestState O pkKey layer tr lf sks xH xS sig

theorem wots_event_of_equal_leaf (O : Oracles) (pkKey : Hash32) (layer tr lf : Nat)
    (sks : List Hash16) (xH xS : Hash16) (sig : List Hash16)
    (hlen_sk : sks.length = 24) (hlen_sig : sig.length = 24)
    (hdiff : xS ≠ xH ∨ sig ≠ wotsSignElems O pkKey layer tr lf (encodeChecksum xH) sks)
    (hotk : wotsOtk O pkKey layer tr lf (wotsVerifyTops O pkKey layer tr lf (encodeChecksum xS) sig) =
            wotsOtk O pkKey layer tr lf (wotsHonestTops O pkKey layer tr lf sks)) :
    WotsEvent O pkKey layer tr lf sks xH xS sig := by
  unfold WotsEvent
  by_cases htops : wotsVerifyTops O pkKey layer tr lf (encodeChecksum xS) sig =
                   wotsHonestTops O pkKey layer tr lf sks
  · by_cases hx : xS = xH
    · right; left
      have hne : sig ≠ wotsSignElems O pkKey layer tr lf (encodeChecksum xH) sks := by
        rcases hdiff with h1 | h2
        · exact False.elim (h1 hx)
        · exact h2
      rw [hx] at htops
      rcases wots_same_value_event O pkKey layer tr lf xH sks sig hlen_sig hlen_sk hne htops
        with ⟨c, e, dh, skc, hs, hv, hk, hne_e, hwalk⟩
      have hc : c < (encodeChecksum xH).length := lt_length_of_getElem?_eq_some _ _ _ hv
      have hbd : dh ≤ 63 := by
        have hb := encodeChecksum_bound xH c hc
        rw [List.getElem?_eq_getElem hc] at hv
        rw [← Option.some.inj hv]; exact hb
      have hsplit := walkChain_add O pkKey layer c tr lf (63 - dh) dh 0 skc
      have h0 : 0 + (63 - dh) = 63 - dh := Nat.zero_add _
      have h63 : (63 - dh) + dh = 63 := Nat.sub_add_cancel hbd
      rw [h0, h63] at hsplit
      have hcm := walkChain_merge O pkKey layer c tr lf (63 - dh) dh e
        (walkChain O pkKey layer c tr lf 0 (63 - dh) skc) hne_e (hwalk.trans hsplit.symm)
      rw [hx]
      exact ⟨c, e, dh, skc, hs, hv, hk, hcm⟩
    · rcases wots_diff_value_event O pkKey layer tr lf sks xH xS sig hlen_sk hlen_sig hx htops
        with ⟨c, e, ds, dh, skc, hs, hvS, hvH, hk, hlt, hwalk⟩
      by_cases he : e = walkChain O pkKey layer c tr lf 0 (63 - ds) skc
      · right; right
        exact ⟨hx, c, e, ds, dh, skc, hs, hvS, hvH, hk, hlt, he⟩
      · right; left
        have hc : c < (encodeChecksum xS).length := lt_length_of_getElem?_eq_some _ _ _ hvS
        have hbd : ds ≤ 63 := by
          have hb := encodeChecksum_bound xS c hc
          rw [List.getElem?_eq_getElem hc] at hvS
          rw [← Option.some.inj hvS]; exact hb
        have hsplit := walkChain_add O pkKey layer c tr lf (63 - ds) ds 0 skc
        have h0 : 0 + (63 - ds) = 63 - ds := Nat.zero_add _
        have h63 : (63 - ds) + ds = 63 := Nat.sub_add_cancel hbd
        rw [h0, h63] at hsplit
        have hcm := walkChain_merge O pkKey layer c tr lf (63 - ds) ds e
          (walkChain O pkKey layer c tr lf 0 (63 - ds) skc) he (hwalk.trans hsplit.symm)
        exact ⟨c, e, ds, skc, hs, hvS, hk, hcm⟩
  · left
    have hl1 : (wotsVerifyTops O pkKey layer tr lf (encodeChecksum xS) sig).length = 24 := by
      simp [wotsVerifyTops, encodeChecksum_length]
    have hl2 : (wotsHonestTops O pkKey layer tr lf sks).length = 24 := by
      simp [wotsHonestTops, hlen_sk]
    have hm := foldTree_merge (fun h idx l r => O.wotsOtkNode pkKey layer h tr lf idx l r)
      (wotsVerifyTops O pkKey layer tr lf (encodeChecksum xS) sig)
      (wotsHonestTops O pkKey layer tr lf sks)
      (by rw [hl1, hl2]) htops hotk
    rw [hl1] at hm
    exact hm

/-- Regression: the honest Winternitz signature of the honest value triggers no `WotsEvent`. -/
theorem wotsEvent_honest_false (O : Oracles) (pkKey : Hash32) (layer tr lf : Nat)
    (sks : List Hash16) (x : Hash16) (hlen_sk : sks.length = 24) :
    ¬ WotsEvent O pkKey layer tr lf sks x x
        (wotsSignElems O pkKey layer tr lf (encodeChecksum x) sks) := by
  unfold WotsEvent
  intro h
  have hcomp := wots_layer_complete O pkKey layer tr lf x sks hlen_sk
  rcases h with hfold | ⟨c, e, ds, skc, hs, hv, hk, hcm⟩ | ⟨hne, _⟩
  · rw [hcomp] at hfold
    exact foldTreeMerge_irrefl _ 24 0 _ hfold
  · have hc : c < (encodeChecksum x).length := lt_length_of_getElem?_eq_some _ _ _ hv
    unfold wotsSignElems at hs
    rw [List.getElem?_map, List.getElem?_range hc] at hs
    simp only [Option.map_some, Option.some.injEq, hv, hk, Option.getD_some] at hs
    rw [← hs] at hcm
    exact chainMerge_irrefl O pkKey layer c tr lf (63 - ds) ds _ hcm
  · exact hne rfl

/-! ## Section 5: The Hypertree -/

def verifyHypertree (P : Params) (O : Oracles) (pkKey : Hash32)
    (leafJ : Nat) (curRoot : Hash16)
    (htWots htAuth : List (List Hash16)) : Nat → Nat → Hash16
  | 0, _ => curRoot
  | rem + 1, layer =>
      let hl := P.hL layer
      let lf := leafJ % (2 ^ hl)
      let tr := leafJ / (2 ^ hl)
      let v  := encodeChecksum curRoot
      let tops := wotsVerifyTops O pkKey layer tr lf v (htWots[layer]?.getD [])
      let leafNode := wotsOtk O pkKey layer tr lf tops
      let nextRoot := climbMerkle O pkKey layer tr 0 lf leafNode (htAuth[layer]?.getD [])
      verifyHypertree P O pkKey tr nextRoot htWots htAuth rem (layer + 1)

structure HonestHt (P : Params) (O : Oracles) (pkKey : Hash32) where
  wotsSk   : Nat → Nat → Nat → List Hash16
  authPath : Nat → Nat → Nat → List Hash16
  treeRoot : Nat → Nat → Hash16
  sk_len   : ∀ l tr lf, (wotsSk l tr lf).length = 24
  auth_len : ∀ l tr lf, (authPath l tr lf).length = P.hL l
  climb_ok : ∀ l tr lf, lf < 2 ^ P.hL l →
    climbMerkle O pkKey l tr 0 lf
      (wotsOtk O pkKey l tr lf (wotsHonestTops O pkKey l tr lf (wotsSk l tr lf)))
      (authPath l tr lf) = treeRoot l tr

/-- Definite-valued hypertree event along the path of `leafJ`, comparing `sig`'s hypertree values
    against the honest fixture `H` layer by layer. -/
def HtEvent (P : Params) (O : Oracles) (pkKey : Hash32) (H : HonestHt P O pkKey)
    (htWots htAuth : List (List Hash16)) : Nat → Nat → Nat → Hash16 → Hash16 → Prop
  | 0, _, _, _, _ => False
  | rem + 1, layer, leafJ, honCur, curRoot =>
      let hl := P.hL layer
      let lf := leafJ % (2 ^ hl)
      let tr := leafJ / (2 ^ hl)
      let wL := htWots[layer]?.getD []
      let aL := htAuth[layer]?.getD []
      let leafS := wotsOtk O pkKey layer tr lf
        (wotsVerifyTops O pkKey layer tr lf (encodeChecksum curRoot) wL)
      let leafH := wotsOtk O pkKey layer tr lf
        (wotsHonestTops O pkKey layer tr lf (H.wotsSk layer tr lf))
      let nextRoot := climbMerkle O pkKey layer tr 0 lf leafS aL
      WotsEvent O pkKey layer tr lf (H.wotsSk layer tr lf) honCur curRoot wL ∨
      ClimbMerge O pkKey layer tr 0 lf leafS aL leafH (H.authPath layer tr lf) ∨
      HtEvent P O pkKey H htWots htAuth rem (layer + 1) tr (H.treeRoot layer tr) nextRoot

theorem verifyHypertree_event (P : Params) (O : Oracles) (pkKey : Hash32)
    (H : HonestHt P O pkKey) (htWots htAuth : List (List Hash16)) :
    ∀ (rem layer leafJ : Nat) (honCur curRoot : Hash16),
      (∀ l, layer ≤ l → l < layer + rem → (htWots[l]?.getD []).length = 24) →
      (∀ l, layer ≤ l → l < layer + rem → (htAuth[l]?.getD []).length = P.hL l) →
      verifyHypertree P O pkKey leafJ curRoot htWots htAuth rem layer =
        (if rem = 0 then honCur
         else H.treeRoot (layer + rem - 1)
                (leafJ / (2 ^ ((List.range rem).foldl (fun acc j => acc + P.hL (layer + j)) 0)))) →
      (curRoot ≠ honCur ∨
        ∃ l, layer ≤ l ∧ l < layer + rem ∧
          let idxL := leafJ / (2 ^ ((List.range (l - layer)).foldl (fun acc j => acc + P.hL (layer + j)) 0))
          let trL  := idxL / (2 ^ P.hL l)
          let lfL  := idxL % (2 ^ P.hL l)
          htAuth[l]?.getD [] ≠ H.authPath l trL lfL ∨
          (l = layer ∧ htWots[l]?.getD [] ≠
            wotsSignElems O pkKey l trL lfL (encodeChecksum honCur) (H.wotsSk l trL lfL)) ∨
          (layer < l ∧ htWots[l]?.getD [] ≠
            wotsSignElems O pkKey l trL lfL (encodeChecksum (H.treeRoot (l - 1) idxL)) (H.wotsSk l trL lfL))) →
      HtEvent P O pkKey H htWots htAuth rem layer leafJ honCur curRoot
  | 0, layer, leafJ, honCur, curRoot, _, _, hEq, hDiff => by
      simp only [verifyHypertree, ite_true] at hEq
      rcases hDiff with hne | ⟨l, h1, h2, _⟩
      · exact absurd hEq hne
      · omega
  | rem + 1, layer, leafJ, honCur, curRoot, hWlen, hAlen, hEq, hDiff => by
      let hl := P.hL layer
      let lf := leafJ % (2 ^ hl)
      let tr := leafJ / (2 ^ hl)
      let wL := htWots[layer]?.getD []
      let aL := htAuth[layer]?.getD []
      let leafS := wotsOtk O pkKey layer tr lf
        (wotsVerifyTops O pkKey layer tr lf (encodeChecksum curRoot) wL)
      let leafH := wotsOtk O pkKey layer tr lf
        (wotsHonestTops O pkKey layer tr lf (H.wotsSk layer tr lf))
      let nextRoot := climbMerkle O pkKey layer tr 0 lf leafS aL
      have hfold_shift :
          (List.range (rem + 1)).foldl (fun acc j => acc + P.hL (layer + j)) 0 =
          P.hL layer + (List.range rem).foldl (fun acc j => acc + P.hL (layer + 1 + j)) 0 := by
        have hsum : ∀ (m a : Nat) (f : Nat → Nat),
            (List.range m).foldl (fun acc j => acc + f j) a =
            a + (List.range m).foldl (fun acc j => acc + f j) 0 := by
          intro m
          induction m with
          | zero => intro a f; simp
          | succ m ih =>
              intro a f
              rw [List.range_succ, List.foldl_append, List.foldl_append]
              simp only [List.foldl_cons, List.foldl_nil]
              rw [ih a f]; omega
        have hstep : ∀ m, (List.range (m + 1)).foldl (fun acc j => acc + P.hL (layer + j)) 0 =
            P.hL layer + (List.range m).foldl (fun acc j => acc + P.hL (layer + 1 + j)) 0 := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
              rw [List.range_succ, List.foldl_append, ih, List.range_succ, List.foldl_append]
              simp only [List.foldl_cons, List.foldl_nil]
              have ha : layer + (m + 1) = layer + 1 + m := by omega
              rw [ha]; omega
        exact hstep rem
      have hdiv_shift :
          leafJ / (2 ^ ((List.range (rem + 1)).foldl (fun acc j => acc + P.hL (layer + j)) 0)) =
          tr / (2 ^ ((List.range rem).foldl (fun acc j => acc + P.hL (layer + 1 + j)) 0)) := by
        rw [hfold_shift, Nat.pow_add, ← Nat.div_div_eq_div_mul]
      have hEq' : verifyHypertree P O pkKey tr nextRoot htWots htAuth rem (layer + 1) =
          (if rem = 0 then H.treeRoot layer tr
           else H.treeRoot ((layer + 1) + rem - 1)
                  (tr / (2 ^ ((List.range rem).foldl (fun acc j => acc + P.hL ((layer + 1) + j)) 0)))) := by
        simp only [verifyHypertree] at hEq
        have hne0 : rem + 1 ≠ 0 := Nat.succ_ne_zero rem
        rw [ite_eq_right_iff.mpr (fun h => absurd h hne0)] at hEq
        cases rem with
        | zero =>
            simp only [ite_true]
            simp only [List.range_succ, List.range_zero, List.nil_append, List.foldl_cons,
              List.foldl_nil, Nat.zero_add, Nat.add_zero, Nat.add_sub_cancel] at hEq
            exact hEq
        | succ r' =>
            have hne1 : r' + 1 ≠ 0 := Nat.succ_ne_zero r'
            rw [ite_eq_right_iff.mpr (fun h => absurd h hne1)]
            have hidx : layer + (r' + 1 + 1) - 1 = layer + 1 + (r' + 1) - 1 := by omega
            rw [hidx, hdiv_shift] at hEq
            exact hEq
      have hWlen' : ∀ l, layer + 1 ≤ l → l < (layer + 1) + rem → (htWots[l]?.getD []).length = 24 :=
        fun l h1 h2 => hWlen l (by omega) (by omega)
      have hAlen' : ∀ l, layer + 1 ≤ l → l < (layer + 1) + rem → (htAuth[l]?.getD []).length = P.hL l :=
        fun l h1 h2 => hAlen l (by omega) (by omega)
      unfold HtEvent
      by_cases hNext : nextRoot = H.treeRoot layer tr
      · by_cases hHere : curRoot ≠ honCur ∨
            wL ≠ wotsSignElems O pkKey layer tr lf (encodeChecksum honCur) (H.wotsSk layer tr lf) ∨
            aL ≠ H.authPath layer tr lf
        · by_cases hLeafEq : leafS = leafH
          · by_cases hAeq : aL = H.authPath layer tr lf
            · left
              have hWdiff : curRoot ≠ honCur ∨
                  wL ≠ wotsSignElems O pkKey layer tr lf (encodeChecksum honCur) (H.wotsSk layer tr lf) := by
                rcases hHere with h1 | h2 | h3
                · exact Or.inl h1
                · exact Or.inr h2
                · exact False.elim (h3 hAeq)
              exact wots_event_of_equal_leaf O pkKey layer tr lf (H.wotsSk layer tr lf) honCur curRoot wL
                (H.sk_len layer tr lf) (hWlen layer (Nat.le_refl _) (by omega)) hWdiff hLeafEq
            · right; left
              have hclimbEq : climbMerkle O pkKey layer tr 0 lf leafS aL =
                  climbMerkle O pkKey layer tr 0 lf leafH (H.authPath layer tr lf) :=
                hNext.trans (H.climb_ok layer tr lf (Nat.mod_lt leafJ (Nat.two_pow_pos (P.hL layer)))).symm
              exact climbMerkle_merge O pkKey layer tr 0 lf leafS leafH aL (H.authPath layer tr lf)
                (by rw [hAlen layer (Nat.le_refl _) (by omega), H.auth_len layer tr lf])
                (Or.inr hAeq) hclimbEq
          · right; left
            have hclimbEq : climbMerkle O pkKey layer tr 0 lf leafS aL =
                climbMerkle O pkKey layer tr 0 lf leafH (H.authPath layer tr lf) :=
              hNext.trans (H.climb_ok layer tr lf (Nat.mod_lt leafJ (Nat.two_pow_pos (P.hL layer)))).symm
            exact climbMerkle_merge O pkKey layer tr 0 lf leafS leafH aL (H.authPath layer tr lf)
              (by rw [hAlen layer (Nat.le_refl _) (by omega), H.auth_len layer tr lf])
              (Or.inl hLeafEq) hclimbEq
        · right; right
          have hCeq : curRoot = honCur := Classical.byContradiction (fun h => hHere (Or.inl h))
          have hWeq : wL = wotsSignElems O pkKey layer tr lf (encodeChecksum honCur) (H.wotsSk layer tr lf) :=
            Classical.byContradiction (fun h => hHere (Or.inr (Or.inl h)))
          have hAeq : aL = H.authPath layer tr lf :=
            Classical.byContradiction (fun h => hHere (Or.inr (Or.inr h)))
          have hUpper : ∃ l, layer + 1 ≤ l ∧ l < (layer + 1) + rem ∧
              let idxL := tr / (2 ^ ((List.range (l - (layer + 1))).foldl (fun acc j => acc + P.hL ((layer + 1) + j)) 0))
              let trL  := idxL / (2 ^ P.hL l)
              let lfL  := idxL % (2 ^ P.hL l)
              htAuth[l]?.getD [] ≠ H.authPath l trL lfL ∨
              (l = layer + 1 ∧ htWots[l]?.getD [] ≠
                wotsSignElems O pkKey l trL lfL (encodeChecksum (H.treeRoot layer tr)) (H.wotsSk l trL lfL)) ∨
              (layer + 1 < l ∧ htWots[l]?.getD [] ≠
                wotsSignElems O pkKey l trL lfL (encodeChecksum (H.treeRoot (l - 1) idxL)) (H.wotsSk l trL lfL)) := by
            rcases hDiff with hne | ⟨l, hge, hlt, hbd⟩
            · exact False.elim (hne hCeq)
            · by_cases hll : l = layer
              · subst hll
                simp only [Nat.sub_self, List.range_zero, List.foldl_nil, Nat.pow_zero, Nat.div_one] at hbd
                rcases hbd with h1 | ⟨_, h2⟩ | ⟨h3, _⟩
                · exact False.elim (h1 hAeq)
                · exact False.elim (h2 hWeq)
                · omega
              · have hl1 : layer + 1 ≤ l := by omega
                have hsub : l - layer = (l - (layer + 1)) + 1 := by omega
                have hfold_l :
                    (List.range (l - layer)).foldl (fun acc j => acc + P.hL (layer + j)) 0 =
                    P.hL layer + (List.range (l - (layer + 1))).foldl (fun acc j => acc + P.hL (layer + 1 + j)) 0 := by
                  rw [hsub]
                  have hstep : ∀ m, (List.range (m + 1)).foldl (fun acc j => acc + P.hL (layer + j)) 0 =
                      P.hL layer + (List.range m).foldl (fun acc j => acc + P.hL (layer + 1 + j)) 0 := by
                    intro m
                    induction m with
                    | zero => simp
                    | succ m ih =>
                        rw [List.range_succ, List.foldl_append, ih, List.range_succ, List.foldl_append]
                        simp only [List.foldl_cons, List.foldl_nil]
                        have ha : layer + (m + 1) = layer + 1 + m := by omega
                        rw [ha]; omega
                  exact hstep (l - (layer + 1))
                have hidx_eq :
                    leafJ / (2 ^ ((List.range (l - layer)).foldl (fun acc j => acc + P.hL (layer + j)) 0)) =
                    tr / (2 ^ ((List.range (l - (layer + 1))).foldl (fun acc j => acc + P.hL ((layer + 1) + j)) 0)) := by
                  rw [hfold_l, Nat.pow_add, ← Nat.div_div_eq_div_mul]
                refine ⟨l, hl1, by omega, ?_⟩
                dsimp only at hbd ⊢
                rw [hidx_eq] at hbd
                rcases hbd with h1 | ⟨h2, _⟩ | ⟨_, h3⟩
                · exact Or.inl h1
                · omega
                · by_cases hl1eq : l = layer + 1
                  · right; left
                    refine ⟨hl1eq, ?_⟩
                    have hlm1 : l - 1 = layer := by omega
                    have hzero : l - (layer + 1) = 0 := by omega
                    rw [hlm1, hzero] at h3
                    simp only [List.range_zero, List.foldl_nil, Nat.pow_zero, Nat.div_one] at h3
                    rw [hzero]
                    simp only [List.range_zero, List.foldl_nil, Nat.pow_zero, Nat.div_one]
                    exact h3
                  · right; right
                    exact ⟨by omega, h3⟩
          exact verifyHypertree_event P O pkKey H htWots htAuth rem (layer + 1) tr
            (H.treeRoot layer tr) nextRoot hWlen' hAlen' hEq' (Or.inr hUpper)
      · right; right
        exact verifyHypertree_event P O pkKey H htWots htAuth rem (layer + 1) tr
          (H.treeRoot layer tr) nextRoot hWlen' hAlen' hEq' (Or.inl hNext)

theorem honest_hypertree_complete (P : Params) (O : Oracles) (pkKey : Hash32)
    (H : HonestHt P O pkKey) (htWots htAuth : List (List Hash16)) :
    ∀ (rem layer leafJ : Nat) (honCur : Hash16),
      (∀ l, layer ≤ l → l < layer + rem →
        let idxL := leafJ / (2 ^ ((List.range (l - layer)).foldl (fun acc j => acc + P.hL (layer + j)) 0))
        let trL  := idxL / (2 ^ P.hL l)
        let lfL  := idxL % (2 ^ P.hL l)
        htAuth[l]?.getD [] = H.authPath l trL lfL ∧
        (l = layer → htWots[l]?.getD [] =
          wotsSignElems O pkKey l trL lfL (encodeChecksum honCur) (H.wotsSk l trL lfL)) ∧
        (layer < l → htWots[l]?.getD [] =
          wotsSignElems O pkKey l trL lfL (encodeChecksum (H.treeRoot (l - 1) idxL)) (H.wotsSk l trL lfL))) →
      verifyHypertree P O pkKey leafJ honCur htWots htAuth rem layer =
        (if rem = 0 then honCur
         else H.treeRoot (layer + rem - 1)
                (leafJ / (2 ^ ((List.range rem).foldl (fun acc j => acc + P.hL (layer + j)) 0))))
  | 0, _, _, honCur, _ => by simp [verifyHypertree]
  | rem + 1, layer, leafJ, honCur, hHon => by
      simp only [verifyHypertree]
      have h0 := hHon layer (Nat.le_refl _) (by omega)
      simp only [Nat.sub_self, List.range_zero, List.foldl_nil, Nat.pow_zero, Nat.div_one] at h0
      rcases h0 with ⟨hA0, hW0, _⟩
      have hW := hW0 trivial
      rw [hW, hA0]
      rw [wots_layer_complete O pkKey layer (leafJ / (2 ^ P.hL layer)) (leafJ % (2 ^ P.hL layer))
        honCur (H.wotsSk layer _ _) (H.sk_len layer _ _)]
      rw [H.climb_ok layer (leafJ / (2 ^ P.hL layer)) (leafJ % (2 ^ P.hL layer))
        (Nat.mod_lt leafJ (Nat.two_pow_pos (P.hL layer)))]
      have hNext : ∀ l, layer + 1 ≤ l → l < (layer + 1) + rem →
          let idxL := (leafJ / (2 ^ P.hL layer)) / (2 ^ ((List.range (l - (layer + 1))).foldl (fun acc j => acc + P.hL ((layer + 1) + j)) 0))
          let trL  := idxL / (2 ^ P.hL l)
          let lfL  := idxL % (2 ^ P.hL l)
          htAuth[l]?.getD [] = H.authPath l trL lfL ∧
          (l = layer + 1 → htWots[l]?.getD [] =
            wotsSignElems O pkKey l trL lfL (encodeChecksum (H.treeRoot layer (leafJ / (2 ^ P.hL layer)))) (H.wotsSk l trL lfL)) ∧
          (layer + 1 < l → htWots[l]?.getD [] =
            wotsSignElems O pkKey l trL lfL (encodeChecksum (H.treeRoot (l - 1) idxL)) (H.wotsSk l trL lfL)) := by
        intro l hge hlt
        have hstep_l :
            (List.range (l - layer)).foldl (fun acc j => acc + P.hL (layer + j)) 0 =
            P.hL layer + (List.range (l - (layer + 1))).foldl (fun acc j => acc + P.hL (layer + 1 + j)) 0 := by
          have hsub : l - layer = (l - (layer + 1)) + 1 := by omega
          rw [hsub]
          have hst : ∀ m, (List.range (m + 1)).foldl (fun acc j => acc + P.hL (layer + j)) 0 =
              P.hL layer + (List.range m).foldl (fun acc j => acc + P.hL (layer + 1 + j)) 0 := by
            intro m
            induction m with
            | zero => simp
            | succ m ih =>
                rw [List.range_succ, List.foldl_append, ih, List.range_succ, List.foldl_append]
                simp only [List.foldl_cons, List.foldl_nil]
                have ha : layer + (m + 1) = layer + 1 + m := by omega
                rw [ha]; omega
          exact hst (l - (layer + 1))
        have hidx_eq :
            leafJ / (2 ^ ((List.range (l - layer)).foldl (fun acc j => acc + P.hL (layer + j)) 0)) =
            (leafJ / (2 ^ P.hL layer)) / (2 ^ ((List.range (l - (layer + 1))).foldl (fun acc j => acc + P.hL ((layer + 1) + j)) 0)) := by
          rw [hstep_l, Nat.pow_add, ← Nat.div_div_eq_div_mul]
        have hl := hHon l (by omega) (by omega)
        dsimp only at hl ⊢
        rw [hidx_eq] at hl
        rcases hl with ⟨hAl, _, hWpos⟩
        refine ⟨hAl, ?_, ?_⟩
        · intro heq1
          have h := hWpos (by omega)
          have hlm1 : l - 1 = layer := by omega
          have hzero : l - (layer + 1) = 0 := by omega
          rw [hlm1, hzero] at h
          simp only [List.range_zero, List.foldl_nil, Nat.pow_zero, Nat.div_one] at h
          rw [hzero]
          simp only [List.range_zero, List.foldl_nil, Nat.pow_zero, Nat.div_one]
          exact h
        · intro hgt1
          exact hWpos (by omega)
      have ih := honest_hypertree_complete P O pkKey H htWots htAuth rem (layer + 1)
        (leafJ / (2 ^ P.hL layer)) (H.treeRoot layer (leafJ / (2 ^ P.hL layer))) hNext
      rw [ih]
      have hne0 : rem + 1 ≠ 0 := Nat.succ_ne_zero rem
      rw [ite_eq_right_iff.mpr (fun h => absurd h hne0)]
      cases rem with
      | zero =>
          simp only [ite_true, List.range_succ, List.range_zero, List.nil_append, List.foldl_cons,
            List.foldl_nil, Nat.zero_add, Nat.add_zero, Nat.add_sub_cancel]
      | succ r' =>
          have hne1 : r' + 1 ≠ 0 := Nat.succ_ne_zero r'
          rw [ite_eq_right_iff.mpr (fun h => absurd h hne1)]
          have hfold_shift :
              (List.range (r' + 1 + 1)).foldl (fun acc j => acc + P.hL (layer + j)) 0 =
              P.hL layer + (List.range (r' + 1)).foldl (fun acc j => acc + P.hL (layer + 1 + j)) 0 := by
            have hst : ∀ m, (List.range (m + 1)).foldl (fun acc j => acc + P.hL (layer + j)) 0 =
                P.hL layer + (List.range m).foldl (fun acc j => acc + P.hL (layer + 1 + j)) 0 := by
              intro m
              induction m with
              | zero => simp
              | succ m ih =>
                  rw [List.range_succ, List.foldl_append, ih, List.range_succ, List.foldl_append]
                  simp only [List.foldl_cons, List.foldl_nil]
                  have ha : layer + (m + 1) = layer + 1 + m := by omega
                  rw [ha]; omega
            exact hst (r' + 1)
          have hdiv :
              leafJ / (2 ^ ((List.range (r' + 1 + 1)).foldl (fun acc j => acc + P.hL (layer + j)) 0)) =
              (leafJ / (2 ^ P.hL layer)) / (2 ^ ((List.range (r' + 1)).foldl (fun acc j => acc + P.hL ((layer + 1) + j)) 0)) := by
            rw [hfold_shift, Nat.pow_add, ← Nat.div_div_eq_div_mul]
          have hidx : layer + 1 + (r' + 1) - 1 = layer + (r' + 1 + 1) - 1 := by omega
          rw [hdiv, hidx]

/-- Regression: the honest hypertree path triggers no `HtEvent`. -/
theorem htEvent_honest_false (P : Params) (O : Oracles) (pkKey : Hash32)
    (H : HonestHt P O pkKey) (htWots htAuth : List (List Hash16)) :
    ∀ (rem layer leafJ : Nat) (honCur : Hash16),
      (∀ l, layer ≤ l → l < layer + rem →
        let idxL := leafJ / (2 ^ ((List.range (l - layer)).foldl (fun acc j => acc + P.hL (layer + j)) 0))
        let trL  := idxL / (2 ^ P.hL l)
        let lfL  := idxL % (2 ^ P.hL l)
        htAuth[l]?.getD [] = H.authPath l trL lfL ∧
        (l = layer → htWots[l]?.getD [] =
          wotsSignElems O pkKey l trL lfL (encodeChecksum honCur) (H.wotsSk l trL lfL)) ∧
        (layer < l → htWots[l]?.getD [] =
          wotsSignElems O pkKey l trL lfL (encodeChecksum (H.treeRoot (l - 1) idxL)) (H.wotsSk l trL lfL))) →
      ¬ HtEvent P O pkKey H htWots htAuth rem layer leafJ honCur honCur
  | 0, _, _, _, _ => fun h => h
  | rem + 1, layer, leafJ, honCur, hHon => by
      intro hEv
      unfold HtEvent at hEv
      have h0 := hHon layer (Nat.le_refl _) (by omega)
      simp only [Nat.sub_self, List.range_zero, List.foldl_nil, Nat.pow_zero, Nat.div_one] at h0
      rcases h0 with ⟨hA0, hW0, _⟩
      have hW := hW0 trivial
      have hcomp := wots_layer_complete O pkKey layer (leafJ / (2 ^ P.hL layer))
        (leafJ % (2 ^ P.hL layer)) honCur
        (H.wotsSk layer (leafJ / (2 ^ P.hL layer)) (leafJ % (2 ^ P.hL layer)))
        (H.sk_len layer (leafJ / (2 ^ P.hL layer)) (leafJ % (2 ^ P.hL layer)))
      rcases hEv with hWev | hMev | hRec
      · rw [hW] at hWev
        exact wotsEvent_honest_false O pkKey layer _ _ _ honCur (H.sk_len layer _ _) hWev
      · rw [hW, hA0, hcomp] at hMev
        exact climbMerge_irrefl O pkKey layer _ 0 _ _ _ hMev
      · rw [hW, hA0, hcomp, H.climb_ok layer _ _ (Nat.mod_lt leafJ (Nat.two_pow_pos (P.hL layer)))] at hRec
        have hNext : ∀ l, layer + 1 ≤ l → l < (layer + 1) + rem →
            let idxL := (leafJ / (2 ^ P.hL layer)) / (2 ^ ((List.range (l - (layer + 1))).foldl (fun acc j => acc + P.hL ((layer + 1) + j)) 0))
            let trL  := idxL / (2 ^ P.hL l)
            let lfL  := idxL % (2 ^ P.hL l)
            htAuth[l]?.getD [] = H.authPath l trL lfL ∧
            (l = layer + 1 → htWots[l]?.getD [] =
              wotsSignElems O pkKey l trL lfL (encodeChecksum (H.treeRoot layer (leafJ / (2 ^ P.hL layer)))) (H.wotsSk l trL lfL)) ∧
            (layer + 1 < l → htWots[l]?.getD [] =
              wotsSignElems O pkKey l trL lfL (encodeChecksum (H.treeRoot (l - 1) idxL)) (H.wotsSk l trL lfL)) := by
          intro l hge hlt
          have hstep_l :
              (List.range (l - layer)).foldl (fun acc j => acc + P.hL (layer + j)) 0 =
              P.hL layer + (List.range (l - (layer + 1))).foldl (fun acc j => acc + P.hL (layer + 1 + j)) 0 := by
            have hsub : l - layer = (l - (layer + 1)) + 1 := by omega
            rw [hsub]
            have hst : ∀ m, (List.range (m + 1)).foldl (fun acc j => acc + P.hL (layer + j)) 0 =
                P.hL layer + (List.range m).foldl (fun acc j => acc + P.hL (layer + 1 + j)) 0 := by
              intro m
              induction m with
              | zero => simp
              | succ m ih =>
                  rw [List.range_succ, List.foldl_append, ih, List.range_succ, List.foldl_append]
                  simp only [List.foldl_cons, List.foldl_nil]
                  have ha : layer + (m + 1) = layer + 1 + m := by omega
                  rw [ha]; omega
            exact hst (l - (layer + 1))
          have hidx_eq :
              leafJ / (2 ^ ((List.range (l - layer)).foldl (fun acc j => acc + P.hL (layer + j)) 0)) =
              (leafJ / (2 ^ P.hL layer)) / (2 ^ ((List.range (l - (layer + 1))).foldl (fun acc j => acc + P.hL ((layer + 1) + j)) 0)) := by
            rw [hstep_l, Nat.pow_add, ← Nat.div_div_eq_div_mul]
          have hl := hHon l (by omega) (by omega)
          dsimp only at hl ⊢
          rw [hidx_eq] at hl
          rcases hl with ⟨hAl, _, hWpos⟩
          refine ⟨hAl, ?_, ?_⟩
          · intro heq1
            have h := hWpos (by omega)
            have hlm1 : l - 1 = layer := by omega
            have hzero : l - (layer + 1) = 0 := by omega
            rw [hlm1, hzero] at h
            simp only [List.range_zero, List.foldl_nil, Nat.pow_zero, Nat.div_one] at h
            rw [hzero]
            simp only [List.range_zero, List.foldl_nil, Nat.pow_zero, Nat.div_one]
            exact h
          · intro hgt1
            exact hWpos (by omega)
        exact htEvent_honest_false P O pkKey H htWots htAuth rem (layer + 1)
          (leafJ / (2 ^ P.hL layer)) (H.treeRoot layer (leafJ / (2 ^ P.hL layer))) hNext hRec

/-- Construct the honest hypertree fixture from any secret-key assignment. -/
def honestHtOfSecrets (P : Params) (O : Oracles) (pkKey : Hash32)
    (sk : Nat → Nat → Nat → Nat → Hash16) : HonestHt P O pkKey where
  wotsSk := fun l tr lf => (List.range 24).map (sk l tr lf)
  authPath := fun l tr lf =>
    treeAuth O pkKey l tr
      (fun i => wotsOtk O pkKey l tr i (wotsHonestTops O pkKey l tr i ((List.range 24).map (sk l tr i))))
      (P.hL l) 0 lf
  treeRoot := fun l tr =>
    treeNode O pkKey l tr
      (fun i => wotsOtk O pkKey l tr i (wotsHonestTops O pkKey l tr i ((List.range 24).map (sk l tr i))))
      (P.hL l) 0
  sk_len := fun _ _ _ => by simp
  auth_len := fun l tr lf => treeAuth_length O pkKey l tr _ (P.hL l) 0 lf
  climb_ok := fun l tr lf hlt => by
    have h := climb_treeAuth O pkKey l tr
      (fun i => wotsOtk O pkKey l tr i (wotsHonestTops O pkKey l tr i ((List.range 24).map (sk l tr i))))
      (P.hL l) 0 lf
    rw [Nat.zero_add, Nat.div_eq_of_lt hlt] at h
    exact h

/-! ## Section 6: The FORS Layer and Draft 5.0 Signature -/

/-- BLINCS signature: carries `R` (32 B), `K_J` (16 B), FORS openings, and hypertree data.
    Notice `leafJ` is NOT carried in `Signature`: the verifier derives `J = hMsg1(vk, R, M) % 2^b`. -/
structure Signature where
  saltR    : Salt32
  keyKJ    : Hash16
  forsSk   : List Hash16          -- k opened secrets, one per FORS tree
  forsAuth : List (List Hash16)   -- k authentication paths, each of length a
  htWots   : List (List Hash16)   -- d layers, each 24 Winternitz elements
  htAuth   : List (List Hash16)   -- d layers, each hL(l) Merkle siblings

def forsRoot (P : Params) (O : Oracles) (pkKey : Hash32) (leafJ t x : Nat)
    (s : Hash16) (auth : List Hash16) : Hash16 :=
  climbMerkle O pkKey 0xFF leafJ 0 (t * 2 ^ P.a + x)
    (O.forsLeaf pkKey leafJ (t * 2 ^ P.a + x) s) auth

def forsRoots (P : Params) (O : Oracles) (pkKey : Hash32) (leafJ : Nat)
    (S : List Nat) (sks : List Hash16) (auths : List (List Hash16)) : List Hash16 :=
  (List.range P.k).map fun t =>
    forsRoot P O pkKey leafJ t (S[t]?.getD 0) (sks[t]?.getD 0) (auths[t]?.getD [])

structure HonestFors (P : Params) (O : Oracles) (pkKey : Hash32) where
  sk       : Nat → Nat → Hash16
  auth     : Nat → Nat → List Hash16
  root     : Nat → Nat → Hash16
  auth_len : ∀ J t x, t < P.k → x < 2 ^ P.a → (auth J (t * 2 ^ P.a + x)).length = P.a
  climb_ok : ∀ J t x, t < P.k → x < 2 ^ P.a →
    forsRoot P O pkKey J t x (sk J (t * 2 ^ P.a + x)) (auth J (t * 2 ^ P.a + x)) = root J t

def honForsRoots (P : Params) (O : Oracles) (pkKey : Hash32) (HF : HonestFors P O pkKey)
    (J : Nat) : List Hash16 :=
  (List.range P.k).map (HF.root J)

def honestForsOfSecrets (P : Params) (O : Oracles) (pkKey : Hash32)
    (sk : Nat → Nat → Hash16) : HonestFors P O pkKey where
  sk := sk
  auth := fun J g => treeAuth O pkKey 0xFF J (fun i => O.forsLeaf pkKey J i (sk J i)) P.a 0 g
  root := fun J t => treeNode O pkKey 0xFF J (fun i => O.forsLeaf pkKey J i (sk J i)) P.a t
  auth_len := fun J t x _ _ => treeAuth_length O pkKey 0xFF J _ P.a 0 (t * 2 ^ P.a + x)
  climb_ok := by
    intro J t x _ hx
    have h := climb_treeAuth O pkKey 0xFF J (fun i => O.forsLeaf pkKey J i (sk J i)) P.a 0
      (t * 2 ^ P.a + x)
    have hdiv : (t * 2 ^ P.a + x) / 2 ^ P.a = t := by
      rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos P.a), Nat.div_eq_of_lt hx, Nat.add_zero]
    rw [Nat.zero_add, hdiv] at h
    unfold forsRoot
    exact h

def ForsTreeEvent (P : Params) (O : Oracles) (pkKey : Hash32) (HF : HonestFors P O pkKey)
    (J t x : Nat) (s : Hash16) (auth : List Hash16) : Prop :=
  (s ≠ HF.sk J (t * 2 ^ P.a + x) ∧
    O.forsLeaf pkKey J (t * 2 ^ P.a + x) s =
      O.forsLeaf pkKey J (t * 2 ^ P.a + x) (HF.sk J (t * 2 ^ P.a + x)))
  ∨ ClimbMerge O pkKey 0xFF J 0 (t * 2 ^ P.a + x)
      (O.forsLeaf pkKey J (t * 2 ^ P.a + x) s) auth
      (O.forsLeaf pkKey J (t * 2 ^ P.a + x) (HF.sk J (t * 2 ^ P.a + x)))
      (HF.auth J (t * 2 ^ P.a + x))

theorem fors_tree_event_or_honest (P : Params) (O : Oracles) (pkKey : Hash32)
    (HF : HonestFors P O pkKey) (J t x : Nat) (s : Hash16) (auth : List Hash16)
    (ht : t < P.k) (hx : x < 2 ^ P.a) (hlen : auth.length = P.a)
    (hroot : forsRoot P O pkKey J t x s auth = HF.root J t) :
    (s = HF.sk J (t * 2 ^ P.a + x) ∧ auth = HF.auth J (t * 2 ^ P.a + x)) ∨
    ForsTreeEvent P O pkKey HF J t x s auth := by
  have hH := HF.climb_ok J t x ht hx
  unfold forsRoot at hroot hH
  unfold ForsTreeEvent
  have hlen2 : auth.length = (HF.auth J (t * 2 ^ P.a + x)).length := by
    rw [hlen, HF.auth_len J t x ht hx]
  by_cases hs : s = HF.sk J (t * 2 ^ P.a + x)
  · by_cases ha : auth = HF.auth J (t * 2 ^ P.a + x)
    · exact Or.inl ⟨hs, ha⟩
    · right; right
      exact climbMerkle_merge O pkKey 0xFF J 0 (t * 2 ^ P.a + x) _ _ auth
        (HF.auth J (t * 2 ^ P.a + x)) hlen2 (Or.inr ha) (hroot.trans hH.symm)
  · right
    by_cases hl : O.forsLeaf pkKey J (t * 2 ^ P.a + x) s =
        O.forsLeaf pkKey J (t * 2 ^ P.a + x) (HF.sk J (t * 2 ^ P.a + x))
    · left; exact ⟨hs, hl⟩
    · right
      exact climbMerkle_merge O pkKey 0xFF J 0 (t * 2 ^ P.a + x) _ _ auth
        (HF.auth J (t * 2 ^ P.a + x)) hlen2 (Or.inl hl) (hroot.trans hH.symm)

theorem forsTreeEvent_honest_false (P : Params) (O : Oracles) (pkKey : Hash32)
    (HF : HonestFors P O pkKey) (J t x : Nat) :
    ¬ ForsTreeEvent P O pkKey HF J t x (HF.sk J (t * 2 ^ P.a + x)) (HF.auth J (t * 2 ^ P.a + x)) := by
  unfold ForsTreeEvent
  intro h
  rcases h with ⟨hne, _⟩ | hC
  · exact hne rfl
  · exact climbMerge_irrefl O pkKey 0xFF J _ _ _ _ hC

/-! ## Section 7: Draft 5.0 Verification, Honest Transcripts, and Forgery Classification -/

/-- Index, among the nodes of layer `l`, of the ancestor of hypertree leaf `J`. -/
def layerIdx (P : Params) (J l : Nat) : Nat :=
  J / (2 ^ ((List.range l).foldl (fun acc j => acc + P.hL j) 0))

theorem layerIdx_eq (P : Params) (J l : Nat) :
    J / (2 ^ ((List.range (l - 0)).foldl (fun acc j => acc + P.hL (0 + j)) 0)) = layerIdx P J l := by
  have h0 : l - 0 = l := Nat.sub_zero l
  have hfun : (fun acc j => acc + P.hL (0 + j)) = (fun acc j => acc + P.hL j) := by
    funext acc j; rw [Nat.zero_add]
  unfold layerIdx
  rw [h0, hfun]

/-- Single-pass message digest `mu = hMsg(vk, R, (ctx32, M))`. -/
abbrev sigMu (O : Oracles) (vk : Hash32) (msg : CtxMsg) (sig : Signature) : Hash32 :=
  O.hMsg vk sig.saltR msg

/-- Derived leaf index `J = hMsg(vk, R, (ctx32, M)) % 2^b`. Automatically satisfies `J < 2^b`. -/
abbrev sigLeafJ (P : Params) (O : Oracles) (vk : Hash32) (msg : CtxMsg) (sig : Signature) : Nat :=
  (sigMu O vk msg sig) % (2 ^ P.b)

theorem sigLeafJ_lt (P : Params) (O : Oracles) (vk : Hash32) (msg : CtxMsg) (sig : Signature) :
    sigLeafJ P O vk msg sig < 2 ^ P.b :=
  Nat.mod_lt _ (Nat.two_pow_pos P.b)

/-- FORS indices `S = hSubset(vk, J, K_J, mu)` (`R` never enters `hSubset`). -/
abbrev sigSubset (P : Params) (O : Oracles) (vk : Hash32) (msg : CtxMsg) (sig : Signature) : List Nat :=
  O.hSubset vk (sigLeafJ P O vk msg sig) sig.keyKJ (sigMu O vk msg sig)

/-- FORS roots recomputed from a signature. -/
abbrev sigForsRoots (P : Params) (O : Oracles) (pkKey vk : Hash32) (msg : CtxMsg) (sig : Signature) :
    List Hash16 :=
  forsRoots P O pkKey (sigLeafJ P O vk msg sig) (sigSubset P O vk msg sig) sig.forsSk sig.forsAuth

/-- Leaf commitment recomputed via the binary tree fold `H_COMMIT_NODE`. -/
abbrev sigCommit (P : Params) (O : Oracles) (pkKey vk : Hash32) (msg : CtxMsg) (sig : Signature) :
    Hash16 :=
  hCommit O pkKey (sigLeafJ P O vk msg sig) sig.keyKJ (sigForsRoots P O pkKey vk msg sig)

/-- Honest leaf commitment of leaf `J`. -/
abbrev honCommit (P : Params) (O : Oracles) (pkKey : Hash32) (HF : HonestFors P O pkKey)
    (honKeyKJ : Nat → Hash16) (J : Nat) : Hash16 :=
  hCommit O pkKey J (honKeyKJ J) (honForsRoots P O pkKey HF J)

/-- `PID = 0x56` verification predicate. Note `leafJ < 2^b` holds automatically by construction of
    `sigLeafJ` (`% 2^b`), with zero unverified padding bits in `Signature`. -/
structure VerifySpec (P : Params) (O : Oracles)
    (pkKey vk : Hash32) (root : Hash16) (msg : CtxMsg) (sig : Signature) : Prop where
  fors_sk_len   : sig.forsSk.length = P.k
  fors_au_len   : sig.forsAuth.length = P.k
  fors_path_len : ∀ t, t < P.k → (sig.forsAuth[t]?.getD []).length = P.a
  ht_wots_len   : sig.htWots.length = P.d
  ht_auth_len   : sig.htAuth.length = P.d
  layer_w_len   : ∀ l, l < P.d → (sig.htWots[l]?.getD []).length = 24
  layer_a_len   : ∀ l, l < P.d → (sig.htAuth[l]?.getD []).length = P.hL l
  subset_len    : (sigSubset P O vk msg sig).length = P.k
  subset_rng    : ∀ (t x : Nat), (sigSubset P O vk msg sig)[t]? = some x → x < 2 ^ P.a
  root_ok       :
    verifyHypertree P O pkKey (sigLeafJ P O vk msg sig) (sigCommit P O pkKey vk msg sig)
      sig.htWots sig.htAuth P.d 0 = root

structure SignRecord where
  msg    : CtxMsg
  saltR  : Salt32
  mu     : Hash32
  leafJ  : Nat
  subset : List Nat
  sig    : Signature

/-- Whether hypertree address `(layer, tr, lf)` was ever visited by an honest signing record. -/
def htAddrUsed (P : Params) (transcript : List SignRecord) (l tr lf : Nat) : Prop :=
  ∃ rec ∈ transcript,
    layerIdx P rec.leafJ l / (2 ^ P.hL l) = tr ∧
    layerIdx P rec.leafJ l % (2 ^ P.hL l) = lf

/-- Used-vs-unused split on an `HtEvent`: explicitly tags the layer where the event occurs as
    either previously used in `transcript` or completely unused. -/
def HtEventSplit (P : Params) (O : Oracles) (pkKey : Hash32) (H : HonestHt P O pkKey)
    (transcript : List SignRecord) (htWots htAuth : List (List Hash16)) :
    Nat → Nat → Nat → Hash16 → Hash16 → Prop
  | 0, _, _, _, _ => False
  | rem + 1, layer, leafJ, honCur, curRoot =>
      let hl := P.hL layer
      let lf := leafJ % (2 ^ hl)
      let tr := leafJ / (2 ^ hl)
      let wL := htWots[layer]?.getD []
      let aL := htAuth[layer]?.getD []
      let leafS := wotsOtk O pkKey layer tr lf
        (wotsVerifyTops O pkKey layer tr lf (encodeChecksum curRoot) wL)
      let leafH := wotsOtk O pkKey layer tr lf
        (wotsHonestTops O pkKey layer tr lf (H.wotsSk layer tr lf))
      let nextRoot := climbMerkle O pkKey layer tr 0 lf leafS aL
      let evHere :=
        WotsEvent O pkKey layer tr lf (H.wotsSk layer tr lf) honCur curRoot wL ∨
        ClimbMerge O pkKey layer tr 0 lf leafS aL leafH (H.authPath layer tr lf)
      (htAddrUsed P transcript layer tr lf ∧ evHere) ∨
      (¬ htAddrUsed P transcript layer tr lf ∧ evHere) ∨
      HtEventSplit P O pkKey H transcript htWots htAuth rem (layer + 1) tr (H.treeRoot layer tr) nextRoot

theorem htEvent_split_used_unused (P : Params) (O : Oracles) (pkKey : Hash32)
    (H : HonestHt P O pkKey) (transcript : List SignRecord) (htWots htAuth : List (List Hash16)) :
    ∀ (rem layer leafJ : Nat) (honCur curRoot : Hash16),
      HtEvent P O pkKey H htWots htAuth rem layer leafJ honCur curRoot →
      HtEventSplit P O pkKey H transcript htWots htAuth rem layer leafJ honCur curRoot
  | 0, _, _, _, _, h => False.elim h
  | rem + 1, layer, leafJ, honCur, curRoot, h => by
      unfold HtEvent at h
      unfold HtEventSplit
      rcases h with hW | hM | hRec
      · by_cases hu : htAddrUsed P transcript layer (leafJ / 2 ^ P.hL layer) (leafJ % 2 ^ P.hL layer)
        · exact Or.inl ⟨hu, Or.inl hW⟩
        · exact Or.inr (Or.inl ⟨hu, Or.inl hW⟩)
      · by_cases hu : htAddrUsed P transcript layer (leafJ / 2 ^ P.hL layer) (leafJ % 2 ^ P.hL layer)
        · exact Or.inl ⟨hu, Or.inr hM⟩
        · exact Or.inr (Or.inl ⟨hu, Or.inr hM⟩)
      · exact Or.inr (Or.inr (htEvent_split_used_unused P O pkKey H transcript htWots htAuth
          rem (layer + 1) (leafJ / 2 ^ P.hL layer) (H.treeRoot layer (leafJ / 2 ^ P.hL layer)) _ hRec))

def ValidRecord (P : Params) (O : Oracles) (pkKey vk : Hash32)
    (H : HonestHt P O pkKey) (HF : HonestFors P O pkKey) (honKeyKJ : Nat → Hash16)
    (rec : SignRecord) : Prop :=
    rec.sig.saltR = rec.saltR ∧
    rec.mu = O.hMsg vk rec.saltR rec.msg ∧
    rec.leafJ = rec.mu % (2 ^ P.b) ∧
    rec.sig.keyKJ = honKeyKJ rec.leafJ ∧
    rec.subset = O.hSubset vk rec.leafJ (honKeyKJ rec.leafJ) rec.mu ∧
    rec.subset.length = P.k ∧
    (∀ (t x : Nat), rec.subset[t]? = some x → x < 2 ^ P.a) ∧
    rec.sig.forsSk.length = P.k ∧
    rec.sig.forsAuth.length = P.k ∧
    (∀ (t x : Nat), rec.subset[t]? = some x →
      rec.sig.forsSk[t]? = some (HF.sk rec.leafJ (t * 2 ^ P.a + x)) ∧
      rec.sig.forsAuth[t]? = some (HF.auth rec.leafJ (t * 2 ^ P.a + x))) ∧
    rec.sig.htWots.length = P.d ∧
    rec.sig.htAuth.length = P.d ∧
    (∀ l, l < P.d →
      let idxL := layerIdx P rec.leafJ l
      let trL  := idxL / (2 ^ P.hL l)
      let lfL  := idxL % (2 ^ P.hL l)
      rec.sig.htAuth[l]?.getD [] = H.authPath l trL lfL ∧
      (l = 0 → rec.sig.htWots[l]?.getD [] =
        wotsSignElems O pkKey l trL lfL
          (encodeChecksum (honCommit P O pkKey HF honKeyKJ rec.leafJ))
          (H.wotsSk l trL lfL)) ∧
      (0 < l → rec.sig.htWots[l]?.getD [] =
        wotsSignElems O pkKey l trL lfL
          (encodeChecksum (H.treeRoot (l - 1) idxL))
          (H.wotsSk l trL lfL)))

def ValidTranscript (P : Params) (O : Oracles) (pkKey vk : Hash32)
    (H : HonestHt P O pkKey) (HF : HonestFors P O pkKey) (honKeyKJ : Nat → Hash16)
    (transcript : List SignRecord) : Prop :=
  ∀ rec ∈ transcript, ValidRecord P O pkKey vk H HF honKeyKJ rec

/-- The six structural events a verifying Draft 5.0 forgery can exhibit (not necessarily mutually
    exclusive). Every structural hash event (`FoldTreeMerge`, `ChainMerge`, `ClimbMerge`, `forsLeaf`)
    is localized to a single differing-input compression merge against an honest fixture value;
    hidden-state recovery events (`EarlierHonestState` inside `WotsEvent` and `unopenedSecret`) are
    distinguished explicitly because they can occur without any compression collision. -/
inductive ForgeryEvent (P : Params) (O : Oracles) (pkKey vk : Hash32)
    (H : HonestHt P O pkKey) (HF : HonestFors P O pkKey) (honKeyKJ : Nat → Hash16)
    (transcript : List SignRecord) (mStar : CtxMsg) (sigStar : Signature) : Prop where
  /-- (1) Standalone 256-bit message-digest target collision (M-eTCR of `hMsg`):
      `mu* = rec.mu` (which automatically forces `J* = rec.leafJ`) although `(msg, R)` differs.
      Completely decoupled from `K_J` and hypertree soundness. -/
  | msgTarget (rec : SignRecord) (hmem : rec ∈ transcript)
      (hmu   : sigMu O vk mStar sigStar = rec.mu)
      (hdiff : mStar ≠ rec.msg ∨ sigStar.saltR ≠ rec.saltR)
  /-- (2) Hypertree event along the path of `J*` (tagged by whether the WOTS signing address was
      used in `transcript`: `FoldTreeMerge`, `ChainMerge`, `EarlierHonestState`, or `ClimbMerge`). -/
  | hypertree
      (hev : HtEventSplit P O pkKey H transcript sigStar.htWots sigStar.htAuth P.d 0
        (sigLeafJ P O vk mStar sigStar)
        (honCommit P O pkKey HF honKeyKJ (sigLeafJ P O vk mStar sigStar))
        (sigCommit P O pkKey vk mStar sigStar))
  /-- (3) Single-compression `FoldTreeMerge` inside the 4-level `H_COMMIT_NODE` binary tree
      combining `K_J :: forsRoots` at leaf `J*`. -/
  | commit
      (hmerge : FoldTreeMerge (fun h idx l r => O.commitNode pkKey h (sigLeafJ P O vk mStar sigStar) idx l r)
        (P.k + 1) 0
        (sigStar.keyKJ :: sigForsRoots P O pkKey vk mStar sigStar)
        (honKeyKJ (sigLeafJ P O vk mStar sigStar) :: honForsRoots P O pkKey HF (sigLeafJ P O vk mStar sigStar)))
  /-- (4) Single-compression event inside one FORS tree of leaf `J*`. -/
  | forsTree (t x : Nat) (s : Hash16) (auth : List Hash16)
      (hx : (sigSubset P O vk mStar sigStar)[t]? = some x)
      (hs : sigStar.forsSk[t]? = some s)
      (ha : sigStar.forsAuth[t]? = some auth)
      (hev : ForsTreeEvent P O pkKey HF (sigLeafJ P O vk mStar sigStar) t x s auth)
  /-- (5) Forged signature reveals the honest secret of a FORS leaf `(J*, t, x)` that no record opened. -/
  | unopenedSecret (t x : Nat)
      (hkey : sigStar.keyKJ = honKeyKJ (sigLeafJ P O vk mStar sigStar))
      (hx : (sigSubset P O vk mStar sigStar)[t]? = some x)
      (hun : ∀ rec ∈ transcript, rec.leafJ = sigLeafJ P O vk mStar sigStar → rec.subset[t]? ≠ some x)
      (hs : sigStar.forsSk[t]? = some (HF.sk (sigLeafJ P O vk mStar sigStar) (t * 2 ^ P.a + x)))
  /-- (6) Subset cover: leaf `J* = hMsg(vk, R*, M*) % 2^b` was visited, `mu*` is fresh among
      all records at leaf `J*` (indeed all records, since `J* = mu* % 2^b`), `K_J*` is the honest
      key of `J*`, and every FORS index selected by `hSubset(vk, J*, K_J*, mu*)` was previously
      opened at `J*`. -/
  | subsetCover
      (hvisited : ∃ rec ∈ transcript, rec.leafJ = sigLeafJ P O vk mStar sigStar)
      (hfreshMu : ∀ rec ∈ transcript, sigMu O vk mStar sigStar ≠ rec.mu)
      (hkey : sigStar.keyKJ = honKeyKJ (sigLeafJ P O vk mStar sigStar))
      (hcovered : ∀ (t x : Nat), (sigSubset P O vk mStar sigStar)[t]? = some x →
          ∃ rec ∈ transcript, rec.leafJ = sigLeafJ P O vk mStar sigStar ∧ rec.subset[t]? = some x)

/-- **One-Pass BLINCS Forgery Classification.** Every verifying forgery `(mStar, sigStar)` differing
    from all honest records triggers one of the six definite `ForgeryEvent`s. -/
theorem ufors_forgery_classification
    (P : Params) (O : Oracles)
    (pkKey vk : Hash32) (root : Hash16)
    (H : HonestHt P O pkKey) (HF : HonestFors P O pkKey) (honKeyKJ : Nat → Hash16)
    (transcript : List SignRecord)
    (mStar : CtxMsg) (sigStar : Signature)
    (hd1 : 1 ≤ P.d)
    (hk1 : 1 ≤ P.k)
    (hRoot : ∀ leafJ, leafJ < 2 ^ P.b →
        H.treeRoot (P.d - 1) (leafJ / (2 ^ ((List.range P.d).foldl (fun acc j => acc + P.hL j) 0))) = root)
    (hValidTr : ValidTranscript P O pkKey vk H HF honKeyKJ transcript)
    (hVer : VerifySpec P O pkKey vk root mStar sigStar)
    (hForge : ∀ rec ∈ transcript, mStar ≠ rec.msg ∨ sigStar ≠ rec.sig) :
    ForgeryEvent P O pkKey vk H HF honKeyKJ transcript mStar sigStar := by
  let muStar    := sigMu O vk mStar sigStar
  let jStar     := sigLeafJ P O vk mStar sigStar
  let Sstar     := sigSubset P O vk mStar sigStar
  let rootsStar := sigForsRoots P O pkKey vk mStar sigStar
  let commitStar := sigCommit P O pkKey vk mStar sigStar
  let commitHon  := honCommit P O pkKey HF honKeyKJ jStar
  have hjLt : jStar < 2 ^ P.b := sigLeafJ_lt P O vk mStar sigStar
  have hHtRoot : verifyHypertree P O pkKey jStar commitStar sigStar.htWots sigStar.htAuth P.d 0 = root :=
    hVer.root_ok
  have hlenS : Sstar.length = P.k := hVer.subset_len
  have hd0 : P.d ≠ 0 := by omega
  have hTarget : verifyHypertree P O pkKey jStar commitStar sigStar.htWots sigStar.htAuth P.d 0 =
      (if P.d = 0 then commitHon
       else H.treeRoot (0 + P.d - 1)
              (jStar / (2 ^ ((List.range P.d).foldl (fun acc j => acc + P.hL (0 + j)) 0)))) := by
    simp only [hd0, ite_false, Nat.zero_add]
    rw [hRoot jStar hjLt]
    exact hHtRoot
  by_cases hCommEq : commitStar = commitHon
  · by_cases hKrEq : sigStar.keyKJ = honKeyKJ jStar ∧ rootsStar = honForsRoots P O pkKey HF jStar
    · rcases hKrEq with ⟨hKJ, hRoots⟩
      by_cases hTreeEv : ∃ (t x : Nat) (s : Hash16) (auth : List Hash16),
          Sstar[t]? = some x ∧ sigStar.forsSk[t]? = some s ∧ sigStar.forsAuth[t]? = some auth ∧
          ForsTreeEvent P O pkKey HF jStar t x s auth
      · rcases hTreeEv with ⟨t, x, s, auth, hx, hs, ha, hev⟩
        exact ForgeryEvent.forsTree t x s auth hx hs ha hev
      · have hAllHon : ∀ (t x : Nat), Sstar[t]? = some x →
            sigStar.forsSk[t]? = some (HF.sk jStar (t * 2 ^ P.a + x)) ∧
            sigStar.forsAuth[t]? = some (HF.auth jStar (t * 2 ^ P.a + x)) := by
          intro t x hx
          have htk : t < P.k := by
            have := lt_length_of_getElem?_eq_some _ _ _ hx
            omega
          have hxr : x < 2 ^ P.a := hVer.subset_rng t x hx
          have hts : t < sigStar.forsSk.length := by rw [hVer.fors_sk_len]; exact htk
          have hta : t < sigStar.forsAuth.length := by rw [hVer.fors_au_len]; exact htk
          have hroot_t : forsRoot P O pkKey jStar t x (sigStar.forsSk[t]'hts)
              (sigStar.forsAuth[t]'hta) = HF.root jStar t := by
            have h := congrArg (fun l => l[t]?) hRoots
            simp only [rootsStar, forsRoots, honForsRoots, List.getElem?_map,
              List.getElem?_range htk, Option.map_some, List.getElem?_eq_getElem hts,
              List.getElem?_eq_getElem hta, Option.getD_some, Option.some.injEq] at h
            dsimp only [Sstar] at hx
            rw [hx] at h
            exact h
          have hlenA : (sigStar.forsAuth[t]'hta).length = P.a := by
            have h := hVer.fors_path_len t htk
            rw [List.getElem?_eq_getElem hta] at h
            exact h
          rcases fors_tree_event_or_honest P O pkKey HF jStar t x _ _ htk hxr hlenA hroot_t
            with ⟨hs, ha⟩ | hev
          · exact ⟨by rw [List.getElem?_eq_getElem hts, hs], by rw [List.getElem?_eq_getElem hta, ha]⟩
          · exact False.elim (hTreeEv ⟨t, x, _, _, hx, List.getElem?_eq_getElem hts,
              List.getElem?_eq_getElem hta, hev⟩)
        by_cases hSameHdr : ∃ rec ∈ transcript,
            mStar = rec.msg ∧ sigStar.saltR = rec.saltR ∧ jStar = rec.leafJ
        · rcases hSameHdr with ⟨rec, hmem, hmEq, hrEq, hjEq⟩
          rcases hValidTr rec hmem with
            ⟨hsigR, hrecMu, _, hsigKJ, hrecSub, _, _, hrecSkLen, hrecAuLen, hrecFors,
             hrecWlen, hrecAlen, hrecHt⟩
          have hSigNe : sigStar ≠ rec.sig := by
            rcases hForge rec hmem with h1 | h2
            · exact False.elim (h1 hmEq)
            · exact h2
          have hMuEq : muStar = rec.mu := by
            change O.hMsg vk sigStar.saltR mStar = rec.mu
            rw [hrecMu, hmEq, hrEq]
          have hS_eq : Sstar = rec.subset := by
            change O.hSubset vk jStar sigStar.keyKJ muStar = rec.subset
            rw [hrecSub, hKJ, hjEq, hMuEq]
          have hSk : sigStar.forsSk = rec.sig.forsSk := by
            apply List.ext_getElem (by rw [hVer.fors_sk_len, hrecSkLen])
            intro i hi1 hi2
            have hik : i < Sstar.length := by rw [hlenS, ← hVer.fors_sk_len]; exact hi1
            have hxi : Sstar[i]? = some (Sstar[i]'hik) := List.getElem?_eq_getElem hik
            have e1 := (hAllHon i _ hxi).1
            have e2 := (hrecFors i (Sstar[i]'hik) (by rw [← hS_eq]; exact hxi)).1
            rw [List.getElem?_eq_getElem hi1] at e1
            rw [List.getElem?_eq_getElem hi2] at e2
            rw [Option.some.inj e1, Option.some.inj e2, hjEq]
          have hAu : sigStar.forsAuth = rec.sig.forsAuth := by
            apply List.ext_getElem (by rw [hVer.fors_au_len, hrecAuLen])
            intro i hi1 hi2
            have hik : i < Sstar.length := by rw [hlenS, ← hVer.fors_au_len]; exact hi1
            have hxi : Sstar[i]? = some (Sstar[i]'hik) := List.getElem?_eq_getElem hik
            have e1 := (hAllHon i _ hxi).2
            have e2 := (hrecFors i (Sstar[i]'hik) (by rw [← hS_eq]; exact hxi)).2
            rw [List.getElem?_eq_getElem hi1] at e1
            rw [List.getElem?_eq_getElem hi2] at e2
            rw [Option.some.inj e1, Option.some.inj e2, hjEq]
          have hHtNe : sigStar.htWots ≠ rec.sig.htWots ∨ sigStar.htAuth ≠ rec.sig.htAuth := by
            apply Classical.byContradiction
            intro hno; apply hSigNe
            have hw : sigStar.htWots = rec.sig.htWots := Classical.byContradiction (fun h => hno (Or.inl h))
            have ha : sigStar.htAuth = rec.sig.htAuth := Classical.byContradiction (fun h => hno (Or.inr h))
            have hsr : sigStar.saltR = rec.sig.saltR := hrEq.trans hsigR.symm
            have hsk : sigStar.keyKJ = rec.sig.keyKJ := by rw [hKJ, hjEq, hsigKJ]
            cases sigStar; cases hrecSig : rec.sig
            rw [hrecSig] at hsr hsk hSk hAu hw ha
            simp only at hsr hsk hSk hAu hw ha
            rw [hsr, hsk, hSk, hAu, hw, ha]
          have hLayerDiff : ∃ l, 0 ≤ l ∧ l < 0 + P.d ∧
              let idxL := jStar / (2 ^ ((List.range (l - 0)).foldl (fun acc j => acc + P.hL (0 + j)) 0))
              let trL  := idxL / (2 ^ P.hL l)
              let lfL  := idxL % (2 ^ P.hL l)
              sigStar.htAuth[l]?.getD [] ≠ H.authPath l trL lfL ∨
              (l = 0 ∧ sigStar.htWots[l]?.getD [] ≠
                wotsSignElems O pkKey l trL lfL (encodeChecksum commitHon) (H.wotsSk l trL lfL)) ∨
              (0 < l ∧ sigStar.htWots[l]?.getD [] ≠
                wotsSignElems O pkKey l trL lfL (encodeChecksum (H.treeRoot (l - 1) idxL)) (H.wotsSk l trL lfL)) := by
            apply Classical.byContradiction
            intro hAllHt
            have hw_eq : sigStar.htWots = rec.sig.htWots := by
              apply List.ext_getElem (by rw [hVer.ht_wots_len, hrecWlen])
              intro l hl1 hl2
              have hld : l < P.d := by rw [← hVer.ht_wots_len]; exact hl1
              have hnotl : ¬(
                  let idxL := jStar / (2 ^ ((List.range (l - 0)).foldl (fun acc j => acc + P.hL (0 + j)) 0))
                  let trL  := idxL / (2 ^ P.hL l)
                  let lfL  := idxL % (2 ^ P.hL l)
                  sigStar.htAuth[l]?.getD [] ≠ H.authPath l trL lfL ∨
                  (l = 0 ∧ sigStar.htWots[l]?.getD [] ≠
                    wotsSignElems O pkKey l trL lfL (encodeChecksum commitHon) (H.wotsSk l trL lfL)) ∨
                  (0 < l ∧ sigStar.htWots[l]?.getD [] ≠
                    wotsSignElems O pkKey l trL lfL (encodeChecksum (H.treeRoot (l - 1) idxL)) (H.wotsSk l trL lfL))) :=
                fun h => hAllHt ⟨l, Nat.zero_le l, by omega, h⟩
              rcases hrecHt l hld with ⟨_, hw0, hwpos⟩
              have hget1 : sigStar.htWots[l]?.getD [] = sigStar.htWots[l]'hl1 := by
                simp [List.getElem?_eq_getElem hl1]
              have hget2 : rec.sig.htWots[l]?.getD [] = rec.sig.htWots[l]'hl2 := by
                simp [List.getElem?_eq_getElem hl2]
              have hidx_eq :
                  jStar / (2 ^ ((List.range (l - 0)).foldl (fun acc j => acc + P.hL (0 + j)) 0)) =
                  layerIdx P rec.leafJ l := by
                rw [layerIdx_eq, hjEq]
              by_cases hl0 : l = 0
              · have hs_eq : sigStar.htWots[l]?.getD [] =
                    wotsSignElems O pkKey l
                      ((jStar / (2 ^ ((List.range (l - 0)).foldl (fun acc j => acc + P.hL (0 + j)) 0))) / (2 ^ P.hL l))
                      ((jStar / (2 ^ ((List.range (l - 0)).foldl (fun acc j => acc + P.hL (0 + j)) 0))) % (2 ^ P.hL l))
                      (encodeChecksum commitHon)
                      (H.wotsSk l
                        ((jStar / (2 ^ ((List.range (l - 0)).foldl (fun acc j => acc + P.hL (0 + j)) 0))) / (2 ^ P.hL l))
                        ((jStar / (2 ^ ((List.range (l - 0)).foldl (fun acc j => acc + P.hL (0 + j)) 0))) % (2 ^ P.hL l))) :=
                  Classical.byContradiction (fun hne => hnotl (Or.inr (Or.inl ⟨hl0, hne⟩)))
                rw [hget1] at hs_eq; rw [hget2] at hw0
                rw [hs_eq, hw0 hl0, hidx_eq]
                dsimp only [commitHon]; rw [hjEq]
              · have hs_eq : sigStar.htWots[l]?.getD [] =
                    wotsSignElems O pkKey l
                      ((jStar / (2 ^ ((List.range (l - 0)).foldl (fun acc j => acc + P.hL (0 + j)) 0))) / (2 ^ P.hL l))
                      ((jStar / (2 ^ ((List.range (l - 0)).foldl (fun acc j => acc + P.hL (0 + j)) 0))) % (2 ^ P.hL l))
                      (encodeChecksum (H.treeRoot (l - 1) (jStar / (2 ^ ((List.range (l - 0)).foldl (fun acc j => acc + P.hL (0 + j)) 0)))))
                      (H.wotsSk l
                        ((jStar / (2 ^ ((List.range (l - 0)).foldl (fun acc j => acc + P.hL (0 + j)) 0))) / (2 ^ P.hL l))
                        ((jStar / (2 ^ ((List.range (l - 0)).foldl (fun acc j => acc + P.hL (0 + j)) 0))) % (2 ^ P.hL l))) :=
                  Classical.byContradiction (fun hne => hnotl (Or.inr (Or.inr ⟨by omega, hne⟩)))
                rw [hget1] at hs_eq; rw [hget2] at hwpos
                rw [hs_eq, hwpos (by omega), hidx_eq]
            have ha_eq : sigStar.htAuth = rec.sig.htAuth := by
              apply List.ext_getElem (by rw [hVer.ht_auth_len, hrecAlen])
              intro l hl1 hl2
              have hld : l < P.d := by rw [← hVer.ht_auth_len]; exact hl1
              have hnotl : ¬(
                  let idxL := jStar / (2 ^ ((List.range (l - 0)).foldl (fun acc j => acc + P.hL (0 + j)) 0))
                  let trL  := idxL / (2 ^ P.hL l)
                  let lfL  := idxL % (2 ^ P.hL l)
                  sigStar.htAuth[l]?.getD [] ≠ H.authPath l trL lfL ∨
                  (l = 0 ∧ sigStar.htWots[l]?.getD [] ≠
                    wotsSignElems O pkKey l trL lfL (encodeChecksum commitHon) (H.wotsSk l trL lfL)) ∨
                  (0 < l ∧ sigStar.htWots[l]?.getD [] ≠
                    wotsSignElems O pkKey l trL lfL (encodeChecksum (H.treeRoot (l - 1) idxL)) (H.wotsSk l trL lfL))) :=
                fun h => hAllHt ⟨l, Nat.zero_le l, by omega, h⟩
              rcases hrecHt l hld with ⟨ha_rec, _, _⟩
              have hget1 : sigStar.htAuth[l]?.getD [] = sigStar.htAuth[l]'hl1 := by
                simp [List.getElem?_eq_getElem hl1]
              have hget2 : rec.sig.htAuth[l]?.getD [] = rec.sig.htAuth[l]'hl2 := by
                simp [List.getElem?_eq_getElem hl2]
              have hidx_eq :
                  jStar / (2 ^ ((List.range (l - 0)).foldl (fun acc j => acc + P.hL (0 + j)) 0)) =
                  layerIdx P rec.leafJ l := by
                rw [layerIdx_eq, hjEq]
              have hs_eq : sigStar.htAuth[l]?.getD [] =
                  H.authPath l
                    ((jStar / (2 ^ ((List.range (l - 0)).foldl (fun acc j => acc + P.hL (0 + j)) 0))) / (2 ^ P.hL l))
                    ((jStar / (2 ^ ((List.range (l - 0)).foldl (fun acc j => acc + P.hL (0 + j)) 0))) % (2 ^ P.hL l)) :=
                Classical.byContradiction (fun hne => hnotl (Or.inl hne))
              rw [hget1] at hs_eq; rw [hget2] at ha_rec
              rw [hs_eq, ha_rec, hidx_eq]
            rcases hHtNe with h1 | h2
            · exact h1 hw_eq
            · exact h2 ha_eq
          exact ForgeryEvent.hypertree (htEvent_split_used_unused P O pkKey H transcript
            sigStar.htWots sigStar.htAuth P.d 0 jStar commitHon commitStar
            (verifyHypertree_event P O pkKey H sigStar.htWots sigStar.htAuth P.d 0 jStar commitHon commitStar
              (fun l _ hl => hVer.layer_w_len l (by omega))
              (fun l _ hl => hVer.layer_a_len l (by omega))
              hTarget (Or.inr hLayerDiff)))
        · -- No record matches `(mStar, R*, J*)`. Check whether `mu*` matches ANY record's `mu`.
          by_cases hMuMatch : ∃ rec ∈ transcript, muStar = rec.mu
          · rcases hMuMatch with ⟨rec, hmem, hmu⟩
            have hjRec : rec.leafJ = jStar := by
              have hv := (hValidTr rec hmem).2.2.1
              rw [hv, ← hmu]
            have hdiff : mStar ≠ rec.msg ∨ sigStar.saltR ≠ rec.saltR := by
              apply Classical.byContradiction
              intro hno
              apply hSameHdr
              refine ⟨rec, hmem,
                Classical.byContradiction (fun h => hno (Or.inl h)),
                Classical.byContradiction (fun h => hno (Or.inr h)),
                hjRec.symm⟩
            exact ForgeryEvent.msgTarget rec hmem hmu hdiff
          · have hfreshMu : ∀ rec ∈ transcript, muStar ≠ rec.mu :=
              fun rec hmem heq => hMuMatch ⟨rec, hmem, heq⟩
            by_cases hCov : ∀ (t x : Nat), Sstar[t]? = some x →
                ∃ rec ∈ transcript, rec.leafJ = jStar ∧ rec.subset[t]? = some x
            · have h0lt : 0 < Sstar.length := by omega
              rcases hCov 0 (Sstar[0]'h0lt) (List.getElem?_eq_getElem h0lt) with ⟨rec0, hmem0, hj0, _⟩
              exact ForgeryEvent.subsetCover ⟨rec0, hmem0, hj0⟩ hfreshMu hKJ hCov
            · have hex : ∃ (t x : Nat), Sstar[t]? = some x ∧
                  ∀ rec ∈ transcript, rec.leafJ = jStar → rec.subset[t]? ≠ some x := by
                apply Classical.byContradiction
                intro hno; apply hCov
                intro t x hx
                apply Classical.byContradiction
                intro hnone
                apply hno
                exact ⟨t, x, hx, fun rec hmem hj hsub => hnone ⟨rec, hmem, hj, hsub⟩⟩
              rcases hex with ⟨t, x, hx, hun⟩
              exact ForgeryEvent.unopenedSecret t x hKJ hx hun (hAllHon t x hx).1
    · -- `commitStar = commitHon` but `(keyKJ, forsRoots)` differ -> single-compression `FoldTreeMerge`!
      have hneList :
          (sigStar.keyKJ :: rootsStar) ≠ (honKeyKJ jStar :: honForsRoots P O pkKey HF jStar) := by
        intro heq
        simp only [List.cons.injEq] at heq
        exact hKrEq heq
      have hlen1 : (sigStar.keyKJ :: rootsStar).length = P.k + 1 := by
        simp [rootsStar, forsRoots]
      have hlen2 : (honKeyKJ jStar :: honForsRoots P O pkKey HF jStar).length = P.k + 1 := by
        simp [honForsRoots]
      have hmerge := foldTree_merge
        (fun h idx l r => O.commitNode pkKey h jStar idx l r)
        (sigStar.keyKJ :: rootsStar)
        (honKeyKJ jStar :: honForsRoots P O pkKey HF jStar)
        (by rw [hlen1, hlen2]) hneList hCommEq
      rw [hlen1] at hmerge
      exact ForgeryEvent.commit hmerge
  · -- `commitStar ≠ commitHon` -> hypertree event!
    exact ForgeryEvent.hypertree (htEvent_split_used_unused P O pkKey H transcript
      sigStar.htWots sigStar.htAuth P.d 0 jStar commitHon commitStar
      (verifyHypertree_event P O pkKey H sigStar.htWots sigStar.htAuth P.d 0 jStar commitHon commitStar
        (fun l _ hl => hVer.layer_w_len l (by omega))
        (fun l _ hl => hVer.layer_a_len l (by omega))
        hTarget (Or.inl hCommEq)))

/-- Corollary for a fresh message `mStar`: the strong-unforgeability branch reduces immediately. -/
theorem ufors_fresh_message_classification
    (P : Params) (O : Oracles)
    (pkKey vk : Hash32) (root : Hash16)
    (H : HonestHt P O pkKey) (HF : HonestFors P O pkKey) (honKeyKJ : Nat → Hash16)
    (transcript : List SignRecord)
    (mStar : CtxMsg) (sigStar : Signature)
    (hd1 : 1 ≤ P.d) (hk1 : 1 ≤ P.k)
    (hRoot : ∀ leafJ, leafJ < 2 ^ P.b →
        H.treeRoot (P.d - 1) (leafJ / (2 ^ ((List.range P.d).foldl (fun acc j => acc + P.hL j) 0))) = root)
    (hValidTr : ValidTranscript P O pkKey vk H HF honKeyKJ transcript)
    (hVer : VerifySpec P O pkKey vk root mStar sigStar)
    (hFresh : ∀ rec ∈ transcript, mStar ≠ rec.msg) :
    ForgeryEvent P O pkKey vk H HF honKeyKJ transcript mStar sigStar :=
  ufors_forgery_classification P O pkKey vk root H HF honKeyKJ transcript mStar sigStar
    hd1 hk1 hRoot hValidTr hVer (fun rec hmem => Or.inl (hFresh rec hmem))

/-- Corollary for context separation (`PID = 0x56`): signing under a distinct 32-byte `ctx32`
    always yields a fresh message–context pair even for identical raw messages. -/
theorem ctx_separation_fresh
    (P : Params) (O : Oracles)
    (pkKey vk : Hash32) (root : Hash16)
    (H : HonestHt P O pkKey) (HF : HonestFors P O pkKey) (honKeyKJ : Nat → Hash16)
    (transcript : List SignRecord)
    (mStar : CtxMsg) (sigStar : Signature)
    (hd1 : 1 ≤ P.d) (hk1 : 1 ≤ P.k)
    (hRoot : ∀ leafJ, leafJ < 2 ^ P.b →
        H.treeRoot (P.d - 1) (leafJ / (2 ^ ((List.range P.d).foldl (fun acc j => acc + P.hL j) 0))) = root)
    (hValidTr : ValidTranscript P O pkKey vk H HF honKeyKJ transcript)
    (hVer : VerifySpec P O pkKey vk root mStar sigStar)
    (hCtxFresh : ∀ rec ∈ transcript, mStar.ctx32 ≠ rec.msg.ctx32) :
    ForgeryEvent P O pkKey vk H HF honKeyKJ transcript mStar sigStar :=
  ufors_fresh_message_classification P O pkKey vk root H HF honKeyKJ transcript mStar sigStar
    hd1 hk1 hRoot hValidTr hVer (fun rec hmem heq => hCtxFresh rec hmem (congrArg CtxMsg.ctx32 heq))

/-! ## Section 8: Honest Signing Completeness, Valid Records, and Satisfiability -/

/-- `PID = 0x56` BLINCS honest signature on `msg = (ctx32, M)` with salt `R`: derives
    `mu = hMsg(vk, R, (ctx32, M))`, `J = mu % 2^b`, `S = hSubset(vk, J, K_J, mu)`, and opens the
    honest FORS and hypertree data at leaf `J`. -/
def honestSig (P : Params) (O : Oracles) (pkKey vk : Hash32)
    (H : HonestHt P O pkKey) (HF : HonestFors P O pkKey) (honKeyKJ : Nat → Hash16)
    (msg : CtxMsg) (R : Salt32) : Signature :=
  let mu := O.hMsg vk R msg
  let J  := mu % (2 ^ P.b)
  let S  := O.hSubset vk J (honKeyKJ J) mu
  { saltR := R,
    keyKJ := honKeyKJ J,
    forsSk := (List.range P.k).map fun t => HF.sk J (t * 2 ^ P.a + S[t]?.getD 0),
    forsAuth := (List.range P.k).map fun t => HF.auth J (t * 2 ^ P.a + S[t]?.getD 0),
    htWots := (List.range P.d).map fun l =>
      wotsSignElems O pkKey l (layerIdx P J l / 2 ^ P.hL l) (layerIdx P J l % 2 ^ P.hL l)
        (encodeChecksum (if l = 0 then honCommit P O pkKey HF honKeyKJ J else H.treeRoot (l - 1) (layerIdx P J l)))
        (H.wotsSk l (layerIdx P J l / 2 ^ P.hL l) (layerIdx P J l % 2 ^ P.hL l)),
    htAuth := (List.range P.d).map fun l =>
      H.authPath l (layerIdx P J l / 2 ^ P.hL l) (layerIdx P J l % 2 ^ P.hL l) }

theorem honestSig_htAuth (P : Params) (O : Oracles) (pkKey vk : Hash32)
    (H : HonestHt P O pkKey) (HF : HonestFors P O pkKey) (honKeyKJ : Nat → Hash16)
    (msg : CtxMsg) (R : Salt32) (l : Nat) (hl : l < P.d) :
    let J := (O.hMsg vk R msg) % (2 ^ P.b)
    (honestSig P O pkKey vk H HF honKeyKJ msg R).htAuth[l]?.getD [] =
      H.authPath l (layerIdx P J l / 2 ^ P.hL l) (layerIdx P J l % 2 ^ P.hL l) := by
  simp only [honestSig, List.getElem?_map, List.getElem?_range hl, Option.map_some, Option.getD_some]

theorem honestSig_htWots (P : Params) (O : Oracles) (pkKey vk : Hash32)
    (H : HonestHt P O pkKey) (HF : HonestFors P O pkKey) (honKeyKJ : Nat → Hash16)
    (msg : CtxMsg) (R : Salt32) (l : Nat) (hl : l < P.d) :
    let J := (O.hMsg vk R msg) % (2 ^ P.b)
    (honestSig P O pkKey vk H HF honKeyKJ msg R).htWots[l]?.getD [] =
      wotsSignElems O pkKey l (layerIdx P J l / 2 ^ P.hL l) (layerIdx P J l % 2 ^ P.hL l)
        (encodeChecksum (if l = 0 then honCommit P O pkKey HF honKeyKJ J else H.treeRoot (l - 1) (layerIdx P J l)))
        (H.wotsSk l (layerIdx P J l / 2 ^ P.hL l) (layerIdx P J l % 2 ^ P.hL l)) := by
  simp only [honestSig, List.getElem?_map, List.getElem?_range hl, Option.map_some, Option.getD_some]

/-- **Completeness.** The `PID = 0x56` BLINCS honest signature always verifies. -/
theorem honestSig_verifies (P : Params) (O : Oracles)
    (pkKey vk : Hash32) (root : Hash16)
    (H : HonestHt P O pkKey) (HF : HonestFors P O pkKey) (honKeyKJ : Nat → Hash16)
    (msg : CtxMsg) (R : Salt32)
    (hd1 : 1 ≤ P.d)
    (hRoot : ∀ leafJ, leafJ < 2 ^ P.b →
        H.treeRoot (P.d - 1) (leafJ / (2 ^ ((List.range P.d).foldl (fun acc j => acc + P.hL j) 0))) = root)
    (hSlen : (O.hSubset vk ((O.hMsg vk R msg) % (2 ^ P.b))
        (honKeyKJ ((O.hMsg vk R msg) % (2 ^ P.b)))
        (O.hMsg vk R msg)).length = P.k)
    (hSrng : ∀ (t x : Nat),
        (O.hSubset vk ((O.hMsg vk R msg) % (2 ^ P.b))
          (honKeyKJ ((O.hMsg vk R msg) % (2 ^ P.b)))
          (O.hMsg vk R msg))[t]? = some x → x < 2 ^ P.a) :
    VerifySpec P O pkKey vk root msg (honestSig P O pkKey vk H HF honKeyKJ msg R) := by
  let mu := O.hMsg vk R msg
  let J  := mu % (2 ^ P.b)
  let S  := O.hSubset vk J (honKeyKJ J) mu
  have hd0 : P.d ≠ 0 := by omega
  have hJ : J < 2 ^ P.b := Nat.mod_lt _ (Nat.two_pow_pos P.b)
  have hidx : ∀ t, t < P.k → S[t]?.getD 0 < 2 ^ P.a := by
    intro t ht
    have htS : t < S.length := by rw [hSlen]; exact ht
    have hx := hSrng t _ (List.getElem?_eq_getElem htS)
    rw [List.getElem?_eq_getElem htS]
    exact hx
  have hroots : forsRoots P O pkKey J S
      (honestSig P O pkKey vk H HF honKeyKJ msg R).forsSk
      (honestSig P O pkKey vk H HF honKeyKJ msg R).forsAuth = honForsRoots P O pkKey HF J := by
    unfold forsRoots honForsRoots
    apply List.map_congr_left
    intro t ht
    rw [List.mem_range] at ht
    simp only [honestSig, List.getElem?_map, List.getElem?_range ht, Option.map_some, Option.getD_some]
    exact HF.climb_ok J t _ ht (hidx t ht)
  refine
    { fors_sk_len := by simp [honestSig]
      fors_au_len := by simp [honestSig]
      fors_path_len := ?_
      ht_wots_len := by simp [honestSig]
      ht_auth_len := by simp [honestSig]
      layer_w_len := ?_
      layer_a_len := ?_
      subset_len := hSlen
      subset_rng := hSrng
      root_ok := ?_ }
  · intro t ht
    simp only [honestSig, List.getElem?_map, List.getElem?_range ht, Option.map_some, Option.getD_some]
    exact HF.auth_len J t _ ht (hidx t ht)
  · intro l hl
    rw [honestSig_htWots P O pkKey vk H HF honKeyKJ msg R l hl]
    unfold wotsSignElems
    rw [List.length_map, List.length_range, encodeChecksum_length]
  · intro l hl
    rw [honestSig_htAuth P O pkKey vk H HF honKeyKJ msg R l hl]
    exact H.auth_len l _ _
  · show verifyHypertree P O pkKey J
        (hCommit O pkKey J (honKeyKJ J)
          (forsRoots P O pkKey J S
            (honestSig P O pkKey vk H HF honKeyKJ msg R).forsSk
            (honestSig P O pkKey vk H HF honKeyKJ msg R).forsAuth))
        (honestSig P O pkKey vk H HF honKeyKJ msg R).htWots
        (honestSig P O pkKey vk H HF honKeyKJ msg R).htAuth P.d 0 = root
    rw [hroots]
    refine (honest_hypertree_complete P O pkKey H _ _ P.d 0 J
      (honCommit P O pkKey HF honKeyKJ J) ?_).trans ?_
    · intro l _ hl
      have hld : l < P.d := by omega
      rw [layerIdx_eq]
      refine ⟨honestSig_htAuth P O pkKey vk H HF honKeyKJ msg R l hld,
        fun h0 => ?_, fun hpos => ?_⟩
      · rw [honestSig_htWots P O pkKey vk H HF honKeyKJ msg R l hld,
          ite_eq_left_iff.mpr (fun h => False.elim (h h0))]
      · rw [honestSig_htWots P O pkKey vk H HF honKeyKJ msg R l hld,
          ite_eq_right_iff.mpr (fun h => by omega)]
    · simp only [hd0, ite_false, Nat.zero_add]
      exact hRoot J hJ

theorem honest_record_valid (P : Params) (O : Oracles)
    (pkKey vk : Hash32)
    (H : HonestHt P O pkKey) (HF : HonestFors P O pkKey) (honKeyKJ : Nat → Hash16)
    (rec : SignRecord)
    (hsig : rec.sig = honestSig P O pkKey vk H HF honKeyKJ rec.msg rec.saltR)
    (hmu  : rec.mu = O.hMsg vk rec.saltR rec.msg)
    (hJ   : rec.leafJ = rec.mu % (2 ^ P.b))
    (hsub : rec.subset = O.hSubset vk rec.leafJ (honKeyKJ rec.leafJ) rec.mu)
    (hSlen : rec.subset.length = P.k)
    (hSrng : ∀ (t x : Nat), rec.subset[t]? = some x → x < 2 ^ P.a) :
    ValidRecord P O pkKey vk H HF honKeyKJ rec := by
  unfold ValidRecord
  rw [hsig]
  have hJm : (O.hMsg vk rec.saltR rec.msg) % (2 ^ P.b) = rec.leafJ := by rw [← hmu, ← hJ]
  refine ⟨rfl, hmu, hJ, by simp [honestSig, hJm], hsub, hSlen, hSrng,
    by simp [honestSig], by simp [honestSig], ?_, by simp [honestSig], by simp [honestSig], ?_⟩
  · intro t x hx
    have htk : t < P.k := by
      have := lt_length_of_getElem?_eq_some _ _ _ hx
      omega
    refine ⟨?_, ?_⟩
    · dsimp only [honestSig]
      rw [List.getElem?_map, List.getElem?_range htk]
      simp only [Option.map_some, ← hmu, ← hJ, ← hsub, hx, Option.getD_some]
    · dsimp only [honestSig]
      rw [List.getElem?_map, List.getElem?_range htk]
      simp only [Option.map_some, ← hmu, ← hJ, ← hsub, hx, Option.getD_some]
  · intro l hl
    refine ⟨by rw [honestSig_htAuth P O pkKey vk H HF honKeyKJ rec.msg rec.saltR l hl, hJm],
      fun h0 => ?_, fun hpos => ?_⟩
    · rw [honestSig_htWots P O pkKey vk H HF honKeyKJ rec.msg rec.saltR l hl,
        ite_eq_left_iff.mpr (fun h => False.elim (h h0)), hJm]
    · rw [honestSig_htWots P O pkKey vk H HF honKeyKJ rec.msg rec.saltR l hl,
        ite_eq_right_iff.mpr (fun h => by omega), hJm]

theorem topRoot_of_height_sum (P : Params) (O : Oracles) (pkKey : Hash32) (H : HonestHt P O pkKey)
    (hsum : (List.range P.d).foldl (fun acc j => acc + P.hL j) 0 = P.b) :
    ∀ leafJ, leafJ < 2 ^ P.b →
      H.treeRoot (P.d - 1) (leafJ / (2 ^ ((List.range P.d).foldl (fun acc j => acc + P.hL j) 0))) =
      H.treeRoot (P.d - 1) 0 := by
  intro leafJ h
  rw [hsum, Nat.div_eq_of_lt h]

/-- Non-vacuity: the hypotheses of `ufors_forgery_classification` are jointly satisfiable. -/
theorem classification_hypotheses_satisfiable (P : Params) (O : Oracles)
    (pkKey vk : Hash32) (root : Hash16)
    (H : HonestHt P O pkKey) (HF : HonestFors P O pkKey) (honKeyKJ : Nat → Hash16)
    (msg : CtxMsg) (R : Salt32)
    (hd1 : 1 ≤ P.d) (hk1 : 1 ≤ P.k)
    (hRoot : ∀ leafJ, leafJ < 2 ^ P.b →
        H.treeRoot (P.d - 1) (leafJ / (2 ^ ((List.range P.d).foldl (fun acc j => acc + P.hL j) 0))) = root)
    (hSlen : (O.hSubset vk ((O.hMsg vk R msg) % (2 ^ P.b))
        (honKeyKJ ((O.hMsg vk R msg) % (2 ^ P.b)))
        (O.hMsg vk R msg)).length = P.k)
    (hSrng : ∀ (t x : Nat),
        (O.hSubset vk ((O.hMsg vk R msg) % (2 ^ P.b))
          (honKeyKJ ((O.hMsg vk R msg) % (2 ^ P.b)))
          (O.hMsg vk R msg))[t]? = some x → x < 2 ^ P.a) :
    ForgeryEvent P O pkKey vk H HF honKeyKJ [] msg
      (honestSig P O pkKey vk H HF honKeyKJ msg R) :=
  ufors_forgery_classification P O pkKey vk root H HF honKeyKJ [] msg _ hd1 hk1 hRoot
    (fun _ h => by cases h)
    (honestSig_verifies P O pkKey vk root H HF honKeyKJ msg R hd1 hRoot hSlen hSrng)
    (fun _ h => by cases h)

/-- Concrete witness for `paramsUfors42` showing the entire stack (oracles, fixtures, completeness,
    classification) is inhabited with zero abstract hypotheses. -/
def dummyOracles42 : Oracles :=
  { forsLeaf    := fun _ _ _ _ => 0,
    chainStep   := fun _ _ _ _ _ _ _ => 0,
    wotsOtkNode := fun _ _ _ _ _ _ _ _ => 0,
    node        := fun _ _ _ _ _ _ _ => 0,
    commitNode  := fun _ _ _ _ _ _ => 0,
    hMsg        := fun _ _ _ => 0,
    hSubset     := fun _ _ _ _ => List.replicate 15 0 }

theorem paramsUfors42_classification_inhabited :
    let O := dummyOracles42
    let H := honestHtOfSecrets paramsUfors42 O 0 (fun _ _ _ _ => 0)
    let HF := honestForsOfSecrets paramsUfors42 O 0 (fun _ _ => 0)
    ForgeryEvent paramsUfors42 O 0 0 H HF (fun _ => 0) [] ⟨0, 0⟩
      (honestSig paramsUfors42 O 0 0 H HF (fun _ => 0) ⟨0, 0⟩ 0) :=
  classification_hypotheses_satisfiable paramsUfors42 dummyOracles42 0 0
    ((honestHtOfSecrets paramsUfors42 dummyOracles42 0 (fun _ _ _ _ => 0)).treeRoot 4 0)
    (honestHtOfSecrets paramsUfors42 dummyOracles42 0 (fun _ _ _ _ => 0))
    (honestForsOfSecrets paramsUfors42 dummyOracles42 0 (fun _ _ => 0))
    (fun _ => 0) ⟨0, 0⟩ 0 (by decide) (by decide)
    (topRoot_of_height_sum paramsUfors42 dummyOracles42 0 _ paramsUfors42_height_sum)
    (by decide)
    (by
      intro t x hx
      have hmem : x ∈ List.replicate 15 0 := List.mem_of_getElem? hx
      have hx0 : x = 0 := List.eq_of_mem_replicate hmem
      rw [hx0]; decide)

#print axioms encodeChecksum_length
#print axioms encodeChecksum_bound
#print axioms msgDigits22_inj
#print axioms encodeChecksum_antichain
#print axioms encodeChecksum_no_forward_forge
#print axioms foldStep_merge
#print axioms foldStepMerge_irrefl
#print axioms foldTree_merge
#print axioms foldTreeMerge_irrefl
#print axioms paramsUfors42_height_sum
#print axioms walkChain_add
#print axioms walkChain_merge
#print axioms chainMerge_irrefl
#print axioms wots_layer_complete
#print axioms climbMerkle_merge
#print axioms climbMerge_irrefl
#print axioms treeAuth_length
#print axioms climb_treeAuth
#print axioms wots_same_value_event
#print axioms wots_diff_value_event
#print axioms wots_event_of_equal_leaf
#print axioms earlierHonestState_honest_false
#print axioms wotsEvent_honest_false
#print axioms verifyHypertree_event
#print axioms honest_hypertree_complete
#print axioms htEvent_honest_false
#print axioms htEvent_split_used_unused
#print axioms honestHtOfSecrets
#print axioms honestForsOfSecrets
#print axioms fors_tree_event_or_honest
#print axioms forsTreeEvent_honest_false
#print axioms ufors_forgery_classification
#print axioms ufors_fresh_message_classification
#print axioms honestSig_verifies
#print axioms honest_record_valid
#print axioms topRoot_of_height_sum
#print axioms classification_hypotheses_satisfiable
#print axioms paramsUfors42_classification_inhabited

/-! ## Section 13: Universal `PID = 0x56` Byte-Serializer and FORS-Parent Address Injectivity -/

/-- Exact 16-byte little-endian tweak header serialization (`PID = 0x56`):
    `0x56 || tag || a || b || le64(idx) || le32(w3)` (used by tags `0x01`, `0x02`, `0x06..0x0A`). -/
def packHdr16 (tag a b idx w3 : Nat) : List Nat :=
  [ 0x56, tag, a, b,
    idx % 256, (idx / 2 ^ 8) % 256, (idx / 2 ^ 16) % 256, (idx / 2 ^ 24) % 256,
    (idx / 2 ^ 32) % 256, (idx / 2 ^ 40) % 256, (idx / 2 ^ 48) % 256, (idx / 2 ^ 56) % 256,
    w3 % 256, (w3 / 2 ^ 8) % 256, (w3 / 2 ^ 16) % 256, (w3 / 2 ^ 24) % 256 ]

theorem packHdr16_length (tag a b idx w3 : Nat) :
    (packHdr16 tag a b idx w3).length = 16 := rfl

/-- Exact 128-byte `03 KDF_SALT` input layout (`PID = 0x56`):
    `0x56 || 0x03 || 0^30 || v(32) || opt_rand(32) || ctx32(32)`. -/
def packKdfSalt128 (v optRand ctx32 : List Nat) : List Nat :=
  [0x56, 0x03] ++ List.replicate 30 0 ++ v ++ optRand ++ ctx32

theorem packKdfSalt128_length (v optRand ctx32 : List Nat)
    (hv : v.length = 32) (ho : optRand.length = 32) (hc : ctx32.length = 32) :
    (packKdfSalt128 v optRand ctx32).length = 128 := by
  simp [packKdfSalt128, hv, ho, hc]

theorem packKdfSalt128_injective (v1 o1 c1 v2 o2 c2 : List Nat)
    (hv1 : v1.length = 32) (ho1 : o1.length = 32) (_hc1 : c1.length = 32)
    (hv2 : v2.length = 32) (ho2 : o2.length = 32) (_hc2 : c2.length = 32)
    (heq : packKdfSalt128 v1 o1 c1 = packKdfSalt128 v2 o2 c2) :
    v1 = v2 ∧ o1 = o2 ∧ c1 = c2 := by
  unfold packKdfSalt128 at heq
  simp only [List.append_assoc] at heq
  have h1 := List.append_cancel_left heq
  have h2 := List.append_cancel_left h1
  have hvo := List.append_inj h2 (by omega)
  have hoc := List.append_inj hvo.2 (by omega)
  exact ⟨hvo.1, hoc.1, hoc.2⟩

/-- Exact 96-byte `04 KDF_MSG` input layout (`PID = 0x56`):
    `0x56 || 0x04 || 0^30 || R(32) || ctx32(32)`. -/
def packKdfMsg96 (saltR ctx32 : List Nat) : List Nat :=
  [0x56, 0x04] ++ List.replicate 30 0 ++ saltR ++ ctx32

theorem packKdfMsg96_length (saltR ctx32 : List Nat)
    (hr : saltR.length = 32) (hc : ctx32.length = 32) :
    (packKdfMsg96 saltR ctx32).length = 96 := by
  simp [packKdfMsg96, hr, hc]

theorem packKdfMsg96_injective (r1 c1 r2 c2 : List Nat)
    (hr1 : r1.length = 32) (_hc1 : c1.length = 32)
    (hr2 : r2.length = 32) (_hc2 : c2.length = 32)
    (heq : packKdfMsg96 r1 c1 = packKdfMsg96 r2 c2) :
    r1 = r2 ∧ c1 = c2 := by
  unfold packKdfMsg96 at heq
  simp only [List.append_assoc] at heq
  have h1 := List.append_cancel_left heq
  have h2 := List.append_cancel_left h1
  exact List.append_inj h2 (by omega)

/-- Exact 60-byte `05 H_SUBSET` input layout (`PID = 0x56`):
    `0x56 || 0x05 || 0^2 || le64(J) || K_J(16) || mu(32)`. -/
def packHSubset60 (idx : Nat) (kJ mu : List Nat) : List Nat :=
  [ 0x56, 0x05, 0x00, 0x00,
    idx % 256, (idx / 2 ^ 8) % 256, (idx / 2 ^ 16) % 256, (idx / 2 ^ 24) % 256,
    (idx / 2 ^ 32) % 256, (idx / 2 ^ 40) % 256, (idx / 2 ^ 48) % 256, (idx / 2 ^ 56) % 256 ] ++ kJ ++ mu

theorem packHSubset60_length (idx : Nat) (kJ mu : List Nat)
    (hk : kJ.length = 16) (hm : mu.length = 32) :
    (packHSubset60 idx kJ mu).length = 60 := by
  simp [packHSubset60, hk, hm]

theorem packHSubset60_injective (idx1 idx2 : Nat) (k1 m1 k2 m2 : List Nat)
    (hi1 : idx1 < 2 ^ 64) (hi2 : idx2 < 2 ^ 64)
    (hk1 : k1.length = 16) (hk2 : k2.length = 16)
    (_hm1 : m1.length = 32) (_hm2 : m2.length = 32)
    (heq : packHSubset60 idx1 k1 m1 = packHSubset60 idx2 k2 m2) :
    idx1 = idx2 ∧ k1 = k2 ∧ m1 = m2 := by
  unfold packHSubset60 at heq
  simp only [List.append_assoc] at heq
  have hsplit := List.append_inj heq (by simp : (12 : Nat) = 12)
  have hhdr := hsplit.1
  simp only [List.cons.injEq, and_true] at hhdr
  have hidx : idx1 = idx2 := by omega
  have hkm := List.append_inj hsplit.2 (by omega)
  exact ⟨hidx, hkm.1, hkm.2⟩

/-- `03 KDF_SALT`, `04 KDF_MSG`, and `05 H_SUBSET` are pairwise disjoint by tag byte (`0x03`, `0x04`, `0x05`). -/
theorem kdfSalt_kdfMsg_hSubset_disjoint
    (v optRand r c1 c2 kJ mu : List Nat) (J : Nat) :
    packKdfSalt128 v optRand c1 ≠ packKdfMsg96 r c2 ∧
    packKdfSalt128 v optRand c1 ≠ packHSubset60 J kJ mu ∧
    packKdfMsg96 r c2 ≠ packHSubset60 J kJ mu := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> simp [packKdfSalt128, packKdfMsg96, packHSubset60] at h

/-- Universal injectivity of the 16-byte little-endian tweak header over all valid field widths. -/
theorem packHdr16_injective
    (tag1 a1 b1 idx1 w1 tag2 a2 b2 idx2 w2 : Nat)
    (_ht1 : tag1 < 256) (_ha1 : a1 < 256) (_hb1 : b1 < 256) (hi1 : idx1 < 2 ^ 64) (hw1 : w1 < 2 ^ 32)
    (_ht2 : tag2 < 256) (_ha2 : a2 < 256) (_hb2 : b2 < 256) (hi2 : idx2 < 2 ^ 64) (hw2 : w2 < 2 ^ 32)
    (heq : packHdr16 tag1 a1 b1 idx1 w1 = packHdr16 tag2 a2 b2 idx2 w2) :
    tag1 = tag2 ∧ a1 = a2 ∧ b1 = b2 ∧ idx1 = idx2 ∧ w1 = w2 := by
  simp only [packHdr16, List.cons.injEq, and_true] at heq
  omega

/-- Universal injectivity of FORS Merkle parent indexing `g / 2^(h+1) = (t * 4096 + x) / 2^(h+1)`
    across all 15 trees, all 12 heights `h < 12`, and all 4,096 leaves `x < 4096`. -/
theorem fors_parent_idx_injective
    (t1 t2 h x1 x2 : Nat)
    (_ht1 : t1 < 15) (_ht2 : t2 < 15) (hh : h < 12) (hx1 : x1 < 4096) (hx2 : x2 < 4096)
    (heq : (t1 * 4096 + x1) / 2 ^ (h + 1) = (t2 * 4096 + x2) / 2 ^ (h + 1)) :
    t1 = t2 ∧ x1 / 2 ^ (h + 1) = x2 / 2 ^ (h + 1) := by
  have hpow : 2 ^ (h + 1) > 0 := Nat.pow_pos (by decide : 0 < 2)
  have hdiv : 2 ^ (h + 1) ∣ 4096 := by
    have : h + 1 ≤ 12 := by omega
    have h12 : 4096 = 2 ^ 12 := by decide
    rw [h12]
    exact Nat.pow_dvd_pow 2 this
  have hq : 4096 / 2 ^ (h + 1) > 0 := Nat.div_pos (Nat.le_of_dvd (by decide) hdiv) hpow
  have hmul : 2 ^ (h + 1) * (4096 / 2 ^ (h + 1)) = 4096 := Nat.mul_div_cancel' hdiv
  have hl1 : (t1 * 4096 + x1) / 2 ^ (h + 1) = t1 * (4096 / 2 ^ (h + 1)) + x1 / 2 ^ (h + 1) := by
    have : t1 * 4096 + x1 = x1 + (2 ^ (h + 1)) * (t1 * (4096 / 2 ^ (h + 1))) := by
      calc t1 * 4096 + x1 = t1 * (2 ^ (h + 1) * (4096 / 2 ^ (h + 1))) + x1 := by rw [hmul]
        _ = x1 + 2 ^ (h + 1) * (t1 * (4096 / 2 ^ (h + 1))) := by
            rw [Nat.add_comm, Nat.mul_left_comm]
    rw [this, Nat.add_mul_div_left _ _ hpow, Nat.add_comm]
  have hl2 : (t2 * 4096 + x2) / 2 ^ (h + 1) = t2 * (4096 / 2 ^ (h + 1)) + x2 / 2 ^ (h + 1) := by
    have : t2 * 4096 + x2 = x2 + (2 ^ (h + 1)) * (t2 * (4096 / 2 ^ (h + 1))) := by
      calc t2 * 4096 + x2 = t2 * (2 ^ (h + 1) * (4096 / 2 ^ (h + 1))) + x2 := by rw [hmul]
        _ = x2 + 2 ^ (h + 1) * (t2 * (4096 / 2 ^ (h + 1))) := by
            rw [Nat.add_comm, Nat.mul_left_comm]
    rw [this, Nat.add_mul_div_left _ _ hpow, Nat.add_comm]
  rw [hl1, hl2] at heq
  have hx1_lt : x1 / 2 ^ (h + 1) < 4096 / 2 ^ (h + 1) := by
    have : x1 < (4096 / 2 ^ (h + 1)) * 2 ^ (h + 1) := by rw [Nat.mul_comm, hmul]; exact hx1
    exact (Nat.div_lt_iff_lt_mul hpow).mpr this
  have hx2_lt : x2 / 2 ^ (h + 1) < 4096 / 2 ^ (h + 1) := by
    have : x2 < (4096 / 2 ^ (h + 1)) * 2 ^ (h + 1) := by rw [Nat.mul_comm, hmul]; exact hx2
    exact (Nat.div_lt_iff_lt_mul hpow).mpr this
  have ht_eq : t1 = t2 := by
    have hd1 : (t1 * (4096 / 2 ^ (h + 1)) + x1 / 2 ^ (h + 1)) / (4096 / 2 ^ (h + 1)) = t1 := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hx1_lt, Nat.zero_add]
    have hd2 : (t2 * (4096 / 2 ^ (h + 1)) + x2 / 2 ^ (h + 1)) / (4096 / 2 ^ (h + 1)) = t2 := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hx2_lt, Nat.zero_add]
    rw [← hd1, heq, hd2]
  subst ht_eq
  exact ⟨rfl, Nat.add_left_cancel heq⟩

/-- Contiguous key-grouped tags (`0x01..0x03` under `sk_seed`, `0x04..0x05` under `vk`,
    `0x06..0x0A` under `pk_key32`) are pairwise disjoint across key domains. -/
theorem tag_groups_disjoint (tSk tVk tPk : Nat)
    (hSk : 0x01 ≤ tSk ∧ tSk ≤ 0x03)
    (hVk : 0x04 ≤ tVk ∧ tVk ≤ 0x05)
    (hPk : 0x06 ≤ tPk ∧ tPk ≤ 0x0A) :
    tSk ≠ tVk ∧ tSk ≠ tPk ∧ tVk ≠ tPk := by
  omega

/-! ## Section 14: Message-Bound Signatures (`MBS`) Distinct-Input Collision Classification -/

/-- **Explicit distinct-input collision classification for `MBS` (`BLINCS_SECURITY_REDUCTION` App. B.2):**
    Given two *distinct* message–context pairs `m1 ≠ m2` that both verify under the same verifying
    key `(pkKey, vk, root)` and the same signature `sig`, at least one explicit distinct-input
    collision occurs along the verification pipeline:
    1. **`hMsg` collision:** `m1 ≠ m2` yet `hMsg(vk, R, m1) = hMsg(vk, R, m2)`; or
    2. **`hSubset` collision:** `mu1 ≠ mu2` at the same leaf `J1 = J2` yet `S1 = S2`; or
    3. **FORS / `H_COMMIT` collision:** `S1 ≠ S2` at the same leaf `J1 = J2` yet `commit1 = commit2`; or
    4. **Hypertree collision:** `(J1, commit1) ≠ (J2, commit2)` yet `verifyHypertree` climbs to the
       exact same top `root` using the identical `sig.htWots` and `sig.htAuth`. -/
theorem blincs56_mbs_collision (P : Params) (O : Oracles)
    (pkKey vk : Hash32) (root : Hash16) (m1 m2 : CtxMsg) (sig : Signature)
    (hm : m1 ≠ m2)
    (h1 : VerifySpec P O pkKey vk root m1 sig)
    (h2 : VerifySpec P O pkKey vk root m2 sig) :
    (m1 ≠ m2 ∧ sigMu O vk m1 sig = sigMu O vk m2 sig) ∨
    (sigMu O vk m1 sig ≠ sigMu O vk m2 sig ∧
      sigLeafJ P O vk m1 sig = sigLeafJ P O vk m2 sig ∧
      sigSubset P O vk m1 sig = sigSubset P O vk m2 sig) ∨
    (sigLeafJ P O vk m1 sig = sigLeafJ P O vk m2 sig ∧
      sigSubset P O vk m1 sig ≠ sigSubset P O vk m2 sig ∧
      sigCommit P O pkKey vk m1 sig = sigCommit P O pkKey vk m2 sig) ∨
    ((sigLeafJ P O vk m1 sig ≠ sigLeafJ P O vk m2 sig ∨
        sigCommit P O pkKey vk m1 sig ≠ sigCommit P O pkKey vk m2 sig) ∧
      verifyHypertree P O pkKey (sigLeafJ P O vk m1 sig) (sigCommit P O pkKey vk m1 sig)
        sig.htWots sig.htAuth P.d 0 =
      verifyHypertree P O pkKey (sigLeafJ P O vk m2 sig) (sigCommit P O pkKey vk m2 sig)
        sig.htWots sig.htAuth P.d 0) := by
  by_cases hmu : sigMu O vk m1 sig = sigMu O vk m2 sig
  · exact Or.inl ⟨hm, hmu⟩
  · by_cases hJ : sigLeafJ P O vk m1 sig = sigLeafJ P O vk m2 sig
    · by_cases hS : sigSubset P O vk m1 sig = sigSubset P O vk m2 sig
      · exact Or.inr (Or.inl ⟨hmu, hJ, hS⟩)
      · by_cases hC : sigCommit P O pkKey vk m1 sig = sigCommit P O pkKey vk m2 sig
        · exact Or.inr (Or.inr (Or.inl ⟨hJ, hS, hC⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨Or.inr hC, h1.root_ok.trans h2.root_ok.symm⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨Or.inl hJ, h1.root_ok.trans h2.root_ok.symm⟩))

#print axioms msgDigits22_last_le
#print axioms checksumVal_ge
#print axioms encodeChecksum_sum_formula
#print axioms encodeChecksum_sum_bounds
#print axioms encodeChecksum_zero
#print axioms encodeChecksum_max
#print axioms ctx_separation_fresh
#print axioms packHdr16_length
#print axioms packHdr16_injective
#print axioms packKdfSalt128_length
#print axioms packKdfSalt128_injective
#print axioms packKdfMsg96_length
#print axioms packKdfMsg96_injective
#print axioms packHSubset60_length
#print axioms packHSubset60_injective
#print axioms kdfSalt_kdfMsg_hSubset_disjoint
#print axioms fors_parent_idx_injective
#print axioms tag_groups_disjoint
#print axioms blincs56_mbs_collision

end Ufors
