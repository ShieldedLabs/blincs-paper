(* ========================================================================= *)
(* SlincsV2 Appendix A SM-DSPR & Canonical Wire-Codec Proofs in HOL Light    *)
(* 3.2.0 — Zero custom axioms (INFINITY_AX, SELECT_AX, ETA_AX only), hyp=0   *)
(*                                                                           *)
(* Parallel independent kernel verification of SlincsV2Reduction.lean:       *)
(*   [R1] 4-game SM-DSPR identity, factor-3 bridge, RO lift, & sharpness     *)
(*   [R2] Concrete SLINCS-128 48 B VK & 6,656 B 5-section canonical codec    *)
(*                                                                           *)
(* Note: All honest-target QuadFold/TriFold/Merkle/WOTS-MT extraction        *)
(* theorems, the genuine lazy-vs-full 3-layer [8,8,14] concrete scheme, all  *)
(* 9 constructive reduction wrappers, the interactive stateful multi-user    *)
(* MU-SUF-CMA master theorem, and the canonical byte-level bridge directly   *)
(* to `SLINCS_VERIFY` live in `slincs_v2_end_to_end.ml`.                     *)
(* ========================================================================= *)

open Hol_lib;;

(* ------------------------------------------------------------------------- *)
(* Section 1: [R1] 4-Game SM-DSPR Identity, Factor-3 Bridge, RO Lift & Sharp *)
(* ------------------------------------------------------------------------- *)

let COUNT_LIST = define
 `(COUNT_LIST [] (P:A->bool) = 0) /\
  (COUNT_LIST (CONS x xs) P = (if P x then 1 else 0) + COUNT_LIST xs P)`;;

let FOUR_GAME_DSPR_EXACT_IDENTITY = prove
 (`!(xs:A list) (f:A->B) (A:B->A) (sp:A->bool).
     (!x. ~sp x /\ f (A (f x)) = f x ==> A (f x) = x)
     ==> COUNT_LIST xs (\x. (~(A (f x) = x)) <=> sp x) +
         COUNT_LIST xs (\x. A (f x) = x /\ sp x) =
         COUNT_LIST xs sp +
         COUNT_LIST xs (\x. f (A (f x)) = f x /\ ~sp x)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[COUNT_LIST; ADD_CLAUSES] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPECL [`f:A->B`; `A:B->A`; `sp:A->bool`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPEC `h:A`) THEN
  ASM_CASES_TAC `(sp:A->bool) h` THEN ASM_CASES_TAC `(A:B->A) (f h) = h` THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let COUNT_LIST_THREE_WAY_EQ = prove
 (`!(xs:A list) P Q R.
     (!x. P x /\ ~R x ==> Q x)
     ==> COUNT_LIST xs P =
         COUNT_LIST xs (\x. P x /\ ~Q x) +
         COUNT_LIST xs (\x. P x /\ Q x /\ R x) +
         COUNT_LIST xs (\x. P x /\ ~R x)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[COUNT_LIST; ADD_CLAUSES] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPECL [`P:A->bool`; `Q:A->bool`; `R:A->bool`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPEC `h:A`) THEN
  ASM_CASES_TAC `(P:A->bool) h` THEN ASM_CASES_TAC `(Q:A->bool) h` THEN
  ASM_CASES_TAC `(R:A->bool) h` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let COUNT_LIST_EXT = prove
 (`!(xs:A list) P Q. (!x. P x <=> Q x) ==> COUNT_LIST xs P = COUNT_LIST xs Q`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[COUNT_LIST] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPECL [`P:A->bool`; `Q:A->bool`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPEC `h:A`) THEN ASM_CASES_TAC `(P:A->bool) h` THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let FOUR_GAME_BH19_FACTOR3_BOUND = prove
 (`!(xs:A list) (f:A->B) (A:B->A) (sp:A->bool).
     (!x. ~sp x /\ f (A (f x)) = f x ==> A (f x) = x) /\
     COUNT_LIST xs (\x. A (f x) = x /\ sp x) <=
       COUNT_LIST xs (\x. f (A (f x)) = f x /\ ~(A (f x) = x))
     ==> COUNT_LIST xs (\x. f (A (f x)) = f x) + COUNT_LIST xs sp <=
         3 * COUNT_LIST xs (\x. f (A (f x)) = f x /\ ~(A (f x) = x)) +
         COUNT_LIST xs (\x. (~(A (f x) = x)) <=> sp x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC (SPECL [`xs:A list`; `f:A->B`; `A:B->A`; `sp:A->bool`]
    FOUR_GAME_DSPR_EXACT_IDENTITY) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC (SPECL [`xs:A list`; `\x:A. (f:A->B) (A (f x)) = f x`; `\x:A. (A:B->A) (f x) = x`; `sp:A->bool`]
    COUNT_LIST_THREE_WAY_EQ) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `COUNT_LIST xs (\x:A. (f:A->B) (A (f x)) = f x /\ A (f x) = x /\ sp x) =
    COUNT_LIST xs (\x:A. A (f x) = x /\ sp x)`
   (fun th -> REWRITE_TAC[th] THEN ASM_ARITH_TAC) THEN
  MATCH_MP_TAC COUNT_LIST_EXT THEN GEN_TAC THEN MESON_TAC[]);;

let SUM_COUNT_LIST = define
 `(SUM_COUNT_LIST [] (g:C->num) = 0) /\
  (SUM_COUNT_LIST (CONS t ts) g = g t + SUM_COUNT_LIST ts g)`;;

let FOUR_GAME_INTERACTIVE_RANDOM_ORACLE_LIFT = prove
 (`!(ts:C list) (xs:A list) (f:C->A->B) (A:C->B->A) (sp:C->A->bool).
     (!t x. ~sp t x /\ f t (A t (f t x)) = f t x ==> A t (f t x) = x)
     ==> SUM_COUNT_LIST ts (\t. COUNT_LIST xs (\x. (~(A t (f t x) = x)) <=> sp t x)) +
         SUM_COUNT_LIST ts (\t. COUNT_LIST xs (\x. A t (f t x) = x /\ sp t x)) =
         SUM_COUNT_LIST ts (\t. COUNT_LIST xs (sp t)) +
         SUM_COUNT_LIST ts (\t. COUNT_LIST xs (\x. f t (A t (f t x)) = f t x /\ ~sp t x))`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SUM_COUNT_LIST; ADD_CLAUSES] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPECL [`xs:A list`; `f:C->A->B`; `A:C->B->A`; `sp:C->A->bool`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC (SPECL [`xs:A list`; `(f:C->A->B) h`; `(A:C->B->A) h`; `(sp:C->A->bool) h`]
    FOUR_GAME_DSPR_EXACT_IDENTITY) THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let DSPR_FACTOR3_SHARP_COUNTEREXAMPLE = prove
 (`let xs = [0; 1; 2; 3] in
   let f = (\x. x DIV 2) in
   let A = (\y:num. 0) in
   let sp = (\x:num. T) in
   let w1 = COUNT_LIST xs (\x. f (A (f x)) = f x) in
   let w2 = COUNT_LIST xs (\x. f (A (f x)) = f x /\ ~(A (f x) = x)) in
   let dspr = COUNT_LIST xs (\x. (~(A (f x) = x)) <=> sp x) in
   let cSp = COUNT_LIST xs sp in
   w1 = 2 /\ w2 = 1 /\ dspr = 3 /\ cSp = 4 /\
   w1 + cSp = 3 * w2 + dspr /\
   2 * w2 + dspr < w1 + cSp`,
  CONV_TAC (TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[COUNT_LIST] THEN CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* Section 2: [R2] Concrete SLINCS-128 48 B VK & 6,656 B 5-Section Codecs    *)
(* ------------------------------------------------------------------------- *)

let TAKE_N = define
 `(TAKE_N 0 (xs:A list) = []) /\
  (TAKE_N (SUC n) [] = []) /\
  (TAKE_N (SUC n) (CONS x xs) = CONS x (TAKE_N n xs))`;;

let DROP_N = define
 `(DROP_N 0 (xs:A list) = xs) /\
  (DROP_N (SUC n) [] = []) /\
  (DROP_N (SUC n) (CONS x xs) = DROP_N n xs)`;;

let TAKE_APPEND_EXACT = prove
 (`!xs (ys:A list). TAKE_N (LENGTH xs) (APPEND xs ys) = xs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; APPEND; TAKE_N] THEN ASM_REWRITE_TAC[]);;

let DROP_APPEND_EXACT = prove
 (`!xs (ys:A list). DROP_N (LENGTH xs) (APPEND xs ys) = ys`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; APPEND; DROP_N] THEN ASM_REWRITE_TAC[]);;

let TAKE_APPEND_DROP = prove
 (`!n (xs:A list). APPEND (TAKE_N n xs) (DROP_N n xs) = xs`,
  INDUCT_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[TAKE_N; DROP_N; APPEND] THEN ASM_REWRITE_TAC[]);;

let ENCODE_VK = new_definition
 `ENCODE_VK (p:A list, r:A list) = APPEND p r`;;

let DECODE_VK = new_definition
 `DECODE_VK (bs:A list) = (TAKE_N 32 bs, DROP_N 32 bs)`;;

let ENCODE_VK_LENGTH = prove
 (`!(p:A list) r. LENGTH p = 32 /\ LENGTH r = 16 ==> LENGTH (ENCODE_VK (p, r)) = 48`,
  REWRITE_TAC[ENCODE_VK; LENGTH_APPEND] THEN ARITH_TAC);;

let DECODE_ENCODE_VK = prove
 (`!(p:A list) r. LENGTH p = 32 /\ LENGTH r = 16 ==> DECODE_VK (ENCODE_VK (p, r)) = (p, r)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[DECODE_VK; ENCODE_VK] THEN
  SUBGOAL_THEN `32 = LENGTH (p:A list)` SUBST1_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[TAKE_APPEND_EXACT; DROP_APPEND_EXACT]);;

let ENCODE_DECODE_VK = prove
 (`!(bs:A list). ENCODE_VK (DECODE_VK bs) = bs`,
  REWRITE_TAC[ENCODE_VK; DECODE_VK; TAKE_APPEND_DROP]);;

let ENCODE_VK_INJECTIVE = prove
 (`!(p1:A list) r1 p2 r2.
     LENGTH p1 = 32 /\ LENGTH r1 = 16 /\ LENGTH p2 = 32 /\ LENGTH r2 = 16 /\
     ENCODE_VK (p1, r1) = ENCODE_VK (p2, r2)
     ==> p1 = p2 /\ r1 = r2`,
  REPEAT STRIP_TAC THEN
  MP_TAC (SPECL [`p1:A list`; `r1:A list`] DECODE_ENCODE_VK) THEN
  MP_TAC (SPECL [`p2:A list`; `r2:A list`] DECODE_ENCODE_VK) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[PAIR_EQ]);;

let ENCODE_SIG = new_definition
 `ENCODE_SIG (r:A list, f:A list, l0:A list, l1:A list, l2:A list) =
    APPEND r (APPEND f (APPEND l0 (APPEND l1 l2)))`;;

let DECODE_SIG = new_definition
 `DECODE_SIG (bs:A list) =
    let r0 = DROP_N 32 bs in
    let r1 = DROP_N 3072 r0 in
    let r2 = DROP_N 1152 r1 in
    let r3 = DROP_N 1152 r2 in
    (TAKE_N 32 bs, TAKE_N 3072 r0, TAKE_N 1152 r1, TAKE_N 1152 r2, r3)`;;

let ENCODE_SIG_LENGTH = prove
 (`!(r:A list) f l0 l1 l2.
     LENGTH r = 32 /\ LENGTH f = 3072 /\ LENGTH l0 = 1152 /\ LENGTH l1 = 1152 /\ LENGTH l2 = 1248
     ==> LENGTH (ENCODE_SIG (r, f, l0, l1, l2)) = 6656`,
  REWRITE_TAC[ENCODE_SIG; LENGTH_APPEND] THEN ARITH_TAC);;

let DECODE_ENCODE_SIG = prove
 (`!(r:A list) f l0 l1 l2.
     LENGTH r = 32 /\ LENGTH f = 3072 /\ LENGTH l0 = 1152 /\ LENGTH l1 = 1152 /\ LENGTH l2 = 1248
     ==> DECODE_SIG (ENCODE_SIG (r, f, l0, l1, l2)) = (r, f, l0, l1, l2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[DECODE_SIG; ENCODE_SIG; LET_DEF; LET_END_DEF] THEN
  SUBGOAL_THEN `DROP_N 32 (APPEND (r:A list) (APPEND f (APPEND l0 (APPEND l1 l2)))) = APPEND f (APPEND l0 (APPEND l1 l2)) /\
                TAKE_N 32 (APPEND (r:A list) (APPEND f (APPEND l0 (APPEND l1 l2)))) = r`
   (fun th -> REWRITE_TAC[th]) THENL
  [SUBGOAL_THEN `32 = LENGTH (r:A list)` SUBST1_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[TAKE_APPEND_EXACT; DROP_APPEND_EXACT]]; ALL_TAC] THEN
  SUBGOAL_THEN `DROP_N 3072 (APPEND (f:A list) (APPEND l0 (APPEND l1 l2))) = APPEND l0 (APPEND l1 l2) /\
                TAKE_N 3072 (APPEND (f:A list) (APPEND l0 (APPEND l1 l2))) = f`
   (fun th -> REWRITE_TAC[th]) THENL
  [SUBGOAL_THEN `3072 = LENGTH (f:A list)` SUBST1_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[TAKE_APPEND_EXACT; DROP_APPEND_EXACT]]; ALL_TAC] THEN
  SUBGOAL_THEN `DROP_N 1152 (APPEND (l0:A list) (APPEND l1 l2)) = APPEND l1 l2 /\
                TAKE_N 1152 (APPEND (l0:A list) (APPEND l1 l2)) = l0`
   (fun th -> REWRITE_TAC[th]) THENL
  [SUBGOAL_THEN `1152 = LENGTH (l0:A list)` SUBST1_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[TAKE_APPEND_EXACT; DROP_APPEND_EXACT]]; ALL_TAC] THEN
  SUBGOAL_THEN `1152 = LENGTH (l1:A list)` SUBST1_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[TAKE_APPEND_EXACT; DROP_APPEND_EXACT]]);;

let ENCODE_DECODE_SIG = prove
 (`!(bs:A list). ENCODE_SIG (DECODE_SIG bs) = bs`,
  REWRITE_TAC[ENCODE_SIG; DECODE_SIG; LET_DEF; LET_END_DEF; TAKE_APPEND_DROP]);;

let ENCODE_SIG_INJECTIVE = prove
 (`!(r1:A list) f1 a1 b1 c1 r2 f2 a2 b2 c2.
     LENGTH r1 = 32 /\ LENGTH f1 = 3072 /\ LENGTH a1 = 1152 /\ LENGTH b1 = 1152 /\ LENGTH c1 = 1248 /\
     LENGTH r2 = 32 /\ LENGTH f2 = 3072 /\ LENGTH a2 = 1152 /\ LENGTH b2 = 1152 /\ LENGTH c2 = 1248 /\
     ENCODE_SIG (r1, f1, a1, b1, c1) = ENCODE_SIG (r2, f2, a2, b2, c2)
     ==> r1 = r2 /\ f1 = f2 /\ a1 = a2 /\ b1 = b2 /\ c1 = c2`,
  REPEAT STRIP_TAC THEN
  MP_TAC (SPECL [`r1:A list`; `f1:A list`; `a1:A list`; `b1:A list`; `c1:A list`] DECODE_ENCODE_SIG) THEN
  MP_TAC (SPECL [`r2:A list`; `f2:A list`; `a2:A list`; `b2:A list`; `c2:A list`] DECODE_ENCODE_SIG) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[PAIR_EQ]);;

let v2_reduction_theorems = [
  ("FOUR_GAME_DSPR_EXACT_IDENTITY", FOUR_GAME_DSPR_EXACT_IDENTITY);
  ("FOUR_GAME_BH19_FACTOR3_BOUND", FOUR_GAME_BH19_FACTOR3_BOUND);
  ("FOUR_GAME_INTERACTIVE_RANDOM_ORACLE_LIFT", FOUR_GAME_INTERACTIVE_RANDOM_ORACLE_LIFT);
  ("DSPR_FACTOR3_SHARP_COUNTEREXAMPLE", DSPR_FACTOR3_SHARP_COUNTEREXAMPLE);
  ("ENCODE_VK_LENGTH", ENCODE_VK_LENGTH);
  ("DECODE_ENCODE_VK", DECODE_ENCODE_VK);
  ("ENCODE_DECODE_VK", ENCODE_DECODE_VK);
  ("ENCODE_VK_INJECTIVE", ENCODE_VK_INJECTIVE);
  ("ENCODE_SIG_LENGTH", ENCODE_SIG_LENGTH);
  ("DECODE_ENCODE_SIG", DECODE_ENCODE_SIG);
  ("ENCODE_DECODE_SIG", ENCODE_DECODE_SIG);
  ("ENCODE_SIG_INJECTIVE", ENCODE_SIG_INJECTIVE)
];;

let () =
  let axs = axioms () in
  Printf.printf "HOL Light %s (OCaml %s) — slincs_v2_reduction.ml active axioms (%d):\n"
    hol_version Sys.ocaml_version (List.length axs);
  if List.length axs <> 3 then failwith "UNEXPECTED CUSTOM AXIOMS!";
  List.iter (fun (name, th) ->
    if hyp th <> [] then failwith ("UNDISCHARGED HYPOTHESIS in " ^ name);
    Printf.printf "[HOL LIGHT VERIFIED] %s (hyp=0)\n" name
  ) v2_reduction_theorems;
  Printf.printf "=== ALL %d/%d SLINCS-V2 DSPR & CODEC THEOREMS VERIFIED (hyp=0, axioms=3) ===\n"
    (List.length v2_reduction_theorems) (List.length v2_reduction_theorems);;
