(* ========================================================================= *)
(* SlincsV2 Reduction, Extraction & Wire-Codec Proofs in HOL Light 3.2.0     *)
(* Zero custom axioms (INFINITY_AX, SELECT_AX, ETA_AX only), hyp th = []     *)
(*                                                                           *)
(* Parallel independent kernel verification of SlincsV2Reduction.lean:       *)
(*   [R1] 4-game SM-DSPR identity, factor-3 bridge, RO lift, & sharpness     *)
(*   [R2] Position-exact 4-ary QuadFold (16->4->1, 64->16->4->1) & TriFold   *)
(*   [R3] Generic binary Merkle path exact TCR extraction (incl. eq-leaf)    *)
(*   [R4] WOTS-MT constant-sum antichain & general-w chain-suffix (w=5)      *)
(*   [R5] Event-level SUF-CMA telescoping reduction (3 SM-UD hops)           *)
(*   [R6] Concrete SLINCS-128 48 B VK & 6,656 B 5-section codec + bridge     *)
(* ========================================================================= *)

open Hol_lib;;

(* ------------------------------------------------------------------------- *)
(* Section 1: [R1] 4-Game SM-DSPR Identity, Factor-3 Bridge, RO Lift & Sharp *)
(* ------------------------------------------------------------------------- *)

let COUNT_LIST = define
 `(COUNT_LIST [] (P:A->bool) = 0) /\
  (COUNT_LIST (CONS x xs) P = (if P x then 1 else 0) + COUNT_LIST xs P)`;;

let COUNT_LIST_MONO = prove
 (`!(xs:A list) P Q. (!x. P x ==> Q x) ==> COUNT_LIST xs P <= COUNT_LIST xs Q`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[COUNT_LIST; LE_REFL] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPECL [`P:A->bool`; `Q:A->bool`]) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM (MP_TAC o SPEC `h:A`) THEN
  COND_CASES_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC);;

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
(* Section 2: [R2] Position-Exact QuadFold (16->4->1, 64->16->4->1) & TriFold*)
(* ------------------------------------------------------------------------- *)

let QUAD_ROUND = define
 `(QUAD_ROUND (H:num->num->(A#A#A#A)->A) lv [] grp = []) /\
  (QUAD_ROUND H lv [a] grp = []) /\
  (QUAD_ROUND H lv [a; b] grp = []) /\
  (QUAD_ROUND H lv [a; b; c] grp = []) /\
  (QUAD_ROUND H lv (CONS a (CONS b (CONS c (CONS d rest)))) grp =
     CONS (H lv grp (a, b, c, d)) (QUAD_ROUND H lv rest (SUC grp)))`;;

let QUAD_ROUND_LENGTH = prove
 (`!H lv (xs:A list) grp. LENGTH (QUAD_ROUND H lv xs grp) = LENGTH xs DIV 4`,
  GEN_TAC THEN GEN_TAC THEN
  SUBGOAL_THEN `!n (xs:A list) grp. LENGTH xs <= n ==> LENGTH (QUAD_ROUND H lv xs grp) = LENGTH xs DIV 4`
   (fun th -> REPEAT GEN_TAC THEN MATCH_MP_TAC th THEN EXISTS_TAC `LENGTH (xs:A list)` THEN REWRITE_TAC[LE_REFL]) THEN
  INDUCT_TAC THEN REPEAT STRIP_TAC THENL
  [SUBGOAL_THEN `xs:A list = []` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM LENGTH_EQ_NIL] THEN ASM_ARITH_TAC;
    REWRITE_TAC[QUAD_ROUND; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
   MP_TAC (ISPEC `xs:A list` list_CASES) THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[QUAD_ROUND; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
   MP_TAC (ISPEC `t:A list` list_CASES) THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[QUAD_ROUND; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
   MP_TAC (ISPEC `t':A list` list_CASES) THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[QUAD_ROUND; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
   MP_TAC (ISPEC `t'':A list` list_CASES) THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[QUAD_ROUND; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
   ASM_REWRITE_TAC[QUAD_ROUND; LENGTH] THEN
   FIRST_X_ASSUM (MP_TAC o SPECL [`t''':A list`; `SUC grp`]) THEN
   ANTS_TAC THENL [RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `xs = CONS (h:A) t`; ASSUME `t = CONS (h':A) t'`;
     ASSUME `t' = CONS (h'':A) t''`; ASSUME `t'' = CONS (h''':A) t'''`; LENGTH]) THEN ASM_ARITH_TAC; ALL_TAC] THEN
   DISCH_THEN SUBST1_TAC THEN
   SUBGOAL_THEN `SUC (SUC (SUC (SUC (LENGTH (t''':A list))))) = 1 * 4 + LENGTH t'''` SUBST1_TAC THENL
   [ARITH_TAC; REWRITE_TAC[DIV_MULT_ADD; ARITH_RULE `~(4 = 0)`] THEN ARITH_TAC]]);;

let QUAD_ROUND_EXACT_TCR = prove
 (`!H lv (xs:A list) (ys:A list) grp.
     LENGTH xs = LENGTH ys /\ (?k. LENGTH xs = 4 * k) /\
     ~(xs = ys) /\ QUAD_ROUND H lv xs grp = QUAD_ROUND H lv ys grp
     ==> ?g q1 q2. ~(q1 = q2) /\ H lv g q1 = H lv g q2`,
  GEN_TAC THEN GEN_TAC THEN
  SUBGOAL_THEN
   `!k (xs:A list) (ys:A list) grp.
      LENGTH xs = 4 * k /\ LENGTH ys = 4 * k /\
      ~(xs = ys) /\ QUAD_ROUND H lv xs grp = QUAD_ROUND H lv ys grp
      ==> ?g q1 q2. ~(q1 = q2) /\ H lv g q1 = H lv g q2`
   (fun th -> REPEAT STRIP_TAC THEN MATCH_MP_TAC th THEN EXISTS_TAC `k:num` THEN ASM_MESON_TAC[]) THEN
  INDUCT_TAC THEN REPEAT STRIP_TAC THENL
  [SUBGOAL_THEN `xs:A list = [] /\ ys:A list = []` (fun th -> ASM_MESON_TAC[th]) THEN
   CONJ_TAC THEN REWRITE_TAC[GSYM LENGTH_EQ_NIL] THEN ASM_ARITH_TAC;
   MP_TAC (ISPEC `xs:A list` list_CASES) THEN STRIP_TAC THENL
   [UNDISCH_TAC `LENGTH (xs:A list) = 4 * SUC k` THEN ASM_REWRITE_TAC[LENGTH] THEN ARITH_TAC; ALL_TAC] THEN
   MP_TAC (ISPEC `t:A list` list_CASES) THEN STRIP_TAC THENL
   [UNDISCH_TAC `LENGTH (xs:A list) = 4 * SUC k` THEN ASM_REWRITE_TAC[LENGTH] THEN ARITH_TAC; ALL_TAC] THEN
   MP_TAC (ISPEC `t':A list` list_CASES) THEN STRIP_TAC THENL
   [UNDISCH_TAC `LENGTH (xs:A list) = 4 * SUC k` THEN ASM_REWRITE_TAC[LENGTH] THEN ARITH_TAC; ALL_TAC] THEN
   MP_TAC (ISPEC `t'':A list` list_CASES) THEN STRIP_TAC THENL
   [UNDISCH_TAC `LENGTH (xs:A list) = 4 * SUC k` THEN ASM_REWRITE_TAC[LENGTH] THEN ARITH_TAC; ALL_TAC] THEN
   MP_TAC (ISPEC `ys:A list` list_CASES) THEN STRIP_TAC THENL
   [UNDISCH_TAC `LENGTH (ys:A list) = 4 * SUC k` THEN ASM_REWRITE_TAC[LENGTH] THEN ARITH_TAC; ALL_TAC] THEN
   MP_TAC (ISPEC `t'''':A list` list_CASES) THEN STRIP_TAC THENL
   [UNDISCH_TAC `LENGTH (ys:A list) = 4 * SUC k` THEN ASM_REWRITE_TAC[LENGTH] THEN ARITH_TAC; ALL_TAC] THEN
   MP_TAC (ISPEC `t''''':A list` list_CASES) THEN STRIP_TAC THENL
   [UNDISCH_TAC `LENGTH (ys:A list) = 4 * SUC k` THEN ASM_REWRITE_TAC[LENGTH] THEN ARITH_TAC; ALL_TAC] THEN
   MP_TAC (ISPEC `t'''''':A list` list_CASES) THEN STRIP_TAC THENL
   [UNDISCH_TAC `LENGTH (ys:A list) = 4 * SUC k` THEN ASM_REWRITE_TAC[LENGTH] THEN ARITH_TAC; ALL_TAC] THEN
   UNDISCH_TAC `QUAD_ROUND H lv (xs:A list) grp = QUAD_ROUND H lv ys grp` THEN
   UNDISCH_TAC `~(xs:A list = ys)` THEN
   UNDISCH_TAC `LENGTH (ys:A list) = 4 * SUC k` THEN
   UNDISCH_TAC `LENGTH (xs:A list) = 4 * SUC k` THEN
   ASM_REWRITE_TAC[QUAD_ROUND; CONS_11; LENGTH] THEN
   REPEAT STRIP_TAC THEN
   ASM_CASES_TAC `((h:A),(h':A),(h'':A),(h''':A)) = ((h'''':A),(h''''':A),(h'''''':A),(h''''''':A))` THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`t''':A list`; `t''''''':A list`; `SUC grp`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY ASM_ARITH_TAC THEN
    ASM_MESON_TAC[PAIR_EQ];
    MAP_EVERY EXISTS_TAC [`grp:num`; `((h:A),(h':A),(h'':A),(h''':A))`;
      `((h'''':A),(h''''':A),(h'''''':A),(h''''''':A))`] THEN
    ASM_REWRITE_TAC[]]]);;

let QUAD_FOLD16 = new_definition
 `QUAD_FOLD16 H (xs:A list) = QUAD_ROUND H 1 (QUAD_ROUND H 0 xs 0) 0`;;

let QUAD_FOLD64 = new_definition
 `QUAD_FOLD64 H (xs:A list) = QUAD_ROUND H 2 (QUAD_ROUND H 1 (QUAD_ROUND H 0 xs 0) 0) 0`;;

let QUAD_FOLD16_EXACT_TCR = prove
 (`!H (xs:A list) (ys:A list).
     LENGTH xs = 16 /\ LENGTH ys = 16 /\ ~(xs = ys) /\
     QUAD_FOLD16 H xs = QUAD_FOLD16 H ys
     ==> ?lv g q1 q2. lv < 2 /\ ~(q1 = q2) /\ H lv g q1 = H lv g q2`,
  REWRITE_TAC[QUAD_FOLD16] THEN REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `QUAD_ROUND H 0 (xs:A list) 0 = QUAD_ROUND H 0 ys 0` THENL
  [EXISTS_TAC `0` THEN
   MP_TAC (SPECL [`H:num->num->(A#A#A#A)->A`; `0`; `xs:A list`; `ys:A list`; `0`]
     QUAD_ROUND_EXACT_TCR) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN EXISTS_TAC `4` THEN ARITH_TAC;
     STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`g:num`; `q1:A#A#A#A`; `q2:A#A#A#A`] THEN
     ASM_REWRITE_TAC[ARITH_RULE `0 < 2`]];
   EXISTS_TAC `1` THEN
   MP_TAC (SPECL [`H:num->num->(A#A#A#A)->A`; `1`; `QUAD_ROUND H 0 (xs:A list) 0`;
     `QUAD_ROUND H 0 (ys:A list) 0`; `0`] QUAD_ROUND_EXACT_TCR) THEN
   ANTS_TAC THENL
   [ASM_REWRITE_TAC[QUAD_ROUND_LENGTH] THEN CONV_TAC NUM_REDUCE_CONV THEN
    EXISTS_TAC `1` THEN ARITH_TAC;
    STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`g:num`; `q1:A#A#A#A`; `q2:A#A#A#A`] THEN
    ASM_REWRITE_TAC[ARITH_RULE `1 < 2`]]]);;

let QUAD_FOLD64_EXACT_TCR = prove
 (`!H (xs:A list) (ys:A list).
     LENGTH xs = 64 /\ LENGTH ys = 64 /\ ~(xs = ys) /\
     QUAD_FOLD64 H xs = QUAD_FOLD64 H ys
     ==> ?lv g q1 q2. lv < 3 /\ ~(q1 = q2) /\ H lv g q1 = H lv g q2`,
  REWRITE_TAC[QUAD_FOLD64] THEN REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `QUAD_ROUND H 0 (xs:A list) 0 = QUAD_ROUND H 0 ys 0` THENL
  [EXISTS_TAC `0` THEN
   MP_TAC (SPECL [`H:num->num->(A#A#A#A)->A`; `0`; `xs:A list`; `ys:A list`; `0`]
     QUAD_ROUND_EXACT_TCR) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN EXISTS_TAC `16` THEN ARITH_TAC;
     STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`g:num`; `q1:A#A#A#A`; `q2:A#A#A#A`] THEN
     ASM_REWRITE_TAC[ARITH_RULE `0 < 3`]];
   ASM_CASES_TAC `QUAD_ROUND H 1 (QUAD_ROUND H 0 (xs:A list) 0) 0 =
                  QUAD_ROUND H 1 (QUAD_ROUND H 0 ys 0) 0` THENL
   [EXISTS_TAC `1` THEN
    MP_TAC (SPECL [`H:num->num->(A#A#A#A)->A`; `1`; `QUAD_ROUND H 0 (xs:A list) 0`;
      `QUAD_ROUND H 0 (ys:A list) 0`; `0`] QUAD_ROUND_EXACT_TCR) THEN
    ANTS_TAC THENL
    [ASM_REWRITE_TAC[QUAD_ROUND_LENGTH] THEN CONV_TAC NUM_REDUCE_CONV THEN
     EXISTS_TAC `4` THEN ARITH_TAC;
     STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`g:num`; `q1:A#A#A#A`; `q2:A#A#A#A`] THEN
     ASM_REWRITE_TAC[ARITH_RULE `1 < 3`]];
    EXISTS_TAC `2` THEN
    MP_TAC (SPECL [`H:num->num->(A#A#A#A)->A`; `2`;
      `QUAD_ROUND H 1 (QUAD_ROUND H 0 (xs:A list) 0) 0`;
      `QUAD_ROUND H 1 (QUAD_ROUND H 0 (ys:A list) 0) 0`; `0`] QUAD_ROUND_EXACT_TCR) THEN
    ANTS_TAC THENL
    [ASM_REWRITE_TAC[QUAD_ROUND_LENGTH] THEN CONV_TAC NUM_REDUCE_CONV THEN
     EXISTS_TAC `1` THEN ARITH_TAC;
     STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`g:num`; `q1:A#A#A#A`; `q2:A#A#A#A`] THEN
     ASM_REWRITE_TAC[ARITH_RULE `2 < 3`]]]]);;

(* ------------------------------------------------------------------------- *)
(* Section 3: [R3] Generic Binary Merkle Path Exact SM-TCR Extraction        *)
(* ------------------------------------------------------------------------- *)

let MERKLE_EVAL = define
 `(MERKLE_EVAL (H:num->num->A->A->A) lvl idx v [] = v) /\
  (MERKLE_EVAL H lvl idx v (CONS sib rest) =
     let parent = if idx MOD 2 = 0 then H (SUC lvl) (idx DIV 2) v sib
                  else H (SUC lvl) (idx DIV 2) sib v in
     MERKLE_EVAL H (SUC lvl) (idx DIV 2) parent rest)`;;

let MERKLE_EVAL_EXACT_TCR = prove
 (`!(H:num->num->A->A->A) p1 p2 lvl idx v1 v2.
     LENGTH p1 = LENGTH p2 /\
     (~(v1 = v2) \/ ~(p1 = p2)) /\
     MERKLE_EVAL H lvl idx v1 p1 = MERKLE_EVAL H lvl idx v2 p2
     ==> ?h u l1 r1 l2 r2. (~(l1 = l2) \/ ~(r1 = r2)) /\ H h u l1 r1 = H h u l2 r2`,
  GEN_TAC THEN LIST_INDUCT_TAC THENL
  [LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; NOT_SUC; MERKLE_EVAL] THEN
   MESON_TAC[];
   LIST_INDUCT_TAC THENL
   [REWRITE_TAC[LENGTH; NOT_SUC];
    REWRITE_TAC[LENGTH; SUC_INJ] THEN
    REPEAT GEN_TAC THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[MERKLE_EVAL; LET_DEF; LET_END_DEF]) THEN
    ABBREV_TAC `par1 = if idx MOD 2 = 0 then (H:num->num->A->A->A) (SUC lvl) (idx DIV 2) v1 h
                       else H (SUC lvl) (idx DIV 2) h v1` THEN
    ABBREV_TAC `par2 = if idx MOD 2 = 0 then (H:num->num->A->A->A) (SUC lvl) (idx DIV 2) v2 h'
                       else H (SUC lvl) (idx DIV 2) h' v2` THEN
    ASM_CASES_TAC `par1:A = par2` THENL
    [ASM_CASES_TAC `v1:A = v2 /\ h:A = h'` THENL
     [FIRST_X_ASSUM (MP_TAC o SPECL [`t':A list`; `SUC lvl`; `idx DIV 2`; `par1:A`; `par2:A`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_MESON_TAC[CONS_11];
      ASM_CASES_TAC `idx MOD 2 = 0` THENL
      [MAP_EVERY EXISTS_TAC [`SUC lvl`; `idx DIV 2`; `v1:A`; `h:A`; `v2:A`; `h':A`] THEN
       CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
       EXPAND_TAC "par1" THEN EXPAND_TAC "par2" THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
       MAP_EVERY EXISTS_TAC [`SUC lvl`; `idx DIV 2`; `h:A`; `v1:A`; `h':A`; `v2:A`] THEN
       CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
       EXPAND_TAC "par1" THEN EXPAND_TAC "par2" THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]];
     FIRST_X_ASSUM (MP_TAC o SPECL [`t':A list`; `SUC lvl`; `idx DIV 2`; `par1:A`; `par2:A`]) THEN
     ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]]);;

let MERKLE_EQUAL_LEAF_DIFF_PATH_TCR = prove
 (`!(H:num->num->A->A->A) idx v p1 p2.
     LENGTH p1 = LENGTH p2 /\ ~(p1 = p2) /\
     MERKLE_EVAL H 0 idx v p1 = MERKLE_EVAL H 0 idx v p2
     ==> ?h u l1 r1 l2 r2. (~(l1 = l2) \/ ~(r1 = r2)) /\ H h u l1 r1 = H h u l2 r2`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC MERKLE_EVAL_EXACT_TCR THEN
  MAP_EVERY EXISTS_TAC [`p1:A list`; `p2:A list`; `0`; `idx:num`; `v:A`; `v:A`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Section 4: [R4] WOTS-MT Constant-Sum Antichain & General-w Chain Suffix   *)
(* ------------------------------------------------------------------------- *)

let LIST_SUM = define
 `(LIST_SUM [] = 0) /\
  (LIST_SUM (CONS x xs) = x + LIST_SUM xs)`;;

let LIST_LT_OF_SUM_LT = prove
 (`!xs ys. LENGTH xs = LENGTH ys /\ LIST_SUM xs < LIST_SUM ys
           ==> ?c. c < LENGTH xs /\ EL c xs < EL c ys`,
  LIST_INDUCT_TAC THENL
  [LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; LIST_SUM; LT_REFL; NOT_SUC];
   LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; LIST_SUM; NOT_SUC; SUC_INJ] THEN
   REPEAT STRIP_TAC THEN
   ASM_CASES_TAC `h < h'` THENL
   [EXISTS_TAC `0` THEN ASM_REWRITE_TAC[EL; HD; LT_0];
    FIRST_X_ASSUM (MP_TAC o SPEC `t':num list`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN EXISTS_TAC `SUC c` THEN
    ASM_REWRITE_TAC[EL; TL; LT_SUC]]]);;

let WOTS_MT_CONSTANT_SUM_ANTICHAIN = prove
 (`!v v'. LENGTH v = LENGTH v' /\ LIST_SUM v = LIST_SUM v' /\ ~(v = v')
          ==> ?c. c < LENGTH v /\ EL c v < EL c v'`,
  LIST_INDUCT_TAC THENL
  [LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; NOT_SUC];
   LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; LIST_SUM; NOT_SUC; SUC_INJ] THEN
   REPEAT STRIP_TAC THEN
   ASM_CASES_TAC `h < h'` THENL
   [EXISTS_TAC `0` THEN ASM_REWRITE_TAC[EL; HD; LT_0];
    ASM_CASES_TAC `h' < h` THENL
    [MP_TAC (SPECL [`t:num list`; `t':num list`] LIST_LT_OF_SUM_LT) THEN
     ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
     STRIP_TAC THEN EXISTS_TAC `SUC c` THEN ASM_REWRITE_TAC[EL; TL; LT_SUC];
     SUBGOAL_THEN `h:num = h'` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
     FIRST_X_ASSUM (MP_TAC o SPEC `t':num list`) THEN
     ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY ASM_ARITH_TAC THEN ASM_MESON_TAC[CONS_11]; ALL_TAC] THEN
     STRIP_TAC THEN EXISTS_TAC `SUC c` THEN ASM_REWRITE_TAC[EL; TL; LT_SUC]]]]);;

let CHAIN_ITER = define
 `(CHAIN_ITER (step:num->A->A) s0 0 x = x) /\
  (CHAIN_ITER step s0 (SUC k) x = CHAIN_ITER step (SUC s0) k (step s0 x))`;;

let CHAIN_ITER_SPLIT = prove
 (`!(step:num->A->A) a b s0 x.
     CHAIN_ITER step s0 (a + b) x = CHAIN_ITER step (s0 + a) b (CHAIN_ITER step s0 a x)`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[ADD_CLAUSES; CHAIN_ITER] THEN
  REPEAT GEN_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPECL [`b:num`; `SUC s0`; `(step:num->A->A) s0 x`]) THEN
  REWRITE_TAC[ADD_CLAUSES]);;

let CHAIN_SUFFIX_FIND_COL = prove
 (`!(step:num->A->A) k s0 a b.
     ~(a = b) /\ CHAIN_ITER step s0 k a = CHAIN_ITER step s0 k b
     ==> ?s y1 y2. s0 <= s /\ s < s0 + k /\ ~(y1 = y2) /\
           y1 = CHAIN_ITER step s0 (s - s0) b /\ step s y1 = step s y2`,
  GEN_TAC THEN INDUCT_TAC THENL
  [REWRITE_TAC[CHAIN_ITER] THEN MESON_TAC[];
   REPEAT STRIP_TAC THEN
   RULE_ASSUM_TAC (REWRITE_RULE[CHAIN_ITER]) THEN
   ASM_CASES_TAC `(step:num->A->A) s0 b = step s0 a` THENL
   [MAP_EVERY EXISTS_TAC [`s0:num`; `b:A`; `a:A`] THEN
    ASM_REWRITE_TAC[LE_REFL; SUB_REFL; CHAIN_ITER; ARITH_RULE `s0 < s0 + SUC k`] THEN
    ASM_MESON_TAC[];
    FIRST_X_ASSUM (MP_TAC o SPECL [`SUC s0`; `(step:num->A->A) s0 a`; `(step:num->A->A) s0 b`]) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`s:num`; `y1:A`; `y2:A`] THEN
    REPEAT CONJ_TAC THEN TRY ASM_ARITH_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `s - s0 = 1 + (s - SUC s0)` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[CHAIN_ITER_SPLIT; ONE; CHAIN_ITER; ADD_CLAUSES] THEN
    ASM_REWRITE_TAC[]]]);;

let CHAIN_ITER_ONE = prove
 (`!(step:num->A->A) s0 x. CHAIN_ITER step s0 1 x = step s0 x`,
  REWRITE_TAC[ONE; CHAIN_ITER]);;

let WOTS_CHAIN_SUFFIX_BADCOL_OR_PRE = prove
 (`!(step:num->A->A) w cut cut' x_cut sig'.
     cut' < cut /\ cut <= w - 1 /\
     CHAIN_ITER step cut' (w - 1 - cut') sig' = CHAIN_ITER step cut (w - 1 - cut) x_cut
     ==> (?s y1 y2. cut <= s /\ s < w - 1 /\ ~(y1 = y2) /\
            y1 = CHAIN_ITER step cut (s - cut) x_cut /\ step s y1 = step s y2) \/
         step (cut - 1) (CHAIN_ITER step cut' (cut - 1 - cut') sig') = x_cut`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `rho = CHAIN_ITER (step:num->A->A) cut' (cut - 1 - cut') sig'` THEN
  ABBREV_TAC `y_cut = (step:num->A->A) (cut - 1) rho` THEN
  ASM_CASES_TAC `y_cut:A = x_cut` THENL
  [DISJ2_TAC THEN ASM_REWRITE_TAC[];
   DISJ1_TAC THEN
   SUBGOAL_THEN `w - 1 - cut' = ((cut - 1 - cut') + 1) + (w - 1 - cut)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
   SUBGOAL_THEN `CHAIN_ITER (step:num->A->A) cut (w - 1 - cut) y_cut = CHAIN_ITER step cut (w - 1 - cut) x_cut` ASSUME_TAC THENL
   [SUBGOAL_THEN `cut' + ((cut - 1 - cut') + 1) = cut /\ cut' + (cut - 1 - cut') = cut - 1`
      STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `CHAIN_ITER (step:num->A->A) cut' ((cut - 1 - cut') + 1) sig' = y_cut` ASSUME_TAC THENL
    [REWRITE_TAC[CHAIN_ITER_SPLIT; CHAIN_ITER_ONE] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `CHAIN_ITER (step:num->A->A) (cut' + ((cut - 1 - cut') + 1)) (w - 1 - cut) (CHAIN_ITER step cut' ((cut - 1 - cut') + 1) sig')` THEN
    CONJ_TAC THENL
    [ASM_REWRITE_TAC[];
     REWRITE_TAC[GSYM CHAIN_ITER_SPLIT] THEN
     SUBGOAL_THEN `((cut - 1 - cut') + 1) + (w - 1 - cut) = w - 1 - cut'` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ASM_REWRITE_TAC[]]];
    MP_TAC (SPECL [`step:num->A->A`; `w - 1 - cut`; `cut:num`; `y_cut:A`; `x_cut:A`]
      CHAIN_SUFFIX_FIND_COL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`s:num`; `y1:A`; `y2:A`] THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Section 5: [R5] Event-Level SUF-CMA Telescoping Reduction (3 SM-UD hops)  *)
(* ------------------------------------------------------------------------- *)

let COUNT_LIST_SPLIT_PRED = prove
 (`!(xs:A list) P Q.
     COUNT_LIST xs P = COUNT_LIST xs (\x. P x /\ Q x) + COUNT_LIST xs (\x. P x /\ ~Q x)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[COUNT_LIST; ADD_CLAUSES] THEN
  REPEAT GEN_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPECL [`P:A->bool`; `Q:A->bool`]) THEN
  ASM_CASES_TAC `(P:A->bool) h` THEN ASM_CASES_TAC `(Q:A->bool) h` THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let COUNT_LIST_UNION3 = prove
 (`!(xs:A list) P A B C.
     (!x. P x ==> A x \/ B x \/ C x)
     ==> COUNT_LIST xs P <= COUNT_LIST xs A + COUNT_LIST xs B + COUNT_LIST xs C`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[COUNT_LIST; ADD_CLAUSES; LE_REFL] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPECL [`P:A->bool`; `A:A->bool`; `B:A->bool`; `C:A->bool`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPEC `h:A`) THEN
  ASM_CASES_TAC `(P:A->bool) h` THEN ASM_CASES_TAC `(A:A->bool) h` THEN
  ASM_CASES_TAC `(B:A->bool) h` THEN ASM_CASES_TAC `(C:A->bool) h` THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let SLINCS_V2_EVENT_SUF_CMA_REDUCTION = prove
 (`!(xs:A list) W0 W1 W2 BadCol H1 H2 W3 PreWin OpreWin ItsrWin.
     (!x. W3 x /\ ~BadCol x ==> PreWin x \/ OpreWin x \/ ItsrWin x)
     ==> COUNT_LIST xs W0 <=
           (COUNT_LIST xs W0 - COUNT_LIST xs W1) +
           (COUNT_LIST xs W1 - COUNT_LIST xs W2) +
           COUNT_LIST xs (\x. W2 x /\ BadCol x) +
           (COUNT_LIST xs (\x. W2 x /\ ~BadCol x) - COUNT_LIST xs (\x. H1 x /\ ~BadCol x)) +
           (COUNT_LIST xs (\x. H1 x /\ ~BadCol x) - COUNT_LIST xs (\x. H2 x /\ ~BadCol x)) +
           (COUNT_LIST xs (\x. H2 x /\ ~BadCol x) - COUNT_LIST xs (\x. W3 x /\ ~BadCol x)) +
           COUNT_LIST xs PreWin + COUNT_LIST xs OpreWin + COUNT_LIST xs ItsrWin`,
  REPEAT STRIP_TAC THEN
  MP_TAC (SPECL [`xs:A list`; `W2:A->bool`; `BadCol:A->bool`] COUNT_LIST_SPLIT_PRED) THEN
  MP_TAC (SPECL [`xs:A list`; `\x:A. W3 x /\ ~BadCol x`; `PreWin:A->bool`; `OpreWin:A->bool`; `ItsrWin:A->bool`]
    COUNT_LIST_UNION3) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Section 6: [R6] Concrete SLINCS-128 48 B VK & 6,656 B 5-Section Codecs    *)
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

let VERIFY_BYTES = new_definition
 `VERIFY_BYTES specVerify (vkBytes:A list) (msg:A list) (sigBytes:A list) <=>
    LENGTH vkBytes = 48 /\ LENGTH sigBytes = 6656 /\
    specVerify (DECODE_VK vkBytes) msg (DECODE_SIG sigBytes)`;;

let VERIFY_BYTES_SOUND = prove
 (`!specVerify (vkBytes:A list) msg sigBytes.
     VERIFY_BYTES specVerify vkBytes msg sigBytes
     ==> ENCODE_VK (DECODE_VK vkBytes) = vkBytes /\
         ENCODE_SIG (DECODE_SIG sigBytes) = sigBytes /\
         specVerify (DECODE_VK vkBytes) msg (DECODE_SIG sigBytes)`,
  REPEAT STRIP_TAC THEN
  RULE_ASSUM_TAC (REWRITE_RULE[VERIFY_BYTES]) THEN
  ASM_REWRITE_TAC[DECODE_VK; ENCODE_VK; DECODE_SIG; ENCODE_SIG; LET_DEF; LET_END_DEF;
    TAKE_APPEND_DROP]);;

let v2_reduction_theorems = [
  ("COUNT_LIST_MONO", COUNT_LIST_MONO);
  ("FOUR_GAME_DSPR_EXACT_IDENTITY", FOUR_GAME_DSPR_EXACT_IDENTITY);
  ("FOUR_GAME_BH19_FACTOR3_BOUND", FOUR_GAME_BH19_FACTOR3_BOUND);
  ("FOUR_GAME_INTERACTIVE_RANDOM_ORACLE_LIFT", FOUR_GAME_INTERACTIVE_RANDOM_ORACLE_LIFT);
  ("DSPR_FACTOR3_SHARP_COUNTEREXAMPLE", DSPR_FACTOR3_SHARP_COUNTEREXAMPLE);
  ("QUAD_ROUND_LENGTH", QUAD_ROUND_LENGTH);
  ("QUAD_ROUND_EXACT_TCR", QUAD_ROUND_EXACT_TCR);
  ("QUAD_FOLD16_EXACT_TCR", QUAD_FOLD16_EXACT_TCR);
  ("QUAD_FOLD64_EXACT_TCR", QUAD_FOLD64_EXACT_TCR);
  ("MERKLE_EVAL_EXACT_TCR", MERKLE_EVAL_EXACT_TCR);
  ("MERKLE_EQUAL_LEAF_DIFF_PATH_TCR", MERKLE_EQUAL_LEAF_DIFF_PATH_TCR);
  ("WOTS_MT_CONSTANT_SUM_ANTICHAIN", WOTS_MT_CONSTANT_SUM_ANTICHAIN);
  ("CHAIN_ITER_SPLIT", CHAIN_ITER_SPLIT);
  ("WOTS_CHAIN_SUFFIX_BADCOL_OR_PRE", WOTS_CHAIN_SUFFIX_BADCOL_OR_PRE);
  ("SLINCS_V2_EVENT_SUF_CMA_REDUCTION", SLINCS_V2_EVENT_SUF_CMA_REDUCTION);
  ("ENCODE_VK_LENGTH", ENCODE_VK_LENGTH);
  ("DECODE_ENCODE_VK", DECODE_ENCODE_VK);
  ("ENCODE_VK_INJECTIVE", ENCODE_VK_INJECTIVE);
  ("ENCODE_SIG_LENGTH", ENCODE_SIG_LENGTH);
  ("DECODE_ENCODE_SIG", DECODE_ENCODE_SIG);
  ("ENCODE_SIG_INJECTIVE", ENCODE_SIG_INJECTIVE);
  ("VERIFY_BYTES_SOUND", VERIFY_BYTES_SOUND)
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
  Printf.printf "=== ALL %d/%d SLINCS-V2 REDUCTION THEOREMS VERIFIED (hyp=0, axioms=3) ===\n"
    (List.length v2_reduction_theorems) (List.length v2_reduction_theorems);;
