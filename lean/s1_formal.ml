(* ========================================================================= *)
(*  SLINCS-v2 (S1) — Independent HOL Light 3.2.0 Formal Proofs               *)
(*  (Matches S1_Formal.lean; 0 assumptions, standard 3 HOL axioms only!)     *)
(* ========================================================================= *)

(* 1. WOTS-MT Fixed-Sum Strict Antichain *)
let LIST_SUM = define
  `(LIST_SUM [] = 0) /\
   (LIST_SUM (CONS h t) = h + LIST_SUM t)`;;

let LIST_PW_LE = define
  `(LIST_PW_LE [] [] = T) /\
   (LIST_PW_LE (CONS a as) (CONS b bs) = (a <= b /\ LIST_PW_LE as bs)) /\
   (LIST_PW_LE [] (CONS b bs) = F) /\
   (LIST_PW_LE (CONS a as) [] = F)`;;

let LIST_PW_LE_SUM = prove
 (`!(a:num list) b. LIST_PW_LE a b ==> LIST_SUM a <= LIST_SUM b`,
  LIST_INDUCT_TAC THENL
  [ LIST_INDUCT_TAC THEN REWRITE_TAC[LIST_PW_LE; LIST_SUM; LE_REFL];
    LIST_INDUCT_TAC THEN REWRITE_TAC[LIST_PW_LE; LIST_SUM] THEN
    STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o SPEC `t':num list`) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC ]);;

let LIST_PW_LE_EQ_OF_SUM_EQ = prove
 (`!(a:num list) b. LIST_PW_LE a b /\ LIST_SUM a = LIST_SUM b ==> a = b`,
  LIST_INDUCT_TAC THENL
  [ LIST_INDUCT_TAC THEN REWRITE_TAC[LIST_PW_LE];
    LIST_INDUCT_TAC THEN REWRITE_TAC[LIST_PW_LE; LIST_SUM; CONS_11] THEN
    STRIP_TAC THEN
    MP_TAC (SPECL [`t:num list`; `t':num list`] LIST_PW_LE_SUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    CONJ_TAC THENL
    [ ASM_ARITH_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC ] ]);;

let NOT_LIST_PW_LE_EXISTS_LT = prove
 (`!(a:num list) b.
     LENGTH a = LENGTH b /\ ~(LIST_PW_LE a b)
     ==> ?i. i < LENGTH a /\ EL i b < EL i a`,
  LIST_INDUCT_TAC THENL
  [ LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; LIST_PW_LE; NOT_SUC];
    LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; LIST_PW_LE; SUC_INJ; NOT_SUC] THEN
    REWRITE_TAC[DE_MORGAN_THM] THEN STRIP_TAC THENL
    [ EXISTS_TAC `0` THEN REWRITE_TAC[EL; HD; LT_0] THEN ASM_ARITH_TAC;
      FIRST_X_ASSUM (MP_TAC o SPEC `t':num list`) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      EXISTS_TAC `SUC i` THEN REWRITE_TAC[EL; TL; LT_SUC] THEN
      ASM_REWRITE_TAC[] ] ]);;

let WOTS_MT_ANTICHAIN = prove
 (`!(a:num list) b.
     LENGTH a = LENGTH b /\ LIST_SUM a = LIST_SUM b /\ ~(a = b)
     ==> (?i. i < LENGTH a /\ EL i a < EL i b) /\
         (?j. j < LENGTH a /\ EL j b < EL j a)`,
  REPEAT STRIP_TAC THENL
  [ MP_TAC (SPECL [`b:num list`; `a:num list`] NOT_LIST_PW_LE_EXISTS_LT) THEN
    ANTS_TAC THENL
    [ ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC (SPECL [`b:num list`; `a:num list`] LIST_PW_LE_EQ_OF_SUM_EQ) THEN
      ASM_REWRITE_TAC[];
      ASM_MESON_TAC[] ];
    MP_TAC (SPECL [`a:num list`; `b:num list`] NOT_LIST_PW_LE_EXISTS_LT) THEN
    ANTS_TAC THENL
    [ ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC (SPECL [`a:num list`; `b:num list`] LIST_PW_LE_EQ_OF_SUM_EQ) THEN
      ASM_REWRITE_TAC[];
      ASM_MESON_TAC[] ] ]);;

(* 2. Combinatorial Number System (sum C(p_j, j+1)) Strict Injectivity *)
let BCHO = define
  `(BCHO n 0 = 1) /\
   (BCHO 0 (SUC k) = 0) /\
   (BCHO (SUC n) (SUC k) = BCHO n k + BCHO n (SUC k))`;;

let BCHO_MONO_LEFT = prove
 (`!k a b. a <= b ==> BCHO a k <= BCHO b k`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
  [ REWRITE_TAC[LE] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[LE_REFL];
    REWRITE_TAC[LE] THEN STRIP_TAC THENL
    [ ASM_REWRITE_TAC[LE_REFL];
      FIRST_X_ASSUM (MP_TAC o C MP (ASSUME `a <= b`)) THEN
      SPEC_TAC (`k:num`, `k:num`) THEN INDUCT_TAC THEN
      REWRITE_TAC[BCHO] THEN ARITH_TAC ] ]);;

let STRICT_DESC = define
  `(STRICT_DESC b [] = T) /\
   (STRICT_DESC b (CONS x xs) = (x < b /\ STRICT_DESC x xs))`;;

let CNS_RANK_DESC = define
  `(CNS_RANK_DESC [] = 0) /\
   (CNS_RANK_DESC (CONS x xs) = BCHO x (SUC (LENGTH xs)) + CNS_RANK_DESC xs)`;;

let CNS_RANK_DESC_LT_BCHO = prove
 (`!xs b. STRICT_DESC b xs ==> CNS_RANK_DESC xs < BCHO b (LENGTH xs)`,
  LIST_INDUCT_TAC THENL
  [ REWRITE_TAC[STRICT_DESC; CNS_RANK_DESC; LENGTH; BCHO] THEN ARITH_TAC;
    GEN_TAC THEN REWRITE_TAC[STRICT_DESC; CNS_RANK_DESC; LENGTH] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPEC `h:num`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC (SPECL [`SUC (LENGTH (t:num list))`; `SUC h`; `b:num`] BCHO_MONO_LEFT) THEN
    ANTS_TAC THENL [ ASM_ARITH_TAC; ALL_TAC ] THEN
    REWRITE_TAC[BCHO] THEN ASM_ARITH_TAC ]);;

let CNS_RANK_DESC_INJECTIVE = prove
 (`!xs ys b1 b2.
     STRICT_DESC b1 xs /\ STRICT_DESC b2 ys /\
     LENGTH xs = LENGTH ys /\ CNS_RANK_DESC xs = CNS_RANK_DESC ys
     ==> xs = ys`,
  LIST_INDUCT_TAC THENL
  [ LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; NOT_SUC];
    LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; NOT_SUC; SUC_INJ; CONS_11] THEN
    REPEAT GEN_TAC THEN REWRITE_TAC[STRICT_DESC; CNS_RANK_DESC] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `h:num = h'` ASSUME_TAC THENL
    [ ASM_CASES_TAC `h < h'` THENL
      [ MP_TAC (SPECL [`CONS (h:num) t`; `h':num`] CNS_RANK_DESC_LT_BCHO) THEN
        ASM_REWRITE_TAC[STRICT_DESC; CNS_RANK_DESC; LENGTH] THEN
        UNDISCH_TAC `BCHO h (SUC (LENGTH (t:num list))) + CNS_RANK_DESC t =
                     BCHO h' (SUC (LENGTH (t':num list))) + CNS_RANK_DESC t'` THEN
        ASM_REWRITE_TAC[] THEN ARITH_TAC;
        ASM_CASES_TAC `h' < h` THENL
        [ MP_TAC (SPECL [`CONS (h':num) t'`; `h:num`] CNS_RANK_DESC_LT_BCHO) THEN
          ASM_REWRITE_TAC[STRICT_DESC; CNS_RANK_DESC; LENGTH] THEN
          UNDISCH_TAC `BCHO h (SUC (LENGTH (t:num list))) + CNS_RANK_DESC t =
                       BCHO h' (SUC (LENGTH (t':num list))) + CNS_RANK_DESC t'` THEN
          ASM_REWRITE_TAC[] THEN ARITH_TAC;
          ASM_ARITH_TAC ] ];
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`h:num`; `h':num`] THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `BCHO h (SUC (LENGTH (t:num list))) + CNS_RANK_DESC t =
                   BCHO h' (SUC (LENGTH (t':num list))) + CNS_RANK_DESC t'` THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC ] ]);;

(* 3. Concrete WOTS-MT Slice Capacities (S1=89, Word64=93, Byte=97) *)
let BCHO_EVAL =
  let th_z0 = prove(`!n. BCHO n 0 = 1`, REWRITE_TAC[BCHO]) in
  let th_0s = prove(`!k. BCHO 0 (SUC k) = 0`, REWRITE_TAC[BCHO]) in
  let th_ss = prove(`!n k. BCHO (SUC n) (SUC k) = BCHO n k + BCHO n (SUC k)`, REWRITE_TAC[BCHO]) in
  let memo = Hashtbl.create 2048 in
  let rec go n k =
    try Hashtbl.find memo (n, k) with Not_found ->
    let res =
      if k =/ num_0 then SPEC (mk_numeral n) th_z0
      else if n =/ num_0 then
        let k1 = mk_numeral (k -/ num_1) in
        let eqk = SYM (NUM_SUC_CONV (mk_comb (`SUC`, k1))) in
        TRANS (AP_TERM (mk_comb (`BCHO`, `0`)) eqk) (SPEC k1 th_0s)
      else
        let n1 = mk_numeral (n -/ num_1) and k1 = mk_numeral (k -/ num_1) in
        let eqn = SYM (NUM_SUC_CONV (mk_comb (`SUC`, n1))) in
        let eqk = SYM (NUM_SUC_CONV (mk_comb (`SUC`, k1))) in
        let th1 = TRANS (MK_COMB (AP_TERM `BCHO` eqn, eqk)) (SPECL [n1; k1] th_ss) in
        let l = go (n -/ num_1) (k -/ num_1) in
        let r = TRANS (AP_TERM (mk_comb (`BCHO`, n1)) (SYM eqk)) (go (n -/ num_1) k) in
        TRANS th1
          (TRANS (MK_COMB (AP_TERM `(+):num->num->num` l, r))
                 (NUM_ADD_CONV (mk_binop `(+):num->num->num` (rand (concl l)) (rand (concl r)))))
    in Hashtbl.add memo (n, k) res; res
  in fun tm ->
    let _, args = strip_comb tm in
    go (dest_numeral (el 0 args)) (dest_numeral (el 1 args));;

let S1_SLICE_CAPACITIES =
  let th1 = BCHO_EVAL `BCHO 64 23` and th2 = BCHO_EVAL `BCHO 41 14`
  and th3 = BCHO_EVAL `BCHO 27 12` and th4 = BCHO_EVAL `BCHO 15 9` in
  prove
   (`2 EXP 57 < BCHO 64 23 /\ 2 EXP 35 < BCHO 41 14 /\
     2 EXP 24 < BCHO 27 12 /\ 2 EXP 12 < BCHO 15 9 /\
     57 + 35 + 24 + 12 = 128 /\ 23 + 14 + 12 + 9 + 6 = 64 /\
     0 * 23 + 1 * 14 + 2 * 12 + 3 * 9 + 4 * 6 = 89`,
    REWRITE_TAC[th1; th2; th3; th4] THEN CONV_TAC NUM_REDUCE_CONV);;

let WORD64_SLICE_CAPACITIES =
  let th1 = BCHO_EVAL `BCHO 64 19` and th2 = BCHO_EVAL `BCHO 45 18`
  and th3 = BCHO_EVAL `BCHO 27 12` and th4 = BCHO_EVAL `BCHO 15 9` in
  prove
   (`2 EXP 52 < BCHO 64 19 /\ 2 EXP 40 < BCHO 45 18 /\
     2 EXP 24 < BCHO 27 12 /\ 2 EXP 12 < BCHO 15 9 /\
     52 + 12 = 64 /\ 40 + 24 = 64 /\ 19 + 18 + 12 + 9 + 6 = 64 /\
     0 * 19 + 1 * 18 + 2 * 12 + 3 * 9 + 4 * 6 = 93`,
    REWRITE_TAC[th1; th2; th3; th4] THEN CONV_TAC NUM_REDUCE_CONV);;

let BYTE_SLICE_CAPACITIES =
  let th1 = BCHO_EVAL `BCHO 64 23` and th2 = BCHO_EVAL `BCHO 41 12`
  and th3 = BCHO_EVAL `BCHO 29 10` and th4 = BCHO_EVAL `BCHO 19 11` in
  prove
   (`2 EXP 56 < BCHO 64 23 /\ 2 EXP 32 < BCHO 41 12 /\
     2 EXP 24 < BCHO 29 10 /\ 2 EXP 16 < BCHO 19 11 /\
     56 + 32 + 24 + 16 = 128 /\ 23 + 12 + 10 + 11 + 8 = 64 /\
     0 * 23 + 1 * 12 + 2 * 10 + 3 * 11 + 4 * 8 = 97`,
    REWRITE_TAC[th1; th2; th3; th4] THEN CONV_TAC NUM_REDUCE_CONV);;

(* 4. 58-bit Counter-Tweak Encoding: ALL 12 Domains (0x1..0xC) + Raw Chunk Counters *)
let T_K_MSG = new_definition `T_K_MSG = 1 * 2 EXP 54`;;
let T_H_MSG_FIN = new_definition `T_H_MSG_FIN = 2 * 2 EXP 54`;;
let T_KDF_SALT = new_definition `T_KDF_SALT = 3 * 2 EXP 54`;;
let T_SK_PRF = new_definition `T_SK_PRF = 12 * 2 EXP 54`;;

let PAY_FORS_PRF = new_definition
  `PAY_FORS_PRF htIdx treeIdx pair = htIdx * 2 EXP 14 + treeIdx * 2 EXP 10 + pair`;;
let PAY_FORS_LEAF = new_definition
  `PAY_FORS_LEAF htIdx treeIdx leafIdx = htIdx * 2 EXP 15 + treeIdx * 2 EXP 11 + leafIdx`;;
let PAY_FORS_NODE = new_definition
  `PAY_FORS_NODE htIdx treeIdx h nodeIdx = htIdx * 2 EXP 19 + treeIdx * 2 EXP 15 + h * 2 EXP 11 + nodeIdx`;;
let PAY_FORS_QUAD = new_definition
  `PAY_FORS_QUAD htIdx lvl grp = htIdx * 2 EXP 4 + lvl * 2 EXP 2 + grp`;;
let PAY_WOTS_PRF = new_definition
  `PAY_WOTS_PRF layer treeIdx leafIdx pair = layer * 2 EXP 41 + treeIdx * 2 EXP 19 + leafIdx * 2 EXP 5 + pair`;;
let PAY_WOTS_CH = new_definition
  `PAY_WOTS_CH layer treeIdx leafIdx chainIdx step =
     layer * 2 EXP 44 + treeIdx * 2 EXP 22 + leafIdx * 2 EXP 8 + chainIdx * 2 EXP 2 + step`;;
let PAY_WOTS_QUAD = new_definition
  `PAY_WOTS_QUAD layer treeIdx leafIdx lvl grp =
     layer * 2 EXP 42 + treeIdx * 2 EXP 20 + leafIdx * 2 EXP 6 + lvl * 2 EXP 4 + grp`;;
let PAY_HT_NODE = new_definition
  `PAY_HT_NODE layer treeIdx h nodeIdx =
     layer * 2 EXP 40 + treeIdx * 2 EXP 18 + h * 2 EXP 14 + nodeIdx`;;

let T_FORS_PRF = new_definition `T_FORS_PRF htIdx treeIdx pair = 4 * 2 EXP 54 + PAY_FORS_PRF htIdx treeIdx pair`;;
let T_FORS_LEAF = new_definition `T_FORS_LEAF htIdx treeIdx leafIdx = 5 * 2 EXP 54 + PAY_FORS_LEAF htIdx treeIdx leafIdx`;;
let T_FORS_NODE = new_definition `T_FORS_NODE htIdx treeIdx h nodeIdx = 6 * 2 EXP 54 + PAY_FORS_NODE htIdx treeIdx h nodeIdx`;;
let T_FORS_QUAD = new_definition `T_FORS_QUAD htIdx lvl grp = 7 * 2 EXP 54 + PAY_FORS_QUAD htIdx lvl grp`;;
let T_WOTS_PRF = new_definition `T_WOTS_PRF layer treeIdx leafIdx pair = 8 * 2 EXP 54 + PAY_WOTS_PRF layer treeIdx leafIdx pair`;;
let T_WOTS_CH = new_definition `T_WOTS_CH layer treeIdx leafIdx chainIdx step = 9 * 2 EXP 54 + PAY_WOTS_CH layer treeIdx leafIdx chainIdx step`;;
let T_WOTS_QUAD = new_definition `T_WOTS_QUAD layer treeIdx leafIdx lvl grp = 10 * 2 EXP 54 + PAY_WOTS_QUAD layer treeIdx leafIdx lvl grp`;;
let T_HT_NODE = new_definition `T_HT_NODE layer treeIdx h nodeIdx = 11 * 2 EXP 54 + PAY_HT_NODE layer treeIdx h nodeIdx`;;

let ALL_PAYLOADS_LT_2_54 = prove
 (`!htIdx treeF leafF hF nodeF pairF lvlF grpF layer treeH leafH chainH stepH lvlW grpW hH nodeH pairW.
     htIdx < 2 EXP 30 /\ treeF < 16 /\ leafF < 2048 /\ hF < 16 /\ nodeF < 2048 /\
     pairF < 1024 /\ lvlF < 4 /\ grpF < 4 /\
     layer < 3 /\ treeH < 2 EXP 22 /\ leafH < 2 EXP 14 /\ chainH < 64 /\ stepH < 4 /\
     lvlW < 4 /\ grpW < 16 /\ hH < 16 /\ nodeH < 2 EXP 14 /\ pairW < 32
     ==> PAY_FORS_PRF htIdx treeF pairF < 2 EXP 54 /\
         PAY_FORS_LEAF htIdx treeF leafF < 2 EXP 54 /\
         PAY_FORS_NODE htIdx treeF hF nodeF < 2 EXP 54 /\
         PAY_FORS_QUAD htIdx lvlF grpF < 2 EXP 54 /\
         PAY_WOTS_PRF layer treeH leafH pairW < 2 EXP 54 /\
         PAY_WOTS_CH layer treeH leafH chainH stepH < 2 EXP 54 /\
         PAY_WOTS_QUAD layer treeH leafH lvlW grpW < 2 EXP 54 /\
         PAY_HT_NODE layer treeH hH nodeH < 2 EXP 54`,
  REWRITE_TAC[PAY_FORS_PRF; PAY_FORS_LEAF; PAY_FORS_NODE; PAY_FORS_QUAD;
              PAY_WOTS_PRF; PAY_WOTS_CH; PAY_WOTS_QUAD; PAY_HT_NODE] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let ALL_12_DOMAINS_RANGE = prove
 (`!htIdx treeF leafF hF nodeF pairF lvlF grpF layer treeH leafH chainH stepH lvlW grpW hH nodeH pairW.
     htIdx < 2 EXP 30 /\ treeF < 16 /\ leafF < 2048 /\ hF < 16 /\ nodeF < 2048 /\
     pairF < 1024 /\ lvlF < 4 /\ grpF < 4 /\
     layer < 3 /\ treeH < 2 EXP 22 /\ leafH < 2 EXP 14 /\ chainH < 64 /\ stepH < 4 /\
     lvlW < 4 /\ grpW < 16 /\ hH < 16 /\ nodeH < 2 EXP 14 /\ pairW < 32
     ==> (2 EXP 54 <= T_K_MSG /\ T_K_MSG < 2 EXP 58) /\
         (2 EXP 54 <= T_H_MSG_FIN /\ T_H_MSG_FIN < 2 EXP 58) /\
         (2 EXP 54 <= T_KDF_SALT /\ T_KDF_SALT < 2 EXP 58) /\
         (2 EXP 54 <= T_FORS_PRF htIdx treeF pairF /\ T_FORS_PRF htIdx treeF pairF < 2 EXP 58) /\
         (2 EXP 54 <= T_FORS_LEAF htIdx treeF leafF /\ T_FORS_LEAF htIdx treeF leafF < 2 EXP 58) /\
         (2 EXP 54 <= T_FORS_NODE htIdx treeF hF nodeF /\ T_FORS_NODE htIdx treeF hF nodeF < 2 EXP 58) /\
         (2 EXP 54 <= T_FORS_QUAD htIdx lvlF grpF /\ T_FORS_QUAD htIdx lvlF grpF < 2 EXP 58) /\
         (2 EXP 54 <= T_WOTS_PRF layer treeH leafH pairW /\ T_WOTS_PRF layer treeH leafH pairW < 2 EXP 58) /\
         (2 EXP 54 <= T_WOTS_CH layer treeH leafH chainH stepH /\ T_WOTS_CH layer treeH leafH chainH stepH < 2 EXP 58) /\
         (2 EXP 54 <= T_WOTS_QUAD layer treeH leafH lvlW grpW /\ T_WOTS_QUAD layer treeH leafH lvlW grpW < 2 EXP 58) /\
         (2 EXP 54 <= T_HT_NODE layer treeH hH nodeH /\ T_HT_NODE layer treeH hH nodeH < 2 EXP 58) /\
         (2 EXP 54 <= T_SK_PRF /\ T_SK_PRF < 2 EXP 58)`,
  REWRITE_TAC[T_K_MSG; T_H_MSG_FIN; T_KDF_SALT; T_SK_PRF;
              T_FORS_PRF; T_FORS_LEAF; T_FORS_NODE; T_FORS_QUAD;
              T_WOTS_PRF; T_WOTS_CH; T_WOTS_QUAD; T_HT_NODE;
              PAY_FORS_PRF; PAY_FORS_LEAF; PAY_FORS_NODE; PAY_FORS_QUAD;
              PAY_WOTS_PRF; PAY_WOTS_CH; PAY_WOTS_QUAD; PAY_HT_NODE] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let T_FORS_PRF_INJECTIVE = prove
 (`!ht1 ht2 t1 t2 p1 p2.
     ht1 < 2 EXP 30 /\ ht2 < 2 EXP 30 /\ t1 < 16 /\ t2 < 16 /\ p1 < 1024 /\ p2 < 1024 /\
     T_FORS_PRF ht1 t1 p1 = T_FORS_PRF ht2 t2 p2
     ==> ht1 = ht2 /\ t1 = t2 /\ p1 = p2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[T_FORS_PRF; PAY_FORS_PRF] THEN CONV_TAC NUM_REDUCE_CONV THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ht1:num = ht2` ASSUME_TAC THENL [ ASM_ARITH_TAC; ALL_TAC ] THEN
  SUBGOAL_THEN `t1:num = t2` ASSUME_TAC THENL [ ASM_ARITH_TAC; ALL_TAC ] THEN
  ASM_ARITH_TAC);;

let T_FORS_LEAF_INJECTIVE = prove
 (`!ht1 ht2 t1 t2 g1 g2.
     ht1 < 2 EXP 30 /\ ht2 < 2 EXP 30 /\ t1 < 16 /\ t2 < 16 /\ g1 < 2048 /\ g2 < 2048 /\
     T_FORS_LEAF ht1 t1 g1 = T_FORS_LEAF ht2 t2 g2
     ==> ht1 = ht2 /\ t1 = t2 /\ g1 = g2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[T_FORS_LEAF; PAY_FORS_LEAF] THEN CONV_TAC NUM_REDUCE_CONV THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ht1:num = ht2` ASSUME_TAC THENL [ ASM_ARITH_TAC; ALL_TAC ] THEN
  SUBGOAL_THEN `t1:num = t2` ASSUME_TAC THENL [ ASM_ARITH_TAC; ALL_TAC ] THEN
  ASM_ARITH_TAC);;

let T_FORS_NODE_INJECTIVE = prove
 (`!ht1 ht2 t1 t2 h1 h2 n1 n2.
     ht1 < 2 EXP 30 /\ ht2 < 2 EXP 30 /\ t1 < 16 /\ t2 < 16 /\
     h1 < 16 /\ h2 < 16 /\ n1 < 2048 /\ n2 < 2048 /\
     T_FORS_NODE ht1 t1 h1 n1 = T_FORS_NODE ht2 t2 h2 n2
     ==> ht1 = ht2 /\ t1 = t2 /\ h1 = h2 /\ n1 = n2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[T_FORS_NODE; PAY_FORS_NODE] THEN CONV_TAC NUM_REDUCE_CONV THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ht1:num = ht2` ASSUME_TAC THENL [ ASM_ARITH_TAC; ALL_TAC ] THEN
  SUBGOAL_THEN `t1:num = t2` ASSUME_TAC THENL [ ASM_ARITH_TAC; ALL_TAC ] THEN
  SUBGOAL_THEN `h1:num = h2` ASSUME_TAC THENL [ ASM_ARITH_TAC; ALL_TAC ] THEN
  ASM_ARITH_TAC);;

let T_FORS_QUAD_INJECTIVE = prove
 (`!ht1 ht2 lv1 lv2 q1 q2.
     ht1 < 2 EXP 30 /\ ht2 < 2 EXP 30 /\ lv1 < 4 /\ lv2 < 4 /\ q1 < 4 /\ q2 < 4 /\
     T_FORS_QUAD ht1 lv1 q1 = T_FORS_QUAD ht2 lv2 q2
     ==> ht1 = ht2 /\ lv1 = lv2 /\ q1 = q2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[T_FORS_QUAD; PAY_FORS_QUAD] THEN CONV_TAC NUM_REDUCE_CONV THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ht1:num = ht2` ASSUME_TAC THENL [ ASM_ARITH_TAC; ALL_TAC ] THEN
  SUBGOAL_THEN `lv1:num = lv2` ASSUME_TAC THENL [ ASM_ARITH_TAC; ALL_TAC ] THEN
  ASM_ARITH_TAC);;

let T_WOTS_PRF_INJECTIVE = prove
 (`!l1 l2 t1 t2 lf1 lf2 p1 p2.
     l1 < 3 /\ l2 < 3 /\ t1 < 2 EXP 22 /\ t2 < 2 EXP 22 /\
     lf1 < 2 EXP 14 /\ lf2 < 2 EXP 14 /\ p1 < 32 /\ p2 < 32 /\
     T_WOTS_PRF l1 t1 lf1 p1 = T_WOTS_PRF l2 t2 lf2 p2
     ==> l1 = l2 /\ t1 = t2 /\ lf1 = lf2 /\ p1 = p2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[T_WOTS_PRF; PAY_WOTS_PRF] THEN CONV_TAC NUM_REDUCE_CONV THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `l1:num = l2` ASSUME_TAC THENL [ ASM_ARITH_TAC; ALL_TAC ] THEN
  SUBGOAL_THEN `t1:num = t2` ASSUME_TAC THENL [ ASM_ARITH_TAC; ALL_TAC ] THEN
  SUBGOAL_THEN `lf1:num = lf2` ASSUME_TAC THENL [ ASM_ARITH_TAC; ALL_TAC ] THEN
  ASM_ARITH_TAC);;

let T_WOTS_CH_INJECTIVE = prove
 (`!l1 l2 t1 t2 lf1 lf2 c1 c2 s1 s2.
     l1 < 3 /\ l2 < 3 /\ t1 < 2 EXP 22 /\ t2 < 2 EXP 22 /\
     lf1 < 2 EXP 14 /\ lf2 < 2 EXP 14 /\ c1 < 64 /\ c2 < 64 /\ s1 < 4 /\ s2 < 4 /\
     T_WOTS_CH l1 t1 lf1 c1 s1 = T_WOTS_CH l2 t2 lf2 c2 s2
     ==> l1 = l2 /\ t1 = t2 /\ lf1 = lf2 /\ c1 = c2 /\ s1 = s2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[T_WOTS_CH; PAY_WOTS_CH] THEN CONV_TAC NUM_REDUCE_CONV THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `l1:num = l2` ASSUME_TAC THENL [ ASM_ARITH_TAC; ALL_TAC ] THEN
  SUBGOAL_THEN `t1:num = t2` ASSUME_TAC THENL [ ASM_ARITH_TAC; ALL_TAC ] THEN
  SUBGOAL_THEN `lf1:num = lf2` ASSUME_TAC THENL [ ASM_ARITH_TAC; ALL_TAC ] THEN
  SUBGOAL_THEN `c1:num = c2` ASSUME_TAC THENL [ ASM_ARITH_TAC; ALL_TAC ] THEN
  ASM_ARITH_TAC);;

let T_WOTS_QUAD_INJECTIVE = prove
 (`!l1 l2 t1 t2 lf1 lf2 lv1 lv2 q1 q2.
     l1 < 3 /\ l2 < 3 /\ t1 < 2 EXP 22 /\ t2 < 2 EXP 22 /\
     lf1 < 2 EXP 14 /\ lf2 < 2 EXP 14 /\ lv1 < 4 /\ lv2 < 4 /\ q1 < 16 /\ q2 < 16 /\
     T_WOTS_QUAD l1 t1 lf1 lv1 q1 = T_WOTS_QUAD l2 t2 lf2 lv2 q2
     ==> l1 = l2 /\ t1 = t2 /\ lf1 = lf2 /\ lv1 = lv2 /\ q1 = q2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[T_WOTS_QUAD; PAY_WOTS_QUAD] THEN CONV_TAC NUM_REDUCE_CONV THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `l1:num = l2` ASSUME_TAC THENL [ ASM_ARITH_TAC; ALL_TAC ] THEN
  SUBGOAL_THEN `t1:num = t2` ASSUME_TAC THENL [ ASM_ARITH_TAC; ALL_TAC ] THEN
  SUBGOAL_THEN `lf1:num = lf2` ASSUME_TAC THENL [ ASM_ARITH_TAC; ALL_TAC ] THEN
  SUBGOAL_THEN `lv1:num = lv2` ASSUME_TAC THENL [ ASM_ARITH_TAC; ALL_TAC ] THEN
  ASM_ARITH_TAC);;

let T_HT_NODE_INJECTIVE = prove
 (`!l1 l2 t1 t2 h1 h2 n1 n2.
     l1 < 3 /\ l2 < 3 /\ t1 < 2 EXP 22 /\ t2 < 2 EXP 22 /\
     h1 < 16 /\ h2 < 16 /\ n1 < 2 EXP 14 /\ n2 < 2 EXP 14 /\
     T_HT_NODE l1 t1 h1 n1 = T_HT_NODE l2 t2 h2 n2
     ==> l1 = l2 /\ t1 = t2 /\ h1 = h2 /\ n1 = n2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[T_HT_NODE; PAY_HT_NODE] THEN CONV_TAC NUM_REDUCE_CONV THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `l1:num = l2` ASSUME_TAC THENL [ ASM_ARITH_TAC; ALL_TAC ] THEN
  SUBGOAL_THEN `t1:num = t2` ASSUME_TAC THENL [ ASM_ARITH_TAC; ALL_TAC ] THEN
  SUBGOAL_THEN `h1:num = h2` ASSUME_TAC THENL [ ASM_ARITH_TAC; ALL_TAC ] THEN
  ASM_ARITH_TAC);;

let ADDR_DISJOINT_BY_DOMAIN = prove
 (`!d1 d2 p1 p2.
     ~(d1 = d2) /\ p1 < 2 EXP 54 /\ p2 < 2 EXP 54
     ==> ~(d1 * 2 EXP 54 + p1 = d2 * 2 EXP 54 + p2)`,
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let STRUCTURED_DISJOINT_FROM_RAW_CHUNK = prove
 (`!dom pay chunk.
     1 <= dom /\ pay < 2 EXP 54 /\ chunk < 2 EXP 54
     ==> ~(dom * 2 EXP 54 + pay = chunk)`,
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

(* 5. Layer-2 Cache Heap-Slot Range & Injectivity *)
let TOP_HEAP_SLOT = new_definition `TOP_HEAP_SLOT h u = 2 EXP (14 - h) + u`;;

let TOP_HEAP_SLOT_RANGE = prove
 (`!h u. h <= 14 /\ u < 2 EXP (14 - h) ==> 1 <= TOP_HEAP_SLOT h u /\ TOP_HEAP_SLOT h u <= 32767`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[TOP_HEAP_SLOT] THENL [
    MP_TAC (SPECL [`14 - h`; `2`] EXP_LT_0) THEN ARITH_TAC;
    SUBGOAL_THEN `2 EXP (14 - h) <= 2 EXP 14` MP_TAC THENL [
      REWRITE_TAC[LE_EXP] THEN ARITH_TAC;
      CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC
    ]
  ]);;

let TOP_HEAP_SLOT_INJECTIVE = prove
 (`!h1 u1 h2 u2.
     h1 <= 14 /\ u1 < 2 EXP (14 - h1) /\ h2 <= 14 /\ u2 < 2 EXP (14 - h2) /\
     TOP_HEAP_SLOT h1 u1 = TOP_HEAP_SLOT h2 u2
     ==> h1 = h2 /\ u1 = u2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[TOP_HEAP_SLOT] THEN STRIP_TAC THEN
  SUBGOAL_THEN `14 - h1 = 14 - h2` ASSUME_TAC THENL [
    ASM_CASES_TAC `14 - h1 < 14 - h2` THENL [
      SUBGOAL_THEN `2 EXP ((14 - h1) + 1) <= 2 EXP (14 - h2)` MP_TAC THENL [
        REWRITE_TAC[LE_EXP] THEN ASM_ARITH_TAC;
        REWRITE_TAC[EXP_ADD; EXP_1] THEN ASM_ARITH_TAC
      ];
      ASM_CASES_TAC `14 - h2 < 14 - h1` THENL [
        SUBGOAL_THEN `2 EXP ((14 - h2) + 1) <= 2 EXP (14 - h1)` MP_TAC THENL [
          REWRITE_TAC[LE_EXP] THEN ASM_ARITH_TAC;
          REWRITE_TAC[EXP_ADD; EXP_1] THEN ASM_ARITH_TAC
        ];
        ASM_ARITH_TAC
      ]
    ];
    SUBGOAL_THEN `h1:num = h2` ASSUME_TAC THENL [ ASM_ARITH_TAC; ALL_TAC ] THEN
    CONJ_TAC THENL [ ASM_REWRITE_TAC[]; UNDISCH_TAC `2 EXP (14 - h1) + u1 = 2 EXP (14 - h2) + u2` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC ]
  ]);;

(* 6. Exact BLINCS-128 (SLINCS-128[BLAKE3], rev 2026-12-10-r2) Architecture Counts *)
let S1_EXACT_ARCHITECTURE = prove
 (`32 + 16 * 12 * 16 + 3 * 64 * 16 + 30 * 16 = 6656 /\
   3 + (16 * 12 + 5) + 3 * (89 + 21) + 30 = 560 /\
   16 + 4 + 1 = 21 /\ 4 + 1 = 5 /\
   16384 * (32 + 4 * 64 + 21) + 16383 = 5079039 /\
   3 + 3 + (16 * (1024 + 2048 + 2047) + 5) + 2 * (256 * 309 + 255) + (32 + 167) = 240832`,
  CONV_TAC NUM_REDUCE_CONV);;

(* 7. Zero-Assumption / Standard-3-Axiom Audit *)
let audit_thms = [
  ("WOTS_MT_ANTICHAIN", WOTS_MT_ANTICHAIN);
  ("CNS_RANK_DESC_LT_BCHO", CNS_RANK_DESC_LT_BCHO);
  ("CNS_RANK_DESC_INJECTIVE", CNS_RANK_DESC_INJECTIVE);
  ("S1_SLICE_CAPACITIES", S1_SLICE_CAPACITIES);
  ("WORD64_SLICE_CAPACITIES", WORD64_SLICE_CAPACITIES);
  ("BYTE_SLICE_CAPACITIES", BYTE_SLICE_CAPACITIES);
  ("ALL_PAYLOADS_LT_2_54", ALL_PAYLOADS_LT_2_54);
  ("ALL_12_DOMAINS_RANGE", ALL_12_DOMAINS_RANGE);
  ("T_FORS_PRF_INJECTIVE", T_FORS_PRF_INJECTIVE);
  ("T_FORS_LEAF_INJECTIVE", T_FORS_LEAF_INJECTIVE);
  ("T_FORS_NODE_INJECTIVE", T_FORS_NODE_INJECTIVE);
  ("T_FORS_QUAD_INJECTIVE", T_FORS_QUAD_INJECTIVE);
  ("T_WOTS_PRF_INJECTIVE", T_WOTS_PRF_INJECTIVE);
  ("T_WOTS_CH_INJECTIVE", T_WOTS_CH_INJECTIVE);
  ("T_WOTS_QUAD_INJECTIVE", T_WOTS_QUAD_INJECTIVE);
  ("T_HT_NODE_INJECTIVE", T_HT_NODE_INJECTIVE);
  ("ADDR_DISJOINT_BY_DOMAIN", ADDR_DISJOINT_BY_DOMAIN);
  ("STRUCTURED_DISJOINT_FROM_RAW_CHUNK", STRUCTURED_DISJOINT_FROM_RAW_CHUNK);
  ("TOP_HEAP_SLOT_RANGE", TOP_HEAP_SLOT_RANGE);
  ("TOP_HEAP_SLOT_INJECTIVE", TOP_HEAP_SLOT_INJECTIVE);
  ("S1_EXACT_ARCHITECTURE", S1_EXACT_ARCHITECTURE)
];;

let () =
  List.iter (fun (name, th) ->
    let nh = List.length (hyp th) in
    if nh <> 0 then failwith ("NONZERO HYP in " ^ name);
    Printf.printf "[HOL-PASS] %-28s hyp=%d\n%!" name nh) audit_thms;
  Printf.printf "[HOL-AUDIT] %d/%d theorems verified | axioms=%d\n%!"
    (List.length audit_thms) (List.length audit_thms) (List.length (axioms ()));;
