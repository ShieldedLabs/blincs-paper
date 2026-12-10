(* ========================================================================= *)
(* Exact Finite-Domain Binomial FORS Soundness & 6 Certified Bounds for      *)
(* Next-Gen SLINCS-128/144/160 (H=30, [8,8,14]) in HOL Light 3.2.0           *)
(* Zero Custom Axioms, hyp th = []                                           *)
(* ========================================================================= *)

open Hol_lib;;
needs "Library/binomial.ml";;

(* ------------------------------------------------------------------------- *)
(* Section 1: Exact Combinatorial & Real Inequalities (0 custom axioms)      *)
(* ------------------------------------------------------------------------- *)

let BINOM_STEP_EQ = prove
 (`!n r. SUC r * binom (n, SUC r) = (n - r) * binom (n, r)`,
  REWRITE_TAC[ADD1; BINOM_BOTTOM_STEP]);;

let BINOM_MUL_FACT_LE_POW = prove
 (`!n r. binom (n, r) * FACT r <= n EXP r`,
  GEN_TAC THEN INDUCT_TAC THENL
  [REWRITE_TAC[binom; FACT; EXP; MULT_CLAUSES; LE_REFL];
   ASM_CASES_TAC `r < n` THENL
   [SUBGOAL_THEN `binom (n, SUC r) * FACT (SUC r) = (n - r) * (binom (n, r) * FACT r)`
      SUBST1_TAC THENL
    [REWRITE_TAC[FACT] THEN
     MP_TAC (SPECL [`n:num`; `r:num`] BINOM_STEP_EQ) THEN
     CONV_TAC NUM_RING;
     REWRITE_TAC[EXP] THEN
     MATCH_MP_TAC LE_MULT2 THEN CONJ_TAC THENL [ARITH_TAC; ASM_REWRITE_TAC[]]];
    SUBGOAL_THEN `binom (n, SUC r) = 0` SUBST1_TAC THENL
    [REWRITE_TAC[BINOM_EQ_0] THEN ASM_ARITH_TAC;
     REWRITE_TAC[MULT_CLAUSES; LE_0]]]]);;

let REAL_BINOM_LE_POW_OVER_FACT = prove
 (`!n r. &(binom (n, r)) <= (&n pow r) / &(FACT r)`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[REAL_LE_RDIV_EQ; REAL_OF_NUM_LT; FACT_LT] THEN
  REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_POW; REAL_OF_NUM_LE] THEN
  MATCH_ACCEPT_TAC BINOM_MUL_FACT_LE_POW);;

let REAL_BERNOULLI_ONE_MINUS = prove
 (`!x r. &0 <= x /\ x <= &1 ==> &1 - &r * x <= (&1 - x) pow r`,
  GEN_TAC THEN INDUCT_TAC THENL
  [REWRITE_TAC[real_pow; REAL_MUL_LZERO; REAL_SUB_RZERO; REAL_LE_REFL];
   STRIP_TAC THEN
   REWRITE_TAC[real_pow; GSYM REAL_OF_NUM_SUC] THEN
   MATCH_MP_TAC REAL_LE_TRANS THEN
   EXISTS_TAC `(&1 - x) * (&1 - &r * x)` THEN CONJ_TAC THENL
   [SUBGOAL_THEN `&0 <= &r * x * x` MP_TAC THENL
    [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
     MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
     REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_SUB_LE]]]);;

let REAL_FORS_OCC_LE_LINEAR = prove
 (`!M k r. 1 <= M ==> (&1 - (&1 - inv(&M)) pow r) pow k <= (&r / &M) pow k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= inv(&M) /\ inv(&M) <= &1` STRIP_ASSUME_TAC THENL
  [CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_INV THEN REWRITE_TAC[REAL_POS];
    MATCH_MP_TAC REAL_INV_LE_1 THEN ASM_REWRITE_TAC[REAL_OF_NUM_LE]]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL
  [REWRITE_TAC[REAL_SUB_LE] THEN
   MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REAL_ARITH_TAC;
   MP_TAC (SPECL [`inv(&M)`; `r:num`] REAL_BERNOULLI_ONE_MINUS) THEN
   ASM_REWRITE_TAC[real_div] THEN REAL_ARITH_TAC]);;

let REAL_ONE_MINUS_INV_LE_INV_ONE_PLUS = prove
 (`!D m. 1 <= D ==> (&1 - inv(&D)) pow m <= inv((&1 + inv(&D)) pow m)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= inv(&D) /\ inv(&D) <= &1` STRIP_ASSUME_TAC THENL
  [CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_INV THEN REWRITE_TAC[REAL_POS];
    MATCH_MP_TAC REAL_INV_LE_1 THEN ASM_REWRITE_TAC[REAL_OF_NUM_LE]]; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_POW_INV] THEN
  MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL
  [ASM_REAL_ARITH_TAC;
   SUBGOAL_THEN `&0 < &1 + inv(&D)` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
   SUBGOAL_THEN `inv (&1 + inv(&D)) = &1 / (&1 + inv(&D))` SUBST1_TAC THENL
   [REWRITE_TAC[real_div; REAL_MUL_LID]; ALL_TAC] THEN
   ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
   REWRITE_TAC[REAL_ARITH `(&1 - x) * (&1 + x) = &1 - x * x`] THEN
   SUBGOAL_THEN `&0 <= inv(&D) * inv(&D)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
    REAL_ARITH_TAC]]);;

let REAL_BINOM_PARTIAL_LE_ONE_PLUS_POW = prove
 (`!D m K. 1 <= D /\ K <= m
           ==> sum (0..K) (\t. &(binom (m, t)) * inv(&D) pow t)
               <= (&1 + inv(&D)) pow m`,
  REPEAT STRIP_TAC THEN
  MP_TAC (SPECL [`m:num`; `inv(&D)`; `&1`] REAL_BINOMIAL_THEOREM) THEN
  REWRITE_TAC[REAL_POW_ONE; REAL_MUL_RID; REAL_ADD_SYM] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
  REWRITE_TAC[FINITE_NUMSEG; SUBSET_NUMSEG] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
  MATCH_MP_TAC REAL_POW_LE THEN MATCH_MP_TAC REAL_LE_INV THEN REWRITE_TAC[REAL_POS]);;

let REAL_BINOM_PROB_PARTIAL_UB = prove
 (`!D m K. 1 <= D /\ K <= m
           ==> (&1 - inv(&D)) pow m
               <= inv (sum (0..K) (\t. &(binom (m, t)) * inv(&D) pow t))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `inv ((&1 + inv(&D)) pow m)` THEN CONJ_TAC THENL
  [ASM_SIMP_TAC[REAL_ONE_MINUS_INV_LE_INV_ONE_PLUS];
   MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LTE_TRANS THEN
    EXISTS_TAC `(&(binom (m, 0)) * inv(&D) pow 0)` THEN CONJ_TAC THENL
    [REWRITE_TAC[binom; real_pow; REAL_MUL_RID; REAL_LT_01];
     SUBGOAL_THEN `(&(binom (m, 0)) * inv(&D) pow 0) =
                   sum {0} (\t. &(binom (m, t)) * inv(&D) pow t)` SUBST1_TAC THENL
     [REWRITE_TAC[SUM_SING]; ALL_TAC] THEN
     MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
     REWRITE_TAC[FINITE_NUMSEG; SING_SUBSET; IN_NUMSEG; LE_0] THEN
     REPEAT STRIP_TAC THEN
     MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
     MATCH_MP_TAC REAL_POW_LE THEN MATCH_MP_TAC REAL_LE_INV THEN REWRITE_TAC[REAL_POS]];
    ASM_SIMP_TAC[REAL_BINOM_PARTIAL_LE_ONE_PLUS_POW]]]);;

let REAL_BINOM_PROB_CHUNK_UB = prove
 (`!D m m0 K S. 1 <= D /\ K <= m0 /\ S * m0 <= m
                ==> (&1 - inv(&D)) pow m
                    <= inv ((sum (0..K) (\t. &(binom (m0, t)) * inv(&D) pow t)) pow S)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= &1 - inv(&D) /\ &1 - inv(&D) <= &1` STRIP_ASSUME_TAC THENL
  [SUBGOAL_THEN `&0 <= inv(&D) /\ inv(&D) <= &1` MP_TAC THENL
   [CONJ_TAC THENL
    [MATCH_MP_TAC REAL_LE_INV THEN REWRITE_TAC[REAL_POS];
     MATCH_MP_TAC REAL_INV_LE_1 THEN ASM_REWRITE_TAC[REAL_OF_NUM_LE]];
    REAL_ARITH_TAC]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(&1 - inv(&D)) pow (S * m0)` THEN CONJ_TAC THENL
  [SUBGOAL_THEN `m = (S * m0) + (m - S * m0)` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
   REWRITE_TAC[REAL_POW_ADD] THEN
   GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
   MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REWRITE_TAC[]];
   SUBGOAL_THEN `S * m0 = m0 * S` SUBST1_TAC THENL [REWRITE_TAC[MULT_SYM]; ALL_TAC] THEN
   REWRITE_TAC[GSYM REAL_POW_POW; GSYM REAL_POW_INV] THEN
   MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_BINOM_PROB_PARTIAL_UB THEN ASM_REWRITE_TAC[]]]);;

let FORS_BINOM_PROB = new_definition
 `FORS_BINOM_PROB H qs r =
    &(binom (qs, r)) * inv(&(2 EXP H)) pow r * (&1 - inv(&(2 EXP H))) pow (qs - r)`;;

let FORS_OCC = new_definition
 `FORS_OCC k a r = (&1 - (&1 - inv(&(2 EXP a))) pow r) pow k`;;

let FORS_EXACT_EXPECTATION = new_definition
 `FORS_EXACT_EXPECTATION H k a qs =
    sum (0..qs) (\r. FORS_BINOM_PROB H qs r * FORS_OCC k a r)`;;

let BINOM_TAIL_STEP_RATIO = prove
 (`!H qs R r.
     1 <= H /\ R <= r /\ r < qs
     ==> FORS_BINOM_PROB H qs (SUC r) * &((R + 1) * (2 EXP H - 1))
         <= FORS_BINOM_PROB H qs r * &qs`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[FORS_BINOM_PROB] THEN
  ABBREV_TAC `D = 2 EXP H` THEN
  SUBGOAL_THEN `2 <= D` ASSUME_TAC THENL
  [EXPAND_TAC "D" THEN
   MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `2 EXP 1` THEN CONJ_TAC THENL
   [ARITH_TAC; REWRITE_TAC[LE_EXP] THEN ASM_ARITH_TAC]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &D /\ &0 < &(D - 1)` STRIP_ASSUME_TAC THENL
  [CONJ_TAC THEN REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&1 - inv(&D) = &(D - 1) / &D` ASSUME_TAC THENL
  [ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB; ARITH_RULE `2 <= D ==> 1 <= D`] THEN
   ASM_SIMP_TAC[REAL_FIELD `&0 < &D ==> &1 - inv(&D) = (&D - &1) / &D`]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `qs - r = SUC (qs - SUC r)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `SUC r * binom (qs, SUC r) = (qs - r) * binom (qs, r)` ASSUME_TAC THENL
  [REWRITE_TAC[BINOM_STEP_EQ]; ALL_TAC] THEN
  ASM_REWRITE_TAC[real_pow; REAL_OF_NUM_MUL] THEN
  SUBGOAL_THEN `&0 < &(SUC r)`
    (fun th -> ONCE_REWRITE_TAC[GSYM (MATCH_MP REAL_LE_LMUL_EQ th)]) THENL
  [REWRITE_TAC[REAL_OF_NUM_LT] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&(SUC r) * &(binom (qs, SUC r)) = &(qs - r) * &(binom (qs, r))`
    ASSUME_TAC THENL
  [REWRITE_TAC[REAL_OF_NUM_MUL; BINOM_STEP_EQ]; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_MUL_ASSOC] THEN
  SUBGOAL_THEN
   `&(SUC r) * &(binom (qs, SUC r)) * inv(&D) * inv(&D) pow r *
     (&(D - 1) / &D) pow (qs - SUC r) * &(R + 1) * &(D - 1) =
    (&(qs - r) * &(R + 1)) * (&(binom (qs, r)) * inv(&D) pow r * (&(D - 1) / &D) pow (qs - SUC r) * (&(D - 1) / &D))`
   SUBST1_TAC THENL
  [REWRITE_TAC[real_div] THEN
   POP_ASSUM (fun th -> MP_TAC th THEN CONV_TAC REAL_RING); ALL_TAC] THEN
  SUBGOAL_THEN
   `&(SUC r) * &(binom (qs, r)) * inv(&D) pow r * (&(D - 1) / &D) *
     (&(D - 1) / &D) pow (qs - SUC r) * &qs =
    (&(SUC r) * &qs) * (&(binom (qs, r)) * inv(&D) pow r * (&(D - 1) / &D) pow (qs - SUC r) * (&(D - 1) / &D))`
   SUBST1_TAC THENL
  [CONV_TAC REAL_RING; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
  [REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_LE] THEN
   MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `qs * (R + 1)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC LE_MULT2 THEN CONJ_TAC THENL [ARITH_TAC; REWRITE_TAC[LE_REFL]];
    GEN_REWRITE_TAC LAND_CONV [MULT_SYM] THEN MATCH_MP_TAC LE_MULT2 THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[LE_REFL]]];
   MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REWRITE_TAC[REAL_POS]; ALL_TAC] THEN
   MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE THEN MATCH_MP_TAC REAL_LE_INV THEN REWRITE_TAC[REAL_POS]; ALL_TAC] THEN
   MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE THEN MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_POS];
    MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_POS]]]);;

let GEOM_TAIL_SUM_REAL = prove
 (`!f R qs ratio.
     R <= qs /\ &0 <= ratio /\ ratio < &1 /\
     (!r. R <= r /\ r <= qs ==> &0 <= f r) /\
     (!r. R <= r /\ r < qs ==> f (SUC r) <= ratio * f r)
     ==> sum (R..qs) f <= f R / (&1 - ratio)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN (CONJUNCTS_THEN2 (LABEL_TAC "hR")
   (CONJUNCTS_THEN2 (LABEL_TAC "hpos")
    (CONJUNCTS_THEN2 (LABEL_TAC "hlt")
     (CONJUNCTS_THEN2 (LABEL_TAC "hfpos") (LABEL_TAC "hstep"))))) THEN
  SUBGOAL_THEN `!k. R + SUC k <= qs ==> sum (R + 1..R + SUC k) f <= ratio * sum (R..R + k) f`
    (LABEL_TAC "hshift") THENL
  [INDUCT_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `R + SUC 0 = R + 1 /\ R + 0 = R` (fun th -> REWRITE_TAC[th]) THENL
    [ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[SUM_SING_NUMSEG; GSYM ADD1] THEN
    USE_THEN "hstep" (MP_TAC o SPEC `R:num`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[]];
    DISCH_TAC THEN
    SUBGOAL_THEN
     `sum (R + 1..R + SUC (SUC k)) f = sum (R + 1..R + SUC k) f + f (SUC (R + SUC k)) /\
      sum (R..R + SUC k) f = sum (R..R + k) f + f (SUC (R + k))`
     (fun th -> REWRITE_TAC[th]) THENL
    [CONJ_TAC THENL
     [SUBGOAL_THEN `R + SUC (SUC k) = SUC (R + SUC k)` SUBST1_TAC THENL [ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[SUM_CLAUSES_NUMSEG; ARITH_RULE `R + 1 <= SUC (R + SUC k)`];
      SUBGOAL_THEN `R + SUC k = SUC (R + k)` SUBST1_TAC THENL [ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[SUM_CLAUSES_NUMSEG; ARITH_RULE `R <= SUC (R + k)`]]; ALL_TAC] THEN
    REWRITE_TAC[REAL_ADD_LDISTRIB] THEN
    MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THENL
    [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
     SUBGOAL_THEN `R + SUC k = SUC (R + k)` (fun th -> REWRITE_TAC[th]) THENL [ARITH_TAC; ALL_TAC] THEN
     USE_THEN "hstep" (MP_TAC o SPEC `SUC (R + k)`) THEN
     ANTS_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[]]]]; ALL_TAC] THEN
  SUBGOAL_THEN `!m. R + m <= qs ==> sum (R..R + m) f * (&1 - ratio) <= f R`
    (LABEL_TAC "hmain") THENL
  [INDUCT_TAC THENL
   [DISCH_TAC THEN REWRITE_TAC[ADD_CLAUSES; SUM_SING_NUMSEG] THEN
    REWRITE_TAC[REAL_SUB_LDISTRIB; REAL_MUL_RID] THEN
    SUBGOAL_THEN `&0 <= (f:num->real) R * ratio` MP_TAC THENL
    [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
     USE_THEN "hfpos" (MP_TAC o SPEC `R:num`) THEN
     ANTS_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[]];
     REAL_ARITH_TAC];
    DISCH_TAC THEN
    SUBGOAL_THEN `sum (R + 1..R + SUC m) f <= ratio * sum (R..R + m) f` ASSUME_TAC THENL
    [USE_THEN "hshift" (MP_TAC o SPEC `m:num`) THEN
     ANTS_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[]]; ALL_TAC] THEN
    SUBGOAL_THEN `sum (R..R + SUC m) f = f R + sum (R + 1..R + SUC m) f` ASSUME_TAC THENL
    [MP_TAC (SPECL [`f:num->real`; `R:num`; `R + SUC m`] SUM_CLAUSES_LEFT) THEN
     ANTS_TAC THENL [ARITH_TAC; REWRITE_TAC[ADD1]]; ALL_TAC] THEN
    SUBGOAL_THEN `sum (R..R + m) f <= sum (R..R + SUC m) f` ASSUME_TAC THENL
    [SUBGOAL_THEN `sum (R..R + SUC m) f = sum (R..R + m) f + f (SUC (R + m))` SUBST1_TAC THENL
     [SUBGOAL_THEN `R + SUC m = SUC (R + m)` SUBST1_TAC THENL [ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[SUM_CLAUSES_NUMSEG; ARITH_RULE `R <= SUC (R + m)`]; ALL_TAC] THEN
     USE_THEN "hfpos" (MP_TAC o SPEC `SUC (R + m)`) THEN
     ANTS_TAC THENL [ASM_ARITH_TAC; REAL_ARITH_TAC]; ALL_TAC] THEN
    SUBGOAL_THEN `ratio * sum (R..R + m) f <= ratio * sum (R..R + SUC m) f` ASSUME_TAC THENL
    [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &1 - ratio` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
  USE_THEN "hmain" (MP_TAC o SPEC `qs - R`) THEN
  SUBGOAL_THEN `R + (qs - R) = qs` (fun th -> REWRITE_TAC[th; LE_REFL]) THEN
  ASM_ARITH_TAC);;

let FORS_TERM_UB = new_definition
 `FORS_TERM_UB H k a qs rExact r =
    (&qs pow r / (&(FACT r) * &(2 EXP H) pow r)) *
    (if r <= rExact then FORS_OCC k a r else (&r / &(2 EXP a)) pow k)`;;

let FORS_TAIL_UB = new_definition
 `FORS_TAIL_UB H qs R =
    (&qs pow R / (&(FACT R) * &(2 EXP H) pow R)) /
    (&1 - &qs / &((R + 1) * (2 EXP H - 1)))`;;

let FORS_UPPER_BOUND = new_definition
 `FORS_UPPER_BOUND H k a qs rExact R K S =
    inv (sum (0..K) (\t. &(binom ((qs - R) DIV S, t)) * inv(&(2 EXP H)) pow t) pow S) *
    (sum (1..R - 1) (FORS_TERM_UB H k a qs rExact) + FORS_TAIL_UB H qs R)`;;

let FORS_OCC_BOUNDS = prove
 (`!k a r. &0 <= FORS_OCC k a r /\ FORS_OCC k a r <= &1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FORS_OCC] THEN
  SUBGOAL_THEN `&0 <= inv(&(2 EXP a)) /\ inv(&(2 EXP a)) <= &1` STRIP_ASSUME_TAC THENL
  [CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_INV THEN REWRITE_TAC[REAL_POS];
    MATCH_MP_TAC REAL_INV_LE_1 THEN REWRITE_TAC[REAL_OF_NUM_LE] THEN
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `2 EXP 0` THEN
    REWRITE_TAC[EXP; LE_REFL; LE_EXP] THEN ARITH_TAC]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (&1 - inv(&(2 EXP a))) pow r /\ (&1 - inv(&(2 EXP a))) pow r <= &1`
    STRIP_ASSUME_TAC THENL
  [CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REAL_ARITH_TAC]; ALL_TAC] THEN
  CONJ_TAC THENL
  [MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
   MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REAL_ARITH_TAC]);;

let FORS_EXACT_EXPECTATION_LE_UPPER_BOUND = prove
 (`!H k a qs rExact R K S.
     1 <= H /\ 1 <= k /\ 1 <= a /\ 1 <= rExact /\ rExact < R /\ R <= qs /\
     1 <= S /\ K <= (qs - R) DIV S /\ qs < (R + 1) * (2 EXP H - 1)
     ==> FORS_EXACT_EXPECTATION H k a qs <=
         FORS_UPPER_BOUND H k a qs rExact R K S`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[FORS_EXACT_EXPECTATION; FORS_UPPER_BOUND] THEN
  ABBREV_TAC `invExp = inv (sum (0..K) (\t. &(binom ((qs - R) DIV S, t)) * inv(&(2 EXP H)) pow t) pow S)` THEN
  SUBGOAL_THEN `1 <= 2 EXP H /\ 1 <= 2 EXP a` STRIP_ASSUME_TAC THENL
  [CONJ_TAC THEN MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `2 EXP 0` THEN
   REWRITE_TAC[EXP; LE_REFL; LE_EXP] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `S * ((qs - R) DIV S) <= qs - R` ASSUME_TAC THENL
  [MP_TAC (SPECL [`qs - R`; `S:num`] DIVISION) THEN
   ANTS_TAC THENL [ASM_ARITH_TAC; ARITH_TAC]; ALL_TAC] THEN
  SUBGOAL_THEN `!m. qs - R <= m ==> (&1 - inv(&(2 EXP H))) pow m <= invExp` (LABEL_TAC "hinvExp") THENL
  [REPEAT STRIP_TAC THEN EXPAND_TAC "invExp" THEN
   MATCH_MP_TAC REAL_BINOM_PROB_CHUNK_UB THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= invExp` ASSUME_TAC THENL
  [EXPAND_TAC "invExp" THEN MATCH_MP_TAC REAL_LE_INV THEN MATCH_MP_TAC REAL_POW_LE THEN
   MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
   MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
   MATCH_MP_TAC REAL_POW_LE THEN MATCH_MP_TAC REAL_LE_INV THEN REWRITE_TAC[REAL_POS]; ALL_TAC] THEN
  REWRITE_TAC[REAL_ADD_LDISTRIB; GSYM SUM_LMUL] THEN
  SUBGOAL_THEN
   `sum (0..qs) (\r. FORS_BINOM_PROB H qs r * FORS_OCC k a r) =
    sum (1..R - 1) (\r. FORS_BINOM_PROB H qs r * FORS_OCC k a r) +
    sum (R..qs) (\r. FORS_BINOM_PROB H qs r * FORS_OCC k a r)` SUBST1_TAC THENL
  [SUBGOAL_THEN `FORS_OCC k a 0 = &0` ASSUME_TAC THENL
   [REWRITE_TAC[FORS_OCC; real_pow; REAL_SUB_REFL; REAL_POW_ZERO] THEN ASM_ARITH_TAC; ALL_TAC] THEN
   MP_TAC (SPECL [`\r. FORS_BINOM_PROB H qs r * FORS_OCC k a r`; `0`; `qs:num`] SUM_CLAUSES_LEFT) THEN
   ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
   ASM_REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_LID; ARITH_RULE `0 + 1 = 1`] THEN
   DISCH_THEN SUBST1_TAC THEN
   MP_TAC (SPECL [`\r. FORS_BINOM_PROB H qs r * FORS_OCC k a r`; `1`; `R - 1`; `qs:num`] SUM_COMBINE_R) THEN
   ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
   SUBGOAL_THEN `R - 1 + 1 = R` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
   DISCH_THEN (fun th -> REWRITE_TAC[th]); ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THENL
  [MATCH_MP_TAC SUM_LE_NUMSEG THEN REPEAT STRIP_TAC THEN
   REWRITE_TAC[FORS_BINOM_PROB; FORS_TERM_UB] THEN
   SUBGOAL_THEN
    `&(binom (qs, i)) * inv(&(2 EXP H)) pow i <= &qs pow i / (&(FACT i) * &(2 EXP H) pow i)`
    ASSUME_TAC THENL
   [REWRITE_TAC[real_div; REAL_INV_MUL; REAL_POW_INV; REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
    [REWRITE_TAC[GSYM real_div; REAL_BINOM_LE_POW_OVER_FACT];
     MATCH_MP_TAC REAL_LE_INV THEN MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC[REAL_POS]]; ALL_TAC] THEN
   SUBGOAL_THEN `(&1 - inv(&(2 EXP H))) pow (qs - i) <= invExp` ASSUME_TAC THENL
   [USE_THEN "hinvExp" MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
   SUBGOAL_THEN
    `FORS_OCC k a i <= (if i <= rExact then FORS_OCC k a i else (&i / &(2 EXP a)) pow k)`
    ASSUME_TAC THENL
   [COND_CASES_TAC THEN REWRITE_TAC[REAL_LE_REFL; FORS_OCC] THEN
    ASM_SIMP_TAC[REAL_FORS_OCC_LE_LINEAR]; ALL_TAC] THEN
   SUBGOAL_THEN `&0 <= FORS_OCC k a i` ASSUME_TAC THENL [REWRITE_TAC[FORS_OCC_BOUNDS]; ALL_TAC] THEN
   SUBGOAL_THEN `&0 <= (&1 - inv(&(2 EXP H))) pow (qs - i)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC[REAL_SUB_LE] THEN
    MATCH_MP_TAC REAL_INV_LE_1 THEN ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
   SUBGOAL_THEN `&0 <= &(binom (qs, i)) * inv(&(2 EXP H)) pow i` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
    MATCH_MP_TAC REAL_POW_LE THEN MATCH_MP_TAC REAL_LE_INV THEN REWRITE_TAC[REAL_POS]; ALL_TAC] THEN
   SUBGOAL_THEN
    `(&(binom (qs, i)) * inv(&(2 EXP H)) pow i * (&1 - inv(&(2 EXP H))) pow (qs - i)) * FORS_OCC k a i =
     (&1 - inv(&(2 EXP H))) pow (qs - i) * ((&(binom (qs, i)) * inv(&(2 EXP H)) pow i) * FORS_OCC k a i)`
    SUBST1_TAC THENL [CONV_TAC REAL_RING; ALL_TAC] THEN
   MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[]];
   MATCH_MP_TAC REAL_LE_TRANS THEN
   EXISTS_TAC `sum (R..qs) (FORS_BINOM_PROB H qs)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE_NUMSEG THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
    [REWRITE_TAC[FORS_BINOM_PROB] THEN
     MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REWRITE_TAC[REAL_POS]; ALL_TAC] THEN
     MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN MATCH_MP_TAC REAL_LE_INV THEN REWRITE_TAC[REAL_POS];
      MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC[REAL_SUB_LE] THEN MATCH_MP_TAC REAL_INV_LE_1 THEN
      ASM_REWRITE_TAC[REAL_OF_NUM_LE]];
     REWRITE_TAC[FORS_OCC_BOUNDS]];
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `FORS_BINOM_PROB H qs R / (&1 - &qs / &((R + 1) * (2 EXP H - 1)))` THEN
    CONJ_TAC THENL
    [MATCH_MP_TAC GEOM_TAIL_SUM_REAL THEN
     SUBGOAL_THEN `&0 < &((R + 1) * (2 EXP H - 1))` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LT; LT_MULT] THEN
      CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `2 <= 2 EXP H` MP_TAC THENL
      [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `2 EXP 1` THEN CONJ_TAC THENL
       [ARITH_TAC; REWRITE_TAC[LE_EXP] THEN ASM_ARITH_TAC]; ARITH_TAC]; ALL_TAC] THEN
     REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_POS] THEN ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_LT_LDIV_EQ; REAL_MUL_LID; REAL_OF_NUM_LT];
      REPEAT STRIP_TAC THEN REWRITE_TAC[FORS_BINOM_PROB] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REWRITE_TAC[REAL_POS]; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
      [MATCH_MP_TAC REAL_POW_LE THEN MATCH_MP_TAC REAL_LE_INV THEN REWRITE_TAC[REAL_POS];
       MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC[REAL_SUB_LE] THEN MATCH_MP_TAC REAL_INV_LE_1 THEN
       ASM_REWRITE_TAC[REAL_OF_NUM_LE]];
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(&qs / &((R + 1) * (2 EXP H - 1))) * FORS_BINOM_PROB H qs r = (FORS_BINOM_PROB H qs r * &qs) / &((R + 1) * (2 EXP H - 1))`
        SUBST1_TAC THENL [REWRITE_TAC[real_div] THEN CONV_TAC REAL_RING; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
      MATCH_MP_TAC BINOM_TAIL_STEP_RATIO THEN ASM_REWRITE_TAC[]];
     REWRITE_TAC[FORS_TAIL_UB] THEN
     SUBGOAL_THEN `&0 < &1 - &qs / &((R + 1) * (2 EXP H - 1))` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_SUB_LT] THEN
      SUBGOAL_THEN `&0 < &((R + 1) * (2 EXP H - 1))` ASSUME_TAC THENL
      [REWRITE_TAC[REAL_OF_NUM_LT; LT_MULT] THEN CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
       SUBGOAL_THEN `2 <= 2 EXP H` MP_TAC THENL
       [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `2 EXP 1` THEN CONJ_TAC THENL
        [ARITH_TAC; REWRITE_TAC[LE_EXP] THEN ASM_ARITH_TAC]; ARITH_TAC]; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LT_LDIV_EQ; REAL_MUL_LID; REAL_OF_NUM_LT]; ALL_TAC] THEN
     SUBGOAL_THEN
      `invExp * ((&qs pow R / (&(FACT R) * &(2 EXP H) pow R)) / (&1 - &qs / &((R + 1) * (2 EXP H - 1)))) =
       (invExp * (&qs pow R / (&(FACT R) * &(2 EXP H) pow R))) / (&1 - &qs / &((R + 1) * (2 EXP H - 1)))`
      SUBST1_TAC THENL [REWRITE_TAC[real_div; REAL_MUL_ASSOC]; ALL_TAC] THEN
     ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN
     REWRITE_TAC[FORS_BINOM_PROB] THEN
     SUBGOAL_THEN
      `&(binom (qs, R)) * inv(&(2 EXP H)) pow R * (&1 - inv(&(2 EXP H))) pow (qs - R) =
       (&1 - inv(&(2 EXP H))) pow (qs - R) * (&(binom (qs, R)) * inv(&(2 EXP H)) pow R)`
      SUBST1_TAC THENL [CONV_TAC REAL_RING; ALL_TAC] THEN
     MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC[REAL_SUB_LE] THEN
      MATCH_MP_TAC REAL_INV_LE_1 THEN ASM_REWRITE_TAC[REAL_OF_NUM_LE];
      USE_THEN "hinvExp" MATCH_MP_TAC THEN REWRITE_TAC[LE_REFL];
      MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
      MATCH_MP_TAC REAL_POW_LE THEN MATCH_MP_TAC REAL_LE_INV THEN REWRITE_TAC[REAL_POS];
      REWRITE_TAC[real_div; REAL_INV_MUL; REAL_POW_INV; REAL_MUL_ASSOC] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
      [REWRITE_TAC[GSYM real_div; REAL_BINOM_LE_POW_OVER_FACT];
       MATCH_MP_TAC REAL_LE_INV THEN MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC[REAL_POS]]]]]]);;

(* ------------------------------------------------------------------------- *)
(* Section 3: Kernel-Certified Exact Binomial Bounds (SLINCS-128/144/160)    *)
(* ------------------------------------------------------------------------- *)
(* Section 3: Kernel-Certified Exact Binomial Bounds (SLINCS-128/144/160)    *)
(*   Fast kernel-sound dyadic interval evaluator: every rounding step is     *)
(*   proved inside the HOL Light kernel via REAL_RAT_LE_CONV & REAL_LE_*.    *)
(* ------------------------------------------------------------------------- *)

let BINOM_DIV_STEP = prove
 (`!n r q. SUC r * q = (n - r) * binom (n, r) ==> binom (n, SUC r) = q`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `SUC r * binom (n, SUC r) = SUC r * q` MP_TAC THENL
  [ASM_REWRITE_TAC[BINOM_STEP_EQ];
   REWRITE_TAC[EQ_MULT_LCANCEL; NOT_SUC]]);;

let fast_binom_thm n_num k_int =
  let n_tm = mk_numeral n_num in
  let rec go r cur_th =
    if r = k_int then cur_th
    else
      let r_tm = mk_small_numeral r in
      let cur_val = dest_numeral (rand (concl cur_th)) in
      let q_val = quo_num (mult_num (sub_num n_num (Num.num_of_int r)) cur_val) (Num.num_of_int (r + 1)) in
      let q_tm = mk_numeral q_val in
      let lhs_tm = mk_comb (mk_comb (`( * ):num->num->num`, mk_comb (`SUC`, r_tm)), q_tm) in
      let rhs_tm = mk_comb (mk_comb (`( * ):num->num->num`,
        mk_comb (mk_comb (`(-):num->num->num`, n_tm), r_tm)), rand (concl cur_th)) in
      let eq_num = EQT_ELIM ((LAND_CONV NUM_REDUCE_CONV THENC RAND_CONV NUM_REDUCE_CONV THENC NUM_EQ_CONV)
        (mk_eq (lhs_tm, rhs_tm))) in
      let eq_full = TRANS eq_num (AP_TERM (mk_comb (`( * ):num->num->num`,
        mk_comb (mk_comb (`(-):num->num->num`, n_tm), r_tm))) (SYM cur_th)) in
      let step_th = MATCH_MP BINOM_DIV_STEP eq_full in
      let suc_eq = AP_TERM `binom` (AP_TERM (mk_comb (`(,):num->num->num#num`, n_tm))
        (SYM (NUM_SUC_CONV (mk_comb (`SUC`, r_tm))))) in
      go (r + 1) (TRANS suc_eq step_th)
  in
  go 0 (SPEC n_tm (CONJUNCT1 binom));;

let rat_floor_sig q sig_bits =
  if Num.le_num q (Num.num_of_int 0) then (Num.num_of_int 0, Num.num_of_int 1)
  else
    let target = power_num (Num.num_of_int 2) (Num.num_of_int sig_bits) in
    let rec find_s s =
      let sc = power_num (Num.num_of_int 2) (Num.num_of_int s) in
      if Num.ge_num (mult_num q sc) target then (floor_num (mult_num q sc), sc)
      else find_s (s + 24)
    in find_s 0;;

let rat_ceil_sig q sig_bits =
  if Num.le_num q (Num.num_of_int 0) then (Num.num_of_int 0, Num.num_of_int 1)
  else
    let target = power_num (Num.num_of_int 2) (Num.num_of_int sig_bits) in
    let rec find_s s =
      let sc = power_num (Num.num_of_int 2) (Num.num_of_int s) in
      if Num.ge_num (mult_num q sc) target then (ceiling_num (mult_num q sc), sc)
      else find_s (s + 24)
    in find_s 0;;

let rat_floor_dyadic q bits = rat_floor_sig q bits;;
let rat_ceil_dyadic q bits = rat_ceil_sig q bits;;

let rat_ceil_fixed q bits =
  let sc = power_num (Num.num_of_int 2) (Num.num_of_int bits) in
  (ceiling_num (mult_num q sc), sc);;

let mk_rfrac n_num d_num =
  mk_comb (mk_comb (`(/):real->real->real`,
    mk_comb (`real_of_num`, mk_numeral n_num)),
    mk_comb (`real_of_num`, mk_numeral d_num));;

let rat_le a b = EQT_ELIM (REAL_RAT_REDUCE_CONV (mk_comb (mk_comb (`(<=):real->real->bool`, a), b)));;
let rat_lt a b = EQT_ELIM (REAL_RAT_REDUCE_CONV (mk_comb (mk_comb (`(<):real->real->bool`, a), b)));;
let rat_eq a b = EQT_ELIM (REAL_RAT_REDUCE_CONV (mk_eq (a, b)));;

let num_reduce_eq tm = EQT_ELIM (NUM_REDUCE_CONV (mk_eq (tm, rand (concl (NUM_REDUCE_CONV tm)))));;

let POW_STEP_LB = prove
 (`!x y lo e. &0 <= y /\ y <= x pow e /\ &0 <= x /\ lo <= x * y ==> lo <= x pow SUC e`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[real_pow] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `x * y:real` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]);;

let POW_STEP_UB = prove
 (`!x y hi e. &0 <= x /\ x pow e <= y /\ x * y <= hi ==> x pow SUC e <= hi`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[real_pow] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `x * y:real` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]);;

(* Linear kernel-sound dyadic power bounds (fast for e <= 20!). *)
let prove_pow_lb x_tm x_q e_int bits =
  let xpos = rat_le `&0` x_tm in
  let rec go e =
    if e = 0 then
      (Num.num_of_int 1, `&1`, prove (mk_comb (`(<=) (&1)`, mk_comb (mk_comb (`(pow):real->num->real`, x_tm), `0`)),
        REWRITE_TAC[real_pow; REAL_LE_REFL]))
    else
      let (q1, tm1, th1) = go (e - 1) in
      let (fl, sc) = rat_floor_dyadic (mult_num x_q q1) bits in
      let lo_tm = mk_rfrac fl sc in
      let step = MATCH_MP POW_STEP_LB (end_itlist CONJ
        [rat_le `&0` tm1; th1; xpos; rat_le lo_tm (mk_comb (mk_comb (`( * ):real->real->real`, x_tm), tm1))]) in
      let suc_th = SYM (NUM_SUC_CONV (mk_comb (`SUC`, mk_small_numeral (e - 1)))) in
      (div_num fl sc, lo_tm,
       EQ_MP (AP_TERM (mk_comb (`(<=):real->real->bool`, lo_tm))
         (AP_TERM (mk_comb (`(pow):real->num->real`, x_tm)) (SYM suc_th))) step)
  in
  go e_int;;

let prove_pow_ub x_tm x_q e_int bits =
  let xpos = rat_le `&0` x_tm in
  let rec go e =
    if e = 0 then
      (Num.num_of_int 1, `&1`, prove (mk_comb (mk_comb (`(<=):real->real->bool`,
        mk_comb (mk_comb (`(pow):real->num->real`, x_tm), `0`)), `&1`),
        REWRITE_TAC[real_pow; REAL_LE_REFL]))
    else
      let (q1, tm1, th1) = go (e - 1) in
      let (cl, sc) = rat_ceil_dyadic (mult_num x_q q1) bits in
      let hi_tm = mk_rfrac cl sc in
      let step = MATCH_MP POW_STEP_UB (end_itlist CONJ
        [xpos; th1; rat_le (mk_comb (mk_comb (`( * ):real->real->real`, x_tm), tm1)) hi_tm]) in
      let suc_th = SYM (NUM_SUC_CONV (mk_comb (`SUC`, mk_small_numeral (e - 1)))) in
      (div_num cl sc, hi_tm,
       EQ_MP (AP_THM (AP_TERM `(<=):real->real->bool`
         (AP_TERM (mk_comb (`(pow):real->num->real`, x_tm)) (SYM suc_th))) hi_tm) step)
  in
  go e_int;;

let prove_denom_sum_lb m_num d_num k_int bits =
  let m_tm = mk_numeral m_num and d_tm = mk_numeral d_num in
  let inv_d_q = div_num (Num.num_of_int 1) d_num in
  let f_tm = mk_abs (`t:num`,
    mk_comb (mk_comb (`( * ):real->real->real`,
      mk_comb (`real_of_num`, mk_comb (`binom`, mk_pair (m_tm, `t:num`)))),
      mk_comb (mk_comb (`(pow):real->num->real`, mk_comb (`inv`, mk_comb (`real_of_num`, d_tm))), `t:num`))) in
  let rec go t =
    let b_th = fast_binom_thm m_num t in
    let b_val = dest_numeral (rand (concl b_th)) in
    let term_q = mult_num b_val (power_num inv_d_q (Num.num_of_int t)) in
    let (fl, sc) = rat_floor_dyadic term_q bits in
    let term_lo = mk_rfrac fl sc and t_tm = mk_small_numeral t in
    let subst_b = AP_THM (AP_TERM `( * ):real->real->real` (AP_TERM `real_of_num` b_th))
      (mk_comb (mk_comb (`(pow):real->num->real`, mk_comb (`inv`, mk_comb (`real_of_num`, d_tm))), t_tm)) in
    let term_le = EQ_MP (AP_TERM (mk_comb (`(<=):real->real->bool`, term_lo)) (SYM subst_b))
      (rat_le term_lo (rand (concl subst_b))) in
    if t = 0 then
      let sum0_eq = CONV_RULE (RAND_CONV (REWRITE_CONV[]))
        (SPEC `0` (INST [f_tm, `f:num->real`] (CONJUNCT1 SUM_CLAUSES_NUMSEG))) in
      (div_num fl sc, term_lo,
       EQ_MP (AP_TERM (mk_comb (`(<=):real->real->bool`, term_lo)) (SYM sum0_eq)) term_le)
    else
      let (acc_q, acc_tm, acc_th) = go (t - 1) in
      let (fl_s, sc_s) = rat_floor_dyadic (add_num acc_q (div_num fl sc)) bits in
      let sum_lo = mk_rfrac fl_s sc_s in
      let add_le0 = rat_le sum_lo (mk_comb (mk_comb (`(+):real->real->real`, acc_tm), term_lo)) in
      let add_le1 = MATCH_MP REAL_LE_ADD2 (CONJ acc_th term_le) in
      let p_tm = mk_small_numeral (t - 1) in
      let suc_th = SYM (NUM_SUC_CONV (mk_comb (`SUC`, p_tm))) in
      let sum_step =
        TRANS (AP_THM (AP_TERM `sum:(num->bool)->(num->real)->real`
                 (AP_TERM `((..):num->num->num->bool) 0` suc_th)) f_tm)
              (CONV_RULE (RAND_CONV (REWRITE_CONV[LE_0; NUM_SUC_CONV (mk_comb (`SUC`, p_tm))]))
                 (SPECL [`0`; p_tm] (INST [f_tm, `f:num->real`] (CONJUNCT2 SUM_CLAUSES_NUMSEG)))) in
      (div_num fl_s sc_s, sum_lo,
       MATCH_MP REAL_LE_TRANS (CONJ add_le0
         (EQ_MP (AP_TERM (mk_comb (`(<=):real->real->bool`,
           mk_comb (mk_comb (`(+):real->real->real`, acc_tm), term_lo))) (SYM sum_step)) add_le1)))
  in
  go k_int;;

let rec fact_num n = if n <= 1 then Num.num_of_int 1 else mult_num (Num.num_of_int n) (fact_num (n - 1));;

let POW_SQ_LB = prove
 (`!x y lo e. &0 <= y /\ y <= x pow e /\ lo <= y * y ==> lo <= x pow (e + e)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_POW_ADD] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `y * y:real` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[]);;

let prove_pow_lb_fast x_tm x_q e_int bits =
  let xpos = rat_le `&0` x_tm in
  let rec go e =
    if e = 0 then
      (Num.num_of_int 1, `&1`, prove (mk_comb (`(<=) (&1)`, mk_comb (mk_comb (`(pow):real->num->real`, x_tm), `0`)),
        REWRITE_TAC[real_pow; REAL_LE_REFL]))
    else if e mod 2 = 0 then
      let h = e / 2 in
      let (q1, tm1, th1) = go h in
      let (fl, sc) = rat_floor_dyadic (mult_num q1 q1) bits in
      let lo_tm = mk_rfrac fl sc in
      let step = MATCH_MP POW_SQ_LB (end_itlist CONJ
        [rat_le `&0` tm1; th1; rat_le lo_tm (mk_comb (mk_comb (`( * ):real->real->real`, tm1), tm1))]) in
      let add_eq = NUM_REDUCE_CONV (mk_comb (mk_comb (`(+):num->num->num`, mk_small_numeral h), mk_small_numeral h)) in
      (div_num fl sc, lo_tm,
       EQ_MP (AP_TERM (mk_comb (`(<=):real->real->bool`, lo_tm))
         (AP_TERM (mk_comb (`(pow):real->num->real`, x_tm)) add_eq)) step)
    else
      let (q1, tm1, th1) = go (e - 1) in
      let (fl, sc) = rat_floor_dyadic (mult_num x_q q1) bits in
      let lo_tm = mk_rfrac fl sc in
      let step = MATCH_MP POW_STEP_LB (end_itlist CONJ
        [rat_le `&0` tm1; th1; xpos; rat_le lo_tm (mk_comb (mk_comb (`( * ):real->real->real`, x_tm), tm1))]) in
      let suc_th = SYM (NUM_SUC_CONV (mk_comb (`SUC`, mk_small_numeral (e - 1)))) in
      (div_num fl sc, lo_tm,
       EQ_MP (AP_TERM (mk_comb (`(<=):real->real->bool`, lo_tm))
         (AP_TERM (mk_comb (`(pow):real->num->real`, x_tm)) (SYM suc_th))) step)
  in
  go e_int;;

let prove_single_term_ub h_int k_int a_int qs_num rex_int r_int scale_bits =
  let h_tm = mk_small_numeral h_int and k_tm = mk_small_numeral k_int in
  let a_tm = mk_small_numeral a_int and qs_tm = mk_numeral qs_num in
  let rex_tm = mk_small_numeral rex_int in
  let r_tm = mk_small_numeral r_int in
  let d_num = power_num (Num.num_of_int 2) (Num.num_of_int h_int) in
  let t_num = power_num (Num.num_of_int 2) (Num.num_of_int a_int) in
  let bits = 40 in
  (* Factor 1 *)
  let fact_eq = NUM_FACT_CONV (mk_comb (`FACT`, r_tm)) in
  let exp_eq = NUM_EXP_CONV (mk_comb (mk_comb (`(EXP):num->num->num`, `2`), h_tm)) in
  let f1_tm = mk_comb (mk_comb (`(/):real->real->real`,
    mk_comb (mk_comb (`(pow):real->num->real`, mk_comb (`real_of_num`, qs_tm)), r_tm)),
    mk_comb (mk_comb (`( * ):real->real->real`, mk_comb (`real_of_num`, mk_comb (`FACT`, r_tm))),
      mk_comb (mk_comb (`(pow):real->num->real`,
        mk_comb (`real_of_num`, mk_comb (mk_comb (`(EXP):num->num->num`, `2`), h_tm))), r_tm))) in
  let f1_red_eq = REWRITE_CONV [fact_eq; exp_eq] f1_tm in
  let f1_red = rand (concl f1_red_eq) in
  let f1_q = div_num (power_num qs_num (Num.num_of_int r_int))
    (mult_num (fact_num r_int) (power_num d_num (Num.num_of_int r_int))) in
  let (f1_cl, f1_sc) = rat_ceil_sig f1_q bits in
  let f1_hi_tm = mk_rfrac f1_cl f1_sc in
  let f1_le = EQ_MP (AP_THM (AP_TERM `(<=):real->real->bool` (SYM f1_red_eq)) f1_hi_tm) (rat_le f1_red f1_hi_tm) in
  let f1_pos = EQ_MP (AP_TERM `(<=) (&0)` (SYM f1_red_eq)) (rat_le `&0` f1_red) in
  (* Factor 3 *)
  let expa_eq = NUM_EXP_CONV (mk_comb (mk_comb (`(EXP):num->num->num`, `2`), a_tm)) in
  let (f3_q, f3_hi_tm, f3_le, f3_pos) =
    if r_int <= rex_int then
      let base_q = sub_num (Num.num_of_int 1) (div_num (Num.num_of_int 1) t_num) in
      let base_tm = mk_comb (mk_comb (`(-):real->real->real`, `&1`),
        mk_comb (`inv`, mk_comb (`real_of_num`, mk_comb (mk_comb (`(EXP):num->num->num`, `2`), a_tm)))) in
      let base_red = REWRITE_CONV [expa_eq] base_tm in
      let base_eq = TRANS base_red (rat_eq (rand (concl base_red))
        (mk_rfrac (sub_num t_num (Num.num_of_int 1)) t_num)) in
      let (lb_q, lb_tm, lb_th0) = prove_pow_lb (rand (concl base_eq)) base_q r_int bits in
      let lb_th = EQ_MP (AP_TERM (mk_comb (`(<=):real->real->bool`, lb_tm))
        (AP_THM (AP_TERM `(pow):real->num->real` (SYM base_eq)) r_tm)) lb_th0 in
      let (o1_cl, o1_sc) = rat_ceil_dyadic (sub_num (Num.num_of_int 1) lb_q) bits in
      let occ1_hi_tm = mk_rfrac o1_cl o1_sc in
      let occ1_le = MATCH_MP (REAL_ARITH `!a b c. a <= b /\ &1 - a <= c ==> &1 - b <= c`)
        (CONJ lb_th (rat_le (mk_comb (mk_comb (`(-):real->real->real`, `&1`), lb_tm)) occ1_hi_tm)) in
      let occ1_pos = MATCH_MP (REAL_ARITH `!x. x <= &1 ==> &0 <= &1 - x`)
        (prove (mk_comb (mk_comb (`(<=):real->real->bool`,
          mk_comb (mk_comb (`(pow):real->num->real`, base_tm), r_tm)), `&1`),
          REWRITE_TAC[expa_eq] THEN MATCH_MP_TAC REAL_POW_1_LE THEN CONV_TAC REAL_RAT_REDUCE_CONV)) in
      let occ_le_pow = SPEC k_tm (MATCH_MP REAL_POW_LE2 (CONJ occ1_pos occ1_le)) in
      let (occ_hi_q, occ_hi_tm, pow_ub_th) = prove_pow_ub occ1_hi_tm (div_num o1_cl o1_sc) k_int bits in
      let occ_le = MATCH_MP REAL_LE_TRANS (CONJ occ_le_pow pow_ub_th) in
      let occ_tm = list_mk_comb (`FORS_OCC`, [k_tm; a_tm; r_tm]) in
      (occ_hi_q, occ_hi_tm,
       EQ_MP (AP_THM (AP_TERM `(<=):real->real->bool` (SYM (REWRITE_CONV [FORS_OCC] occ_tm))) occ_hi_tm) occ_le,
       CONJUNCT1 (SPECL [k_tm; a_tm; r_tm] FORS_OCC_BOUNDS))
    else
      let lin_q = div_num (Num.num_of_int r_int) t_num in
      let lin_tm = mk_comb (mk_comb (`(/):real->real->real`, mk_comb (`real_of_num`, r_tm)),
        mk_comb (`real_of_num`, mk_comb (mk_comb (`(EXP):num->num->num`, `2`), a_tm))) in
      let lin_red = REWRITE_CONV [expa_eq] lin_tm in
      let lin_eq = TRANS lin_red (rat_eq (rand (concl lin_red)) (mk_rfrac (Num.num_of_int r_int) t_num)) in
      let (lin_hi_q, lin_hi_tm, pow_ub0) = prove_pow_ub (rand (concl lin_eq)) lin_q k_int bits in
      (lin_hi_q, lin_hi_tm,
       EQ_MP (AP_THM (AP_TERM `(<=):real->real->bool`
         (AP_THM (AP_TERM `(pow):real->num->real` (SYM lin_eq)) k_tm)) lin_hi_tm) pow_ub0,
       prove (mk_comb (`(<=) (&0)`, mk_comb (mk_comb (`(pow):real->num->real`, lin_tm), k_tm)),
         REWRITE_TAC[expa_eq] THEN MATCH_MP_TAC REAL_POW_LE THEN CONV_TAC REAL_RAT_REDUCE_CONV)) in
  (* Combine f1 and f3 *)
  let f13_le = MATCH_MP REAL_LE_MUL2 (end_itlist CONJ [f1_pos; f1_le; f3_pos; f3_le]) in
  let tot_q = mult_num (div_num f1_cl f1_sc) f3_q in
  let (tot_cl, tot_sc) = rat_ceil_fixed tot_q scale_bits in
  let tot_hi_tm = mk_rfrac tot_cl tot_sc in
  let combined_le = MATCH_MP REAL_LE_TRANS (CONJ f13_le
    (rat_le (mk_comb (mk_comb (`( * ):real->real->real`, f1_hi_tm), f3_hi_tm)) tot_hi_tm)) in
  let c_th = NUM_REDUCE_CONV (mk_comb (mk_comb (`(<=):num->num->bool`, r_tm), rex_tm)) in
  let term_tm = list_mk_comb (`FORS_TERM_UB`, [h_tm; k_tm; a_tm; qs_tm; rex_tm; r_tm]) in
  let cond_eq = (ONCE_REWRITE_CONV [FORS_TERM_UB] THENC REWRITE_CONV [c_th]) term_tm in
  (tot_cl, tot_sc, tot_hi_tm,
   EQ_MP (AP_THM (AP_TERM `(<=):real->real->bool` (SYM cond_eq)) tot_hi_tm) combined_le);;

let prove_fors_cert tm h_int k_int a_int qs_tm qs_num rex_int rmax_int kser_int s_int =
  let h_tm = mk_small_numeral h_int and k_tm = mk_small_numeral k_int in
  let a_tm = mk_small_numeral a_int and rex_tm = mk_small_numeral rex_int in
  let rmax_tm = mk_small_numeral rmax_int and kser_tm = mk_small_numeral kser_int in
  let s_tm = mk_small_numeral s_int in
  let ub_th = SPECL [h_tm; k_tm; a_tm; qs_tm; rex_tm; rmax_tm; kser_tm; s_tm]
    FORS_EXACT_EXPECTATION_LE_UPPER_BOUND in
  let le_th = MP ub_th (prove (lhand (concl ub_th), CONV_TAC NUM_REDUCE_CONV)) in
  let scale_bits = 220 in
  let scale_num = power_num (Num.num_of_int 2) (Num.num_of_int scale_bits) in
  let f_term = list_mk_comb (`FORS_TERM_UB`, [h_tm; k_tm; a_tm; qs_tm; rex_tm]) in
  let qs_eq = EQT_ELIM (NUM_REDUCE_CONV (mk_eq (qs_tm, mk_numeral qs_num))) in
  (* 1. Common prefactor inv(sum(0..K) ... pow S) computed ONCE *)
  let d_num = power_num (Num.num_of_int 2) (Num.num_of_int h_int) in
  let m0_num = quo_num (sub_num qs_num (Num.num_of_int rmax_int)) (Num.num_of_int s_int) in
  let (dsum_q, dsum_lo_tm, dsum_lb) = prove_denom_sum_lb m0_num d_num kser_int 48 in
  let dsum_lo_pos = rat_lt `&0` dsum_lo_tm in
  let pow_mono = SPEC s_tm (MATCH_MP REAL_POW_LE2 (CONJ (MATCH_MP REAL_LT_IMP_LE dsum_lo_pos) dsum_lb)) in
  let (pow_q, pow_lo_tm, pow_lb0) = prove_pow_lb_fast dsum_lo_tm dsum_q s_int 48 in
  let pow_lb = MATCH_MP REAL_LE_TRANS (CONJ pow_lb0 pow_mono) in
  let pow_lo_pos = rat_lt `&0` pow_lo_tm in
  let (inv_cl, inv_sc) = rat_ceil_sig (div_num (Num.num_of_int 1) pow_q) 48 in
  let inv_hi_tm = mk_rfrac inv_cl inv_sc in
  let inv_le_raw = MATCH_MP REAL_LE_TRANS (CONJ
    (MATCH_MP REAL_LE_INV2 (CONJ pow_lo_pos pow_lb))
    (rat_le (mk_comb (`inv`, pow_lo_tm)) inv_hi_tm)) in
  let m0_expr = mk_comb (mk_comb (`(DIV):num->num->num`,
    mk_comb (mk_comb (`(-):num->num->num`, qs_tm), rmax_tm)), s_tm) in
  let m0_eq = NUM_REDUCE_CONV m0_expr in
  let exp_eq = NUM_EXP_CONV (mk_comb (mk_comb (`(EXP):num->num->num`, `2`), h_tm)) in
  let inv_tm = mk_comb (`inv`, mk_comb (mk_comb (`(pow):real->num->real`,
    mk_comb (mk_comb (`sum:(num->bool)->(num->real)->real`,
      mk_comb (mk_comb (`(..):num->num->num->bool`, `0`), kser_tm)),
      mk_abs (`t:num`, mk_comb (mk_comb (`( * ):real->real->real`,
        mk_comb (`real_of_num`, mk_comb (`binom`, mk_pair (m0_expr, `t:num`)))),
        mk_comb (mk_comb (`(pow):real->num->real`,
          mk_comb (`inv`, mk_comb (`real_of_num`, mk_comb (mk_comb (`(EXP):num->num->num`, `2`), h_tm)))), `t:num`))))), s_tm)) in
  let inv_eq = REWRITE_CONV [m0_eq; exp_eq] inv_tm in
  let inv_le = EQ_MP (AP_THM (AP_TERM `(<=):real->real->bool` (SYM inv_eq)) inv_hi_tm) inv_le_raw in
  let inv_pos = EQ_MP (AP_TERM `(<=) (&0)` (SYM inv_eq))
    (MATCH_MP REAL_LE_INV (MATCH_MP REAL_LE_TRANS (CONJ (MATCH_MP REAL_LT_IMP_LE pow_lo_pos) pow_lb))) in
  (* 2. Sum body r = 1..R-1 *)
  let rec sum_to r =
    let (u_num, _, u_tm, u_le0) =
      prove_single_term_ub h_int k_int a_int qs_num rex_int r scale_bits in
    let u_le = EQ_MP (AP_THM (AP_TERM `(<=):real->real->bool`
      (REWRITE_CONV [SYM qs_eq] (lhand (concl u_le0)))) u_tm) u_le0 in
    if r = 1 then
      let s1_eq = REWRITE_CONV [SUM_SING_NUMSEG]
        (mk_comb (mk_comb (`sum:(num->bool)->(num->real)->real`, `1..1`), f_term)) in
      (u_num, u_tm, EQ_MP (AP_THM (AP_TERM `(<=):real->real->bool` (SYM s1_eq)) u_tm) u_le)
    else
      let (acc_num, acc_tm, acc_le) = sum_to (r - 1) in
      let next_num = add_num acc_num u_num in
      let next_tm = mk_rfrac next_num scale_num in
      let add_eq = rat_le (mk_comb (mk_comb (`(+):real->real->real`, acc_tm), u_tm)) next_tm in
      let add_le = MATCH_MP REAL_LE_ADD2 (CONJ acc_le u_le) in
      let p_tm = mk_small_numeral (r - 1) in
      let suc_th = SYM (NUM_SUC_CONV (mk_comb (`SUC`, p_tm))) in
      let le_1_r = EQT_ELIM (NUM_REDUCE_CONV (mk_comb (`(<=) 1`, mk_comb (`SUC`, p_tm)))) in
      let sum_step =
        TRANS (AP_THM (AP_TERM `sum:(num->bool)->(num->real)->real`
                 (AP_TERM `((..):num->num->num->bool) 1` suc_th)) f_term)
              (CONV_RULE (RAND_CONV (REWRITE_CONV[le_1_r; NUM_SUC_CONV (mk_comb (`SUC`, p_tm))]))
                 (SPECL [`1`; p_tm] (INST [f_term, `f:num->real`] (CONJUNCT2 SUM_CLAUSES_NUMSEG)))) in
      (next_num, next_tm, MATCH_MP REAL_LE_TRANS (CONJ
        (EQ_MP (AP_THM (AP_TERM `(<=):real->real->bool` (SYM sum_step))
          (mk_comb (mk_comb (`(+):real->real->real`, acc_tm), u_tm))) add_le) add_eq))
  in
  let (body_num, body_tm, body_le0) = sum_to (rmax_int - 1) in
  let rsub_eq = SYM (EQT_ELIM (NUM_REDUCE_CONV
    (mk_eq (mk_comb (mk_comb (`(-):num->num->num`, rmax_tm), `1`), mk_small_numeral (rmax_int - 1))))) in
  let body_le = EQ_MP (AP_THM (AP_TERM `(<=):real->real->bool`
    (AP_THM (AP_TERM `sum:(num->bool)->(num->real)->real`
      (AP_TERM `((..):num->num->num->bool) 1` rsub_eq)) f_term)) body_tm) body_le0 in
  let body_pos = prove
    (mk_comb (`(<=) (&0)`, lhand (concl body_le)),
     MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN REPEAT STRIP_TAC THEN
     REWRITE_TAC[FORS_TERM_UB] THEN MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THENL
      [MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC[REAL_POS];
       MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
       MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC[REAL_POS]];
      COND_CASES_TAC THENL
      [REWRITE_TAC[FORS_OCC_BOUNDS];
       MATCH_MP_TAC REAL_POW_LE THEN MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_POS]]]) in
  (* 3. Tail *)
  let tail_q = div_num
    (div_num (power_num qs_num (Num.num_of_int rmax_int))
      (mult_num (fact_num rmax_int) (power_num d_num (Num.num_of_int rmax_int))))
    (sub_num (Num.num_of_int 1) (div_num qs_num (mult_num (Num.num_of_int (rmax_int + 1)) (sub_num d_num (Num.num_of_int 1))))) in
  let (tail_cl, _) = rat_ceil_fixed tail_q scale_bits in
  let tail_tm = mk_rfrac tail_cl scale_num in
  let tail_tm0 = list_mk_comb (`FORS_TAIL_UB`, [h_tm; qs_tm; rmax_tm]) in
  let tail_def = ONCE_REWRITE_CONV [FORS_TAIL_UB] tail_tm0 in
  let tail_den_eq = NUM_REDUCE_CONV (mk_comb (mk_comb (`( * ):num->num->num`,
    mk_comb (mk_comb (`(+):num->num->num`, rmax_tm), `1`)),
    mk_comb (mk_comb (`(-):num->num->num`, mk_comb (mk_comb (`(EXP):num->num->num`, `2`), h_tm)), `1`))) in
  let tail_red = CONV_RULE (RAND_CONV (REWRITE_CONV [qs_eq; NUM_FACT_CONV (mk_comb (`FACT`, rmax_tm));
    tail_den_eq; exp_eq])) tail_def in
  let tail_le = EQ_MP (AP_THM (AP_TERM `(<=):real->real->bool` (SYM tail_red)) tail_tm)
    (rat_le (rand (concl tail_red)) tail_tm) in
  let tail_pos = EQ_MP (AP_TERM `(<=) (&0)` (SYM tail_red)) (rat_le `&0` (rand (concl tail_red))) in
  (* 4. Multiply invExp * (body + tail) *)
  let sum_le = MATCH_MP REAL_LE_ADD2 (CONJ body_le tail_le) in
  let sum_pos = MATCH_MP REAL_LE_ADD (CONJ body_pos tail_pos) in
  let prod_le = MATCH_MP REAL_LE_MUL2 (end_itlist CONJ [inv_pos; inv_le; sum_pos; sum_le]) in
  let ub_tm0 = list_mk_comb (`FORS_UPPER_BOUND`, [h_tm; k_tm; a_tm; qs_tm; rex_tm; rmax_tm; kser_tm; s_tm]) in
  let ub_def = ONCE_REWRITE_CONV [FORS_UPPER_BOUND] ub_tm0 in
  let hi_prod = mk_comb (mk_comb (`( * ):real->real->real`, inv_hi_tm),
    mk_comb (mk_comb (`(+):real->real->real`, body_tm), tail_tm)) in
  let ub_le = EQ_MP (AP_THM (AP_TERM `(<=):real->real->bool` (SYM ub_def)) hi_prod) prod_le in
  let tgt = rand tm in
  let tgt_red = RAND_CONV (RAND_CONV NUM_REDUCE_CONV) tgt in
  let lt_th = EQ_MP (AP_TERM (mk_comb (`(<):real->real->bool`, hi_prod)) (SYM tgt_red))
    (rat_lt hi_prod (rand (concl tgt_red))) in
  MATCH_MP REAL_LET_TRANS (CONJ (MATCH_MP REAL_LE_TRANS (CONJ le_th ub_le)) lt_th);;

let FORS_SLINCS_128_BINOM_1E9_GT_143P45 =
  prove_fors_cert
    `FORS_EXACT_EXPECTATION 30 16 11 (10 EXP 9) < &7302 / &(10000 * 2 EXP 143)`
    30 16 11 `10 EXP 9` (power_num (Num.num_of_int 10) (Num.num_of_int 9)) 12 48 10 1;;

let FORS_SLINCS_128_BINOM_100X_GT_69P65 =
  prove_fors_cert
    `FORS_EXACT_EXPECTATION 30 16 11 (10 EXP 11) < &6376 / &(10000 * 2 EXP 69)`
    30 16 11 `10 EXP 11` (power_num (Num.num_of_int 10) (Num.num_of_int 11)) 1 225 12 100;;

let FORS_SLINCS_144_BINOM_1E9_GT_159P50 =
  prove_fors_cert
    `FORS_EXACT_EXPECTATION 30 18 11 (10 EXP 9) < &7054 / &(10000 * 2 EXP 159)`
    30 18 11 `10 EXP 9` (power_num (Num.num_of_int 10) (Num.num_of_int 9)) 12 48 10 1;;

let FORS_SLINCS_144_BINOM_100X_GT_78P12 =
  prove_fors_cert
    `FORS_EXACT_EXPECTATION 30 18 11 (10 EXP 11) < &9160 / &(10000 * 2 EXP 78)`
    30 18 11 `10 EXP 11` (power_num (Num.num_of_int 10) (Num.num_of_int 11)) 1 225 12 100;;

let FORS_SLINCS_160_BINOM_1E9_GT_177P48 =
  prove_fors_cert
    `FORS_EXACT_EXPECTATION 30 18 12 (10 EXP 9) < &7167 / &(10000 * 2 EXP 177)`
    30 18 12 `10 EXP 9` (power_num (Num.num_of_int 10) (Num.num_of_int 9)) 12 48 10 1;;

let FORS_SLINCS_160_BINOM_100X_GT_96P06 =
  prove_fors_cert
    `FORS_EXACT_EXPECTATION 30 18 12 (10 EXP 11) < &9587 / &(10000 * 2 EXP 96)`
    30 18 12 `10 EXP 11` (power_num (Num.num_of_int 10) (Num.num_of_int 11)) 1 225 12 100;;

let PK_SEED_MU_SEPARATION_AND_SETUP_1E15 = prove
 (`(10 EXP 15) EXP 2 * 2 EXP 157 < 2 EXP 257 /\
   (10 EXP 15) EXP 3 * 2 EXP 365 < 6 * 2 EXP 512 /\
   2 EXP 129 < (10 EXP 15) EXP 2 * 2 EXP 30 /\
   10 EXP 15 * 88283280130048 * 2 EXP 31 < 2 EXP 128 /\
   10 EXP 15 * 119165535059968 * 2 EXP 47 < 2 EXP 144 /\
   10 EXP 15 * 237965610532864 * 2 EXP 62 < 2 EXP 160`,
  CONV_TAC NUM_REDUCE_CONV);;

let fors_exact_theorems = [
  ("BINOM_STEP_EQ", BINOM_STEP_EQ);
  ("BINOM_MUL_FACT_LE_POW", BINOM_MUL_FACT_LE_POW);
  ("REAL_BINOM_LE_POW_OVER_FACT", REAL_BINOM_LE_POW_OVER_FACT);
  ("REAL_BERNOULLI_ONE_MINUS", REAL_BERNOULLI_ONE_MINUS);
  ("REAL_FORS_OCC_LE_LINEAR", REAL_FORS_OCC_LE_LINEAR);
  ("REAL_ONE_MINUS_INV_LE_INV_ONE_PLUS", REAL_ONE_MINUS_INV_LE_INV_ONE_PLUS);
  ("REAL_BINOM_PARTIAL_LE_ONE_PLUS_POW", REAL_BINOM_PARTIAL_LE_ONE_PLUS_POW);
  ("REAL_BINOM_PROB_PARTIAL_UB", REAL_BINOM_PROB_PARTIAL_UB);
  ("REAL_BINOM_PROB_CHUNK_UB", REAL_BINOM_PROB_CHUNK_UB);
  ("BINOM_TAIL_STEP_RATIO", BINOM_TAIL_STEP_RATIO);
  ("GEOM_TAIL_SUM_REAL", GEOM_TAIL_SUM_REAL);
  ("FORS_OCC_BOUNDS", FORS_OCC_BOUNDS);
  ("FORS_EXACT_EXPECTATION_LE_UPPER_BOUND", FORS_EXACT_EXPECTATION_LE_UPPER_BOUND);
  ("FORS_SLINCS_128_BINOM_1E9_GT_143P45", FORS_SLINCS_128_BINOM_1E9_GT_143P45);
  ("FORS_SLINCS_128_BINOM_100X_GT_69P65", FORS_SLINCS_128_BINOM_100X_GT_69P65);
  ("FORS_SLINCS_144_BINOM_1E9_GT_159P50", FORS_SLINCS_144_BINOM_1E9_GT_159P50);
  ("FORS_SLINCS_144_BINOM_100X_GT_78P12", FORS_SLINCS_144_BINOM_100X_GT_78P12);
  ("FORS_SLINCS_160_BINOM_1E9_GT_177P48", FORS_SLINCS_160_BINOM_1E9_GT_177P48);
  ("FORS_SLINCS_160_BINOM_100X_GT_96P06", FORS_SLINCS_160_BINOM_100X_GT_96P06);
  ("PK_SEED_MU_SEPARATION_AND_SETUP_1E15", PK_SEED_MU_SEPARATION_AND_SETUP_1E15)
];;

let () =
  let axs = axioms () in
  Printf.printf "HOL Light %s (OCaml %s) — slincs_v2_fors.ml active axioms (%d):\n"
    hol_version Sys.ocaml_version (List.length axs);
  if List.length axs <> 3 then failwith "UNEXPECTED CUSTOM AXIOMS!";
  List.iter (fun (name, th) ->
    if hyp th <> [] then failwith ("UNDISCHARGED HYPOTHESIS in " ^ name);
    Printf.printf "[HOL LIGHT VERIFIED] %s (hyp=0)\n" name
  ) fors_exact_theorems;
  Printf.printf "FORS EXACT HOL LIGHT AUDIT PASSED: %d theorems, %d standard axioms only.\n%!"
    (List.length fors_exact_theorems) (List.length axs);;
