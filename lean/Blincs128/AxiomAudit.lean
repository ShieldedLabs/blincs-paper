import Blincs128

/-!
# Automated Axiom Audit

Prints the exact axioms used by every headline theorem in `Blincs128`.
Every theorem must depend ONLY on Lean's standard axioms (`propext`,
`Classical.choice`, `Quot.sound`) — zero `sorryAx`, zero custom axioms.
-/

#print axioms Blincs128.sigBytes_eq
#print axioms Blincs128.packDom_disjoint
#print axioms Blincs128.raw_chunk_disjoint_from_structured
#print axioms Blincs128.t_WOTS_CHAIN_inj
#print axioms Blincs128.t_HT_NODE_inj
#print axioms Blincs128.wotsC_antichain
#print axioms Blincs128.wotsC_requires_inversion
#print axioms Blincs128.slice72_card_exact
#print axioms Blincs128.merkle_same_root_imp_eq_or_coll
#print axioms Blincs128.wots_layer_cut
#print axioms Blincs128.fors_forest_cut
#print axioms Blincs128.hypertree_3layer_cut
#print axioms Blincs128.theorem1_euf_cma
#print axioms Blincs128.prop1_1_hybrid_telescope
#print axioms Blincs128.prop1_3_itsr_decomposition
#print axioms Blincs128.theorem2_qc64_1MiB
#print axioms Blincs128.theorem2_qc126_1MiB
#print axioms Blincs128.corollary4_U40_qc64_1MiB
#print axioms Blincs128.theorem5_U1_Q40_1MiB
#print axioms Blincs128.theorem5_U1_Q60_64B
#print axioms Blincs128.theorem5_U40_Q40_64B
#print axioms Blincs128.suf_cma_diff_partition
#print axioms Blincs128.suf_cma_advantage_bound
#print axioms Blincs128.buff_mbs_cut
#print axioms Blincs128.buff_deo_cut
#print axioms Blincs128.fors_bernoulli_nat
#print axioms Blincs128.fors_0x63_load_bounds
#print axioms Blincs128.forsExactPr_le_forsBernPr
#print axioms Blincs128.fors_A1_1e9_le_A1_ub
#print axioms Blincs128.fors_A1_2e9_lt_inv2p135
#print axioms Blincs128.fors_A1_1e10_lt_inv2p116
#print axioms Blincs128.PosFrac.le_ceilPow2
#print axioms Blincs128.fors_AU40_1e9_le_AU40_ub
#print axioms Blincs128.VerifyRef.verify0x63_rejects_bad_vk_len
#print axioms Blincs128.VerifyRef.verify0x63_rejects_bad_sig_len
#print axioms Blincs128.VerifyRef.verify0x63_rejects_noncanonical_ctrW
#print axioms Blincs128.eo_ledger_qc0
#print axioms Blincs128.eo_ledger_qc40
#print axioms Blincs128.theoremC1_U40_Q40_64B
#print axioms Blincs128.theoremD3_AIQROM_S40
#print axioms Blincs128.theoremD3_AIQROM_S60
#print axioms Blincs128.fors_A1e15_1e9_le_A1e15_ub
#print axioms Blincs128.corollary4_U1e15_qc64_1MiB
#print axioms Blincs128.corollary4_U1e15_qc120_1MiB
#print axioms Blincs128.theorem5_U1e15_Q40_64B
#print axioms Blincs128.theorem5_U1e15_Q60_64B
#print axioms Blincs128.theoremC1_U1e15_Q40_64B
#print axioms Blincs128.theorem2_qc64_1MiB_closed
#print axioms Blincs128.tweakedMerkle_vs_honestTree
#print axioms Blincs128.wotsC_exists_pos_digit
#print axioms Blincs128.blincs0x63_forgery_forces_blake3_break_or_itsr
#print axioms Blincs128.exactBinom_le_series_ub
#print axioms Blincs128.fors_binom_A1_1e9_le_A1_ub
#print axioms Blincs128.theorem2_qc64_1MiB_binom_closed
