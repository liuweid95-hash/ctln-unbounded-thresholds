import CTLN

/-!
Axiom audit for all main theorems in `ctln-unbounded-thresholds`
(Stage 1 + Stage 2 / Paper 3 core modules and W1–W8 global nondegeneracy).
Run via: `lake env lean scripts/check_axioms.lean`
-/

-- Stage 1: Core CTLN definitions, rational LDL^T Lyapunov criterion, and Quotient reduction
#print axioms CTLN.legalParams_iff_ratio_gt_one
#print axioms CTLN.positiveStable_charpoly_roots
#print axioms CTLN.positiveStable_det_ne_zero
#print axioms CTLN.positiveStable_unique_fixedPoint
#print axioms CTLN.positiveStable_of_lyapunov_ldlt
#print axioms CTLN.positiveStable_of_checkLyapunovCert
#print axioms CTLN.fullSupportNondegenerate_of_pos_stable
#print axioms CTLN.certifiedInverse_spec

#print axioms CTLN.blowup_charpoly_rat
#print axioms CTLN.blowup_charpoly_complex
#print axioms CTLN.ctlnMatrix_blowup_transverse
#print axioms CTLN.transverse_finrank
#print axioms CTLN.blowup_eigenvalue_dichotomy
#print axioms CTLN.blowup_positiveStable_iff
#print axioms CTLN.blowup_fullSupportPositive_iff
#print axioms CTLN.blowup_fixedPoint_clusterConstant
#print axioms CTLN.blowup_witness_of_quotient
#print axioms CTLN.blowup_isNondegenerate_of_check

#print axioms CTLN.Witness.W1_n6_q1166.global_nondegenerate
#print axioms CTLN.Witness.W1_n6_q1166.certified_blowup
#print axioms CTLN.Witness.W1_n6_q1166.exists_counterexample
#print axioms CTLN.Witness.W2_n8_plastic_q132.global_nondegenerate
#print axioms CTLN.Witness.W2_n8_plastic_q132.certified_blowup
#print axioms CTLN.Witness.W2_n8_plastic_q132.exists_counterexample
#print axioms CTLN.Witness.W3_k2_n32_q200.certified_blowup
#print axioms CTLN.Witness.W3_k2_n32_q200.exists_counterexample
#print axioms CTLN.Witness.W4_k2_n107_q260.certified_blowup
#print axioms CTLN.Witness.W4_k2_n107_q260.exists_counterexample
#print axioms CTLN.Witness.W5_k3_q450.certified_blowup
#print axioms CTLN.Witness.W5_k3_q450.exists_counterexample
#print axioms CTLN.Witness.W6_k4_q650.certified_blowup
#print axioms CTLN.Witness.W6_k4_q650.exists_counterexample
#print axioms CTLN.all_six_witnesses_certified

-- Stage 2 / Paper 3: Fixed-q Nondegeneracy, OpennessBridge, W7–W8, and 4 General Core Modules
#print axioms CTLN.fixed_q_nondegenerate_finite_exceptions
#print axioms CTLN.exists_eps_nondegenerate_in_Ioo
#print axioms CTLN.positiveStable_of_lyapunov_perturbation
#print axioms CTLN.exists_globally_nondegenerate_blowup_of_lyapunov
#print axioms CTLN.all_six_witnesses_globally_nondegenerate
#print axioms CTLN.Witness.W7_k3_n407_q400.exists_globally_nondegenerate_counterexample
#print axioms CTLN.Witness.W8_k4_n5886_q600.exists_globally_nondegenerate_counterexample

#print axioms CTLN.logCothHalf_riemann_sum_le
#print axioms CTLN.wilkinsonCond_le_subexp
#print axioms CTLN.ivt_tight_root_bracketing
#print axioms CTLN.perturbed_poly_eq_prod_roots
#print axioms CTLN.perturbed_freq_hasUniformSpacing

#print axioms CTLN.real_part_sum_le
#print axioms CTLN.cascadeFactorPoly_hurwitz
#print axioms CTLN.cascadeFactorPoly_root_real_part_bound
#print axioms CTLN.cascadeFactorPoly_vertical_line_lower_bound

#print axioms CTLN.smMatrix_inv_eq
#print axioms CTLN.shermanMorrison_exact_cancellation
#print axioms CTLN.reducedCloneMatrix_charpoly_eq
#print axioms CTLN.det_sub_effectivePerturbedMatrix

#print axioms CTLN.affineALevel_bounds
#print axioms CTLN.affineBLevel_bounds
#print axioms CTLN.bottomX_bounds
#print axioms CTLN.cascadeSolution_solves_core_system
#print axioms CTLN.cascadeSolution_strictly_positive
