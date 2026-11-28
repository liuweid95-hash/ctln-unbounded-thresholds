import CTLN

/-!
Axiom audit for all main theorems in `ctln-unbounded-thresholds` (Stage 1).
Run via: `lake env lean scripts/check_axioms.lean`
-/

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
