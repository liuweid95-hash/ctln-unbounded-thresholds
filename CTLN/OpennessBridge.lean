import CTLN.Defs
import CTLN.Quotient
import CTLN.Nondegeneracy
import CTLN.Witnesses
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.Basic

/-!
# Stage 2, Milestone 2: Fixed-q Openness Bridge & Global Nondegeneracy Upgrade for `W1`–`W6`

This module formalizes the **Fixed-q Openness & Global Nondegeneracy Bridge** using purely
elementary real/rational algebra and real continuity (zero complex analysis, zero eigenvalue
continuity, zero compactness):

1. **Fixed-`P` Lyapunov Quadratic-Form Perturbation (`positiveStable_of_lyapunov_perturbation`)**:
   Given an exact rational `LDLᵀ` Lyapunov certificate `(P, LP, LQ, dP, dQ)` for `M₀`, the unit
   upper triangular matrix `LQᵀ` is explicitly invertible over `ℚ`. Cauchy–Schwarz yields an
   explicit coercivity constant `α > 0` with `Re(v* Q₀ v) ≥ α ∑_i normSq(v_i)` for all `v : Fin m → ℂ`,
   while entrywise perturbations `|M i j - M₀ i j| ≤ η` perturb `Re(v* (P M + Mᵀ P) v)` by at
   most `η * B * ∑_i normSq(v_i)`. For `η * B < α`, `Re(v* (P M + Mᵀ P) v) > 0` for all `v ≠ 0`,
   giving `PositiveStable M` by the same Rayleigh-quotient argument as `positiveStable_of_lyapunov_ldlt`.
2. **Real Continuity of `quotientMatrix`, `det`, and `cramer`**:
   Along `ε ↦ quotientMatrix N₀ w ε (q * ε / (1 - ε))`, entries, determinant, and Cramer fixed-point
   coordinates are continuous at any `ε₀ ∈ (0, 1)`. Hence there exists a nonempty rational open
   interval `(a, b) ⊆ (0, 1)` around `ε₀` on which `LegalParams`, `FullSupportPositive`, and
   `PositiveStable` hold simultaneously.
3. **Global Nondegeneracy Bridge (`exists_globally_nondegenerate_blowup_of_lyapunov`)**:
   Combining `(a, b)` with Lemma 2.1 (`exists_eps_nondegenerate_in_Ioo`) and Lemma 2.2
   (`blowup_witness_of_quotient`) yields a rational `ε ∈ (a, b)` where the full `blowupSize w`-neuron
   blow-up CTLN has exact ratio `q`, legal parameters, full-support positivity, positive-stability,
   and **global** `IsNondegenerate`.
4. **Headline Upgrade (`all_six_witnesses_globally_nondegenerate`)**:
   Upgrades `W3`, `W4`, `W5`, `W6` alongside `W1`, `W2` so all six finite witnesses
   (`n = 6, 8, 32, 107, 100339, 10069305`) are 100% Lean-certified with global `IsNondegenerate`.
-/

namespace CTLN

open Matrix BigOperators

/-! ### Part 1: Extracting Rational `LDLᵀ` Factors from `checkLyapunovCert` -/

private lemma foldl_add_eq_sum' {α : Type*} (l : List α) (f : α → ℚ) (init : ℚ) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    ring

private lemma foldl_finRange_eq_sum' {m : ℕ} (f : Fin m → ℚ) :
    (List.finRange m).foldl (fun acc j => acc + f j) 0 = ∑ j : Fin m, f j := by
  rw [foldl_add_eq_sum', zero_add, ← Fin.sum_univ_def]

/-- Extract the algebraic `LDLᵀ` Lyapunov factorization equations from `checkLyapunovCert = true`. -/
lemma lyapunov_factors_of_checkLyapunovCert {m : ℕ}
    {M P LP LQ : Matrix (Fin m) (Fin m) ℚ} {dP dQ : Fin m → ℚ}
    (h : checkLyapunovCert M P LP LQ dP dQ = true) :
    Pᵀ = P ∧
    IsUnitLowerTriangular LP ∧ (∀ i, 0 < dP i) ∧ P = LP * Matrix.diagonal dP * LPᵀ ∧
    IsUnitLowerTriangular LQ ∧ (∀ i, 0 < dQ i) ∧
      P * M + Mᵀ * P = LQ * Matrix.diagonal dQ * LQᵀ := by
  unfold checkLyapunovCert at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hPsymm_chk, hP_chk⟩, hQ_chk⟩ := h
  have hPsymm : Pᵀ = P := symm_of_checkSymm hPsymm_chk
  obtain ⟨hLP, hdP, hP_eq⟩ := ldlt_of_checkLDLTSymm hPsymm hP_chk
  have hQsymm : (P * M + Mᵀ * P)ᵀ = P * M + Mᵀ * P := by
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hPsymm, add_comm]
  unfold checkLyapunovQ at hQ_chk
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_true_left,
    decide_eq_true_eq] at hQ_chk
  obtain ⟨⟨hLQ_chk, hdQ⟩, hQentry⟩ := hQ_chk
  have hLQ := isUnitLowerTriangular_of_check hLQ_chk
  have hQ_eq : P * M + Mᵀ * P = LQ * Matrix.diagonal dQ * LQᵀ := by
    have hentry_le : ∀ i j : Fin m, j.val ≤ i.val →
        (P * M + Mᵀ * P) i j = (LQ * Matrix.diagonal dQ * LQᵀ) i j := by
      intro i j hji
      have hfold_eq :
          (List.finRange m).foldl (fun acc k => acc + P i k * M k j + M k i * P k j) 0 =
            (P * M + Mᵀ * P) i j := by
        have hstep :
            (List.finRange m).foldl (fun acc k => acc + P i k * M k j + M k i * P k j) 0 =
            (List.finRange m).foldl (fun acc k => acc + (P i k * M k j + M k i * P k j)) 0 := by
          congr 1; funext acc k; ring
        rw [hstep, foldl_finRange_eq_sum', Finset.sum_add_distrib]
        simp [Matrix.mul_apply, Matrix.transpose_apply]
      have hij := hQentry i j
      simp only [hji, ↓reduceIte, decide_eq_true_eq] at hij
      rw [← hfold_eq, hij, ldltEntry_eq hLQ dQ i j]
    ext i j
    by_cases hji : j.val ≤ i.val
    · exact hentry_le i j hji
    · have hij : i.val ≤ j.val := by omega
      have hL : (P * M + Mᵀ * P) i j = (P * M + Mᵀ * P) j i := by
        simpa using congr_fun (congr_fun hQsymm j) i
      have hR : (LQ * Matrix.diagonal dQ * LQᵀ) i j = (LQ * Matrix.diagonal dQ * LQᵀ) j i := by
        simpa using congr_fun (congr_fun (symm_ldlt LQ dQ) j) i
      rw [hL, hentry_le j i hij, ← hR]
  exact ⟨hPsymm, hLP, hdP, hP_eq, hLQ, hdQ, hQ_eq⟩

/-! ### Part 2: Elementary Coercivity & Fixed-`P` Lyapunov Perturbation -/

/-- A unit lower triangular matrix has determinant `1`. -/
private lemma det_eq_one_of_isUnitLowerTriangular {m : ℕ} {L : Matrix (Fin m) (Fin m) ℚ}
    (hL : IsUnitLowerTriangular L) : L.det = 1 := by
  have htri : L.IsLowerTriangular := by
    intro i j hij
    exact hL.upper_zero i j (OrderDual.toDual_lt_toDual.mp hij)
  rw [Matrix.det_of_isLowerTriangular L htri]
  simp [hL.diag_one]

/-- Explicit algebraic coercivity lower bound for any `LDLᵀ` Hermitian form with unit lower
triangular `L` and strictly positive diagonal `d`. -/
private lemma hermitianForm_coercive_of_ldlt {m : ℕ}
    {A L : Matrix (Fin m) (Fin m) ℚ} {d : Fin m → ℚ}
    (hL : IsUnitLowerTriangular L) (hd : ∀ i, 0 < d i)
    (hA : A = L * Matrix.diagonal d * Lᵀ) :
    ∃ α : ℝ, 0 < α ∧
      ∀ v : Fin m → ℂ,
        α * (∑ i : Fin m, Complex.normSq (v i)) ≤
          (dotProduct (star v) ((matToComplex A).mulVec v)).re := by
  -- Invert `Lᵀ` over `ℚ`: `(Lᵀ).det = L.det = 1`.
  have hdetLt : (Lᵀ).det = 1 := by
    rw [Matrix.det_transpose, det_eq_one_of_isUnitLowerTriangular hL]
  have hunitLt : IsUnit (Lᵀ).det := by rw [hdetLt]; exact isUnit_one
  set R : Matrix (Fin m) (Fin m) ℚ := (Lᵀ)⁻¹
  have hRLt : R * Lᵀ = 1 := Matrix.nonsing_inv_mul (Lᵀ) hunitLt
  -- Positive lower bound `d_min` for `d i`.
  have hd_min : ∃ d_min : ℝ, 0 < d_min ∧ ∀ i : Fin m, d_min ≤ (d i : ℝ) := by
    by_cases hm : (Finset.univ : Finset (Fin m)).Nonempty
    · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ (fun i => (d i : ℝ)) hm
      refine ⟨(d i₀ : ℝ), ?_, fun i => hi₀ i (Finset.mem_univ i)⟩
      exact_mod_cast hd i₀
    · refine ⟨1, by norm_num, fun i => absurd ⟨i, Finset.mem_univ i⟩ hm⟩
  obtain ⟨d_min, hd_min_pos, hd_min_le⟩ := hd_min
  -- Frobenius-like upper bound `C_R = 1 + ∑ i, ∑ j, (R i j)^2 > 0`.
  set C_R : ℝ := 1 + ∑ i : Fin m, ∑ j : Fin m, ((R i j : ℝ) ^ 2)
  have hCR_pos : 0 < C_R := by
    have hnn : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, ((R i j : ℝ) ^ 2) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    linarith
  refine ⟨d_min / C_R, div_pos hd_min_pos hCR_pos, ?_⟩
  intro v
  set u : Fin m → ℂ := (matToComplex Lᵀ).mulVec v
  -- Exact real-part identity `Re(v* A v) = ∑ j, d_j * normSq(u_j)`.
  have hre_eq :
      (dotProduct (star v) ((matToComplex A).mulVec v)).re =
        ∑ j : Fin m, (d j : ℝ) * Complex.normSq (u j) := by
    have hform := hermitianForm_of_ldlt hA v
    have hterm : ∀ j : Fin m,
        (d j : ℂ) * (star (u j) * u j) = (((d j : ℝ) * Complex.normSq (u j) : ℝ) : ℂ) := by
      intro j
      have hmul : star (u j) * u j = (Complex.normSq (u j) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj]
      rw [hmul]
      push_cast
      rfl
    have hsum :
        ∑ j : Fin m, (d j : ℂ) * (star (u j) * u j) =
          ((∑ j : Fin m, (d j : ℝ) * Complex.normSq (u j) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun j _ => hterm j
    rw [hform, hsum, Complex.ofReal_re]
  -- Recover `v = (matToComplex R) *ᵥ u`.
  have hv_eq : v = (matToComplex R).mulVec u := by
    calc v = (1 : Matrix (Fin m) (Fin m) ℂ).mulVec v := (Matrix.one_mulVec v).symm
      _ = (matToComplex (R * Lᵀ)).mulVec v := by rw [hRLt, matToComplex_one]
      _ = (matToComplex R * matToComplex Lᵀ).mulVec v := by rw [matToComplex_mul]
      _ = (matToComplex R).mulVec u := (Matrix.mulVec_mulVec v (matToComplex R) (matToComplex Lᵀ)).symm
  -- Entrywise Cauchy–Schwarz: `normSq(v i) ≤ (∑ j, (R i j)^2) * (∑ j, normSq(u j))`.
  have hv_entry : ∀ i : Fin m,
      Complex.normSq (v i) ≤
        (∑ j : Fin m, ((R i j : ℝ) ^ 2)) * (∑ j : Fin m, Complex.normSq (u j)) := by
    intro i
    have hvi : v i = ∑ j : Fin m, ((R i j : ℚ) : ℂ) * u j := by
      have := congr_fun hv_eq i
      simpa [Matrix.mulVec, dotProduct, matToComplex] using this
    have hnorm_le : ‖v i‖ ≤ ∑ j : Fin m, |(R i j : ℝ)| * ‖u j‖ := by
      rw [hvi]
      calc ‖∑ j : Fin m, ((R i j : ℚ) : ℂ) * u j‖
          ≤ ∑ j : Fin m, ‖((R i j : ℚ) : ℂ) * u j‖ := norm_sum_le _ _
        _ = ∑ j : Fin m, |(R i j : ℝ)| * ‖u j‖ := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [norm_mul]
            congr 1
            have hcast : ((R i j : ℚ) : ℂ) = (((R i j : ℝ) : ℂ)) := by norm_cast
            rw [hcast, Complex.norm_real, Real.norm_eq_abs]
    have hsq_le : ‖v i‖ ^ 2 ≤ (∑ j : Fin m, |(R i j : ℝ)| * ‖u j‖) ^ 2 := by
      have hnn : 0 ≤ ‖v i‖ := norm_nonneg _
      nlinarith
    have hcs :
        (∑ j : Fin m, |(R i j : ℝ)| * ‖u j‖) ^ 2 ≤
          (∑ j : Fin m, |(R i j : ℝ)| ^ 2) * (∑ j : Fin m, ‖u j‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => |(R i j : ℝ)|) (fun j => ‖u j‖)
    have hsq_eq : ∀ j : Fin m, |(R i j : ℝ)| ^ 2 = (R i j : ℝ) ^ 2 := fun j => sq_abs _
    have hns_v : Complex.normSq (v i) = ‖v i‖ ^ 2 := Complex.normSq_eq_norm_sq (v i)
    have hns_u : ∀ j : Fin m, Complex.normSq (u j) = ‖u j‖ ^ 2 :=
      fun j => Complex.normSq_eq_norm_sq (u j)
    rw [hns_v]
    simp_rw [hns_u]
    calc ‖v i‖ ^ 2 ≤ (∑ j : Fin m, |(R i j : ℝ)| * ‖u j‖) ^ 2 := hsq_le
      _ ≤ (∑ j : Fin m, |(R i j : ℝ)| ^ 2) * (∑ j : Fin m, ‖u j‖ ^ 2) := hcs
      _ = (∑ j : Fin m, (R i j : ℝ) ^ 2) * (∑ j : Fin m, ‖u j‖ ^ 2) := by simp_rw [hsq_eq]
  -- Sum over `i : Fin m`.
  have hv_sum :
      ∑ i : Fin m, Complex.normSq (v i) ≤ C_R * ∑ j : Fin m, Complex.normSq (u j) := by
    have h1 :
        ∑ i : Fin m, Complex.normSq (v i) ≤
          (∑ i : Fin m, ∑ j : Fin m, (R i j : ℝ) ^ 2) * ∑ j : Fin m, Complex.normSq (u j) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => hv_entry i
    have hu_nn : 0 ≤ ∑ j : Fin m, Complex.normSq (u j) :=
      Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
    have hle : ∑ i : Fin m, ∑ j : Fin m, (R i j : ℝ) ^ 2 ≤ C_R := by
      dsimp [C_R]; linarith
    calc ∑ i : Fin m, Complex.normSq (v i)
        ≤ (∑ i : Fin m, ∑ j : Fin m, (R i j : ℝ) ^ 2) * ∑ j : Fin m, Complex.normSq (u j) := h1
      _ ≤ C_R * ∑ j : Fin m, Complex.normSq (u j) := mul_le_mul_of_nonneg_right hle hu_nn
  -- Combine with `d_min ≤ d j`.
  have hQ_lb :
      d_min * ∑ j : Fin m, Complex.normSq (u j) ≤
        ∑ j : Fin m, (d j : ℝ) * Complex.normSq (u j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (hd_min_le j) (Complex.normSq_nonneg _)
  rw [hre_eq]
  have hdiv_le :
      (d_min / C_R) * ∑ i : Fin m, Complex.normSq (v i) ≤
        d_min * ∑ j : Fin m, Complex.normSq (u j) := by
    have hmul := mul_le_mul_of_nonneg_left hv_sum (le_of_lt (div_pos hd_min_pos hCR_pos))
    calc (d_min / C_R) * ∑ i : Fin m, Complex.normSq (v i)
        ≤ (d_min / C_R) * (C_R * ∑ j : Fin m, Complex.normSq (u j)) := hmul
      _ = d_min * ∑ j : Fin m, Complex.normSq (u j) := by
          field_simp [ne_of_gt hCR_pos]
  exact le_trans hdiv_le hQ_lb

/-- Upper bound on the Hermitian form of any rational matrix `E` whose entries satisfy
`|E i j| ≤ K`. -/
private lemma abs_re_hermitianForm_le {m : ℕ} (E : Matrix (Fin m) (Fin m) ℚ)
    {K : ℝ} (hK : ∀ i j : Fin m, |(E i j : ℝ)| ≤ K) (v : Fin m → ℂ) :
    |(dotProduct (star v) ((matToComplex E).mulVec v)).re| ≤
      (2 * (m : ℝ) * K) * ∑ i : Fin m, Complex.normSq (v i) := by
  by_cases hm0 : m = 0
  · subst hm0; simp [dotProduct]
  have hK_nonneg : 0 ≤ K :=
    le_trans (abs_nonneg _) (hK ⟨0, Nat.pos_of_ne_zero hm0⟩ ⟨0, Nat.pos_of_ne_zero hm0⟩)
  have hexpand :
      dotProduct (star v) ((matToComplex E).mulVec v) =
        ∑ i : Fin m, ∑ j : Fin m, star (v i) * ((E i j : ℚ) : ℂ) * v j := by
    simp only [dotProduct, Matrix.mulVec, matToComplex, Matrix.map_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.star_apply, eq_ratCast]
    ring
  have hre_le : |(dotProduct (star v) ((matToComplex E).mulVec v)).re| ≤
      ‖dotProduct (star v) ((matToComplex E).mulVec v)‖ :=
    Complex.abs_re_le_norm _
  have hnorm_sum :
      ‖∑ i : Fin m, ∑ j : Fin m, star (v i) * ((E i j : ℚ) : ℂ) * v j‖ ≤
        ∑ i : Fin m, ∑ j : Fin m, K * (‖v i‖ * ‖v j‖) := by
    calc ‖∑ i : Fin m, ∑ j : Fin m, star (v i) * ((E i j : ℚ) : ℂ) * v j‖
        ≤ ∑ i : Fin m, ‖∑ j : Fin m, star (v i) * ((E i j : ℚ) : ℂ) * v j‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin m, ∑ j : Fin m, ‖star (v i) * ((E i j : ℚ) : ℂ) * v j‖ :=
          Finset.sum_le_sum fun i _ => norm_sum_le _ _
      _ ≤ ∑ i : Fin m, ∑ j : Fin m, K * (‖v i‖ * ‖v j‖) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul, norm_mul, norm_star]
          have hEcast : ‖((E i j : ℚ) : ℂ)‖ = |(E i j : ℝ)| := by
            have hcast : ((E i j : ℚ) : ℂ) = (((E i j : ℝ) : ℂ)) := by norm_cast
            rw [hcast, Complex.norm_real, Real.norm_eq_abs]
          rw [hEcast]
          have hnn : 0 ≤ ‖v i‖ * ‖v j‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
          calc ‖v i‖ * |(E i j : ℝ)| * ‖v j‖
              = |(E i j : ℝ)| * (‖v i‖ * ‖v j‖) := by ring
            _ ≤ K * (‖v i‖ * ‖v j‖) := mul_le_mul_of_nonneg_right (hK i j) hnn
  have hamgm :
      ∑ i : Fin m, ∑ j : Fin m, ‖v i‖ * ‖v j‖ ≤
        2 * (m : ℝ) * ∑ i : Fin m, Complex.normSq (v i) := by
    have hpair : ∀ i j : Fin m, ‖v i‖ * ‖v j‖ ≤ ‖v i‖ ^ 2 + ‖v j‖ ^ 2 := by
      intro i j
      nlinarith [sq_nonneg (‖v i‖ - ‖v j‖), norm_nonneg (v i), norm_nonneg (v j)]
    have hsum1 :
        ∑ i : Fin m, ∑ j : Fin m, ‖v i‖ * ‖v j‖ ≤
          ∑ i : Fin m, ∑ j : Fin m, (‖v i‖ ^ 2 + ‖v j‖ ^ 2) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
    have hsum2 :
        ∑ i : Fin m, ∑ j : Fin m, (‖v i‖ ^ 2 + ‖v j‖ ^ 2) =
          2 * (m : ℝ) * ∑ i : Fin m, ‖v i‖ ^ 2 := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [← Finset.mul_sum]
      ring
    have hns : ∀ i : Fin m, Complex.normSq (v i) = ‖v i‖ ^ 2 :=
      fun i => Complex.normSq_eq_norm_sq (v i)
    simp_rw [hns]
    linarith
  calc |(dotProduct (star v) ((matToComplex E).mulVec v)).re|
      ≤ ‖dotProduct (star v) ((matToComplex E).mulVec v)‖ := hre_le
    _ = ‖∑ i : Fin m, ∑ j : Fin m, star (v i) * ((E i j : ℚ) : ℂ) * v j‖ := by rw [hexpand]
    _ ≤ ∑ i : Fin m, ∑ j : Fin m, K * (‖v i‖ * ‖v j‖) := hnorm_sum
    _ = K * ∑ i : Fin m, ∑ j : Fin m, ‖v i‖ * ‖v j‖ := by
        simp_rw [← Finset.mul_sum]
    _ ≤ K * (2 * (m : ℝ) * ∑ i : Fin m, Complex.normSq (v i)) :=
        mul_le_mul_of_nonneg_left hamgm hK_nonneg
    _ = (2 * (m : ℝ) * K) * ∑ i : Fin m, Complex.normSq (v i) := by ring

/-- **Fixed-`P` Lyapunov Perturbation Theorem (Zero Complex Analysis)**:
If `M₀` has an exact rational `LDLᵀ` Lyapunov certificate `(P, LP, LQ, dP, dQ)`, then there exists
an explicit threshold `η > 0` such that *every* rational matrix `M` satisfying
`|M i j - M₀ i j| < η` for all `i, j` is `PositiveStable M`. -/
theorem positiveStable_of_lyapunov_perturbation {m : ℕ}
    {M₀ P LP LQ : Matrix (Fin m) (Fin m) ℚ} {dP dQ : Fin m → ℚ}
    (hcert : checkLyapunovCert M₀ P LP LQ dP dQ = true) :
    ∃ η : ℝ, 0 < η ∧
      ∀ M : Matrix (Fin m) (Fin m) ℚ,
        (∀ i j : Fin m, |((M i j : ℝ) - (M₀ i j : ℝ))| < η) →
        PositiveStable M := by
  obtain ⟨hPsymm, hLP, hdP, hP_eq, hLQ, hdQ, hQ_eq⟩ := lyapunov_factors_of_checkLyapunovCert hcert
  obtain ⟨α, hα_pos, hcoerc⟩ := hermitianForm_coercive_of_ldlt hLQ hdQ hQ_eq
  set B_P : ℝ := 1 + 2 * ∑ a : Fin m, ∑ b : Fin m, |(P a b : ℝ)|
  have hBP_pos : 0 < B_P := by
    have hnn : 0 ≤ ∑ a : Fin m, ∑ b : Fin m, |(P a b : ℝ)| :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _
    linarith
  set B : ℝ := 1 + 2 * (m : ℝ) * B_P
  have hB_pos : 0 < B := by positivity
  refine ⟨α / (2 * B), div_pos hα_pos (by linarith), ?_⟩
  intro M hM_close
  set Δ : Matrix (Fin m) (Fin m) ℚ := M - M₀
  set E : Matrix (Fin m) (Fin m) ℚ := P * Δ + Δᵀ * P
  -- Bound every entry of `E` by `(α / (2 * B)) * B_P`.
  have hE_bound : ∀ i j : Fin m, |(E i j : ℝ)| ≤ (α / (2 * B)) * B_P := by
    intro i j
    have hEij : (E i j : ℝ) =
        (∑ k : Fin m, (P i k : ℝ) * ((M k j : ℝ) - (M₀ k j : ℝ))) +
        (∑ k : Fin m, ((M k i : ℝ) - (M₀ k i : ℝ)) * (P k j : ℝ)) := by
      simp only [E, Δ, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply]
      push_cast
      rfl
    rw [hEij]
    have h1 : |∑ k : Fin m, (P i k : ℝ) * ((M k j : ℝ) - (M₀ k j : ℝ))| ≤
        (α / (2 * B)) * ∑ k : Fin m, |(P i k : ℝ)| := by
      calc |∑ k : Fin m, (P i k : ℝ) * ((M k j : ℝ) - (M₀ k j : ℝ))|
          ≤ ∑ k : Fin m, |(P i k : ℝ) * ((M k j : ℝ) - (M₀ k j : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : Fin m, (α / (2 * B)) * |(P i k : ℝ)| := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [abs_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right (le_of_lt (hM_close k j)) (abs_nonneg _)
        _ = (α / (2 * B)) * ∑ k : Fin m, |(P i k : ℝ)| := (Finset.mul_sum _ _ _).symm
    have h2 : |∑ k : Fin m, ((M k i : ℝ) - (M₀ k i : ℝ)) * (P k j : ℝ)| ≤
        (α / (2 * B)) * ∑ k : Fin m, |(P k j : ℝ)| := by
      calc |∑ k : Fin m, ((M k i : ℝ) - (M₀ k i : ℝ)) * (P k j : ℝ)|
          ≤ ∑ k : Fin m, |((M k i : ℝ) - (M₀ k i : ℝ)) * (P k j : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : Fin m, (α / (2 * B)) * |(P k j : ℝ)| := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (le_of_lt (hM_close k i)) (abs_nonneg _)
        _ = (α / (2 * B)) * ∑ k : Fin m, |(P k j : ℝ)| := (Finset.mul_sum _ _ _).symm
    have hsum_row : ∑ k : Fin m, |(P i k : ℝ)| ≤ ∑ a : Fin m, ∑ b : Fin m, |(P a b : ℝ)| :=
      Finset.single_le_sum (f := fun a => ∑ b : Fin m, |(P a b : ℝ)|)
        (fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _) (Finset.mem_univ i)
    have hsum_col : ∑ k : Fin m, |(P k j : ℝ)| ≤ ∑ a : Fin m, ∑ b : Fin m, |(P a b : ℝ)| := by
      refine Finset.sum_le_sum fun k _ => ?_
      exact Finset.single_le_sum (f := fun b => |(P k b : ℝ)|)
        (fun b _ => abs_nonneg _) (Finset.mem_univ j)
    have hsum_le : (∑ k : Fin m, |(P i k : ℝ)|) + (∑ k : Fin m, |(P k j : ℝ)|) ≤ B_P := by
      dsimp [B_P]; linarith
    have hη_nn : 0 ≤ α / (2 * B) := le_of_lt (div_pos hα_pos (by linarith))
    calc |(∑ k : Fin m, (P i k : ℝ) * ((M k j : ℝ) - (M₀ k j : ℝ))) +
            (∑ k : Fin m, ((M k i : ℝ) - (M₀ k i : ℝ)) * (P k j : ℝ))|
        ≤ |∑ k : Fin m, (P i k : ℝ) * ((M k j : ℝ) - (M₀ k j : ℝ))| +
            |∑ k : Fin m, ((M k i : ℝ) - (M₀ k i : ℝ)) * (P k j : ℝ)| := abs_add_le _ _
      _ ≤ (α / (2 * B)) * ∑ k : Fin m, |(P i k : ℝ)| +
            (α / (2 * B)) * ∑ k : Fin m, |(P k j : ℝ)| := add_le_add h1 h2
      _ = (α / (2 * B)) * ((∑ k : Fin m, |(P i k : ℝ)|) + (∑ k : Fin m, |(P k j : ℝ)|)) := by ring
      _ ≤ (α / (2 * B)) * B_P := mul_le_mul_of_nonneg_left hsum_le hη_nn
  -- Now prove `PositiveStable M` using the fixed Lyapunov matrix `P`.
  intro μ v hv hMv
  have hP_pos := hermitianForm_pos_of_ldlt hLP hdP hP_eq hv
  -- Decompose `P * M + Mᵀ * P = (P * M₀ + M₀ᵀ * P) + E`.
  have hQ_decomp : P * M + Mᵀ * P = (P * M₀ + M₀ᵀ * P) + E := by
    ext i j
    simp only [E, Δ, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply]
    simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]
    ring
  have hQ_re_pos : 0 < (dotProduct (star v) ((matToComplex (P * M + Mᵀ * P)).mulVec v)).re := by
    rw [hQ_decomp, matToComplex_add, Matrix.add_mulVec, dotProduct_add, Complex.add_re]
    have hbase := hcoerc v
    have hpert := abs_re_hermitianForm_le E hE_bound v
    have hpert_lb :
        -(2 * (m : ℝ) * ((α / (2 * B)) * B_P) * ∑ i : Fin m, Complex.normSq (v i)) ≤
          (dotProduct (star v) ((matToComplex E).mulVec v)).re := by
      linarith [(abs_le.mp hpert).1]
    have hv_sum_pos : 0 < ∑ i : Fin m, Complex.normSq (v i) := by
      have hex : ∃ i₀ : Fin m, v i₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hv (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      exact Finset.sum_pos' (fun i _ => Complex.normSq_nonneg _)
        ⟨i₀, Finset.mem_univ i₀, Complex.normSq_pos.mpr hi₀⟩
    have hfrac_lt : 2 * (m : ℝ) * ((α / (2 * B)) * B_P) < α := by
      have h1 : 2 * (m : ℝ) * B_P < 2 * B := by dsimp [B]; linarith
      have h2 : 2 * (m : ℝ) * ((α / (2 * B)) * B_P) = α * ((2 * (m : ℝ) * B_P) / (2 * B)) := by
        ring
      rw [h2]
      have hratio_lt : (2 * (m : ℝ) * B_P) / (2 * B) < 1 := (div_lt_one (by linarith)).mpr h1
      nlinarith
    nlinarith
  -- Rayleigh quotient identity `v* (P M + Mᵀ P) v = (μ + star μ) * (v* P v)`.
  set a : ℂ := dotProduct (star v) ((matToComplex P).mulVec v)
  have hQ_eval :
      dotProduct (star v) ((matToComplex (P * M + Mᵀ * P)).mulVec v) =
        (μ + star μ) * a := by
    rw [matToComplex_add, Matrix.add_mulVec, dotProduct_add,
        matToComplex_mul, matToComplex_mul,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hMv,
        Matrix.mulVec_smul, dotProduct_smul]
    have h2 :
        dotProduct (star v) ((matToComplex Mᵀ).mulVec ((matToComplex P).mulVec v)) =
          star μ * a := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, matToComplex_transpose,
          Matrix.transpose_transpose, ← star_mulVec_matToComplex, hMv,
          star_smul, smul_dotProduct]
      rfl
    rw [h2, smul_eq_mul]
    ring
  have hre :
      (dotProduct (star v) ((matToComplex (P * M + Mᵀ * P)).mulVec v)).re =
        (2 * μ.re) * a.re := by
    rw [hQ_eval, Complex.mul_re]
    have hμ_re : (μ + star μ).re = 2 * μ.re := by simp; ring
    have hμ_im : (μ + star μ).im = 0 := by simp
    rw [hμ_re, hμ_im]
    ring
  rw [hre] at hQ_re_pos
  have ha_pos : 0 < a.re := hP_pos.1
  nlinarith

/-! ### Part 3: Real Continuity Along the Fixed-`q` Quotient Curve -/

/-- Real-valued quotient matrix along the fixed-`q` curve `δ(t) = q * t / (1 - t)`. -/
noncomputable def quotientMatrixReal {m : ℕ} (N₀ : Matrix (Fin m) (Fin m) ℚ) (w : Fin m → ℕ)
    (q : ℚ) (t : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j =>
    (if i = j then t else 0) + (1 - t) * (w j : ℝ) +
      ((q : ℝ) * t / (1 - t) + t) * (N₀ i j : ℝ) * (w j : ℝ)

/-- At any rational `ε ≠ 1`, `quotientMatrixReal` agrees with casting `quotientMatrix` to `ℝ`. -/
private lemma quotientMatrix_map_real {m : ℕ} (N₀ : Matrix (Fin m) (Fin m) ℚ) (w : Fin m → ℕ)
    (q ε : ℚ) :
    (quotientMatrix N₀ w ε (q * ε / (1 - ε))).map (algebraMap ℚ ℝ) =
      quotientMatrixReal N₀ w q (ε : ℝ) := by
  ext i j
  simp only [Matrix.map_apply, quotientMatrix_apply, quotientMatrixReal, Matrix.of_apply,
    eq_ratCast]
  split_ifs <;> push_cast <;> rfl

/-- Each entry of `quotientMatrixReal N₀ w q` is continuous at any `t₀ ≠ 1`. -/
private lemma continuousAt_quotientMatrixReal_entry {m : ℕ}
    (N₀ : Matrix (Fin m) (Fin m) ℚ) (w : Fin m → ℕ) (q : ℚ) {t₀ : ℝ} (ht₀ : t₀ ≠ 1)
    (i j : Fin m) :
    ContinuousAt (fun t : ℝ => quotientMatrixReal N₀ w q t i j) t₀ := by
  have h1 : 1 - t₀ ≠ 0 := sub_ne_zero.mpr ht₀.symm
  unfold quotientMatrixReal
  simp only [Matrix.of_apply]
  have hdiag : ContinuousAt (fun t : ℝ => if i = j then t else 0) t₀ := by
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]; exact continuousAt_id
    · simp only [hij, ↓reduceIte]; exact continuousAt_const
  have h1mt : ContinuousAt (fun t : ℝ => 1 - t) t₀ := continuousAt_const.sub continuousAt_id
  have hterm2 : ContinuousAt (fun t : ℝ => (1 - t) * (w j : ℝ)) t₀ := h1mt.mul continuousAt_const
  have hdiv : ContinuousAt (fun t : ℝ => (q : ℝ) * t / (1 - t)) t₀ :=
    (continuousAt_const.mul continuousAt_id).div h1mt h1
  have hterm3 :
      ContinuousAt (fun t : ℝ => ((q : ℝ) * t / (1 - t) + t) * (N₀ i j : ℝ) * (w j : ℝ)) t₀ :=
    ((hdiv.add continuousAt_id).mul continuousAt_const).mul continuousAt_const
  exact (hdiag.add hterm2).add hterm3

private lemma continuousAt_finset_sum' {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℝ → ℝ} {t₀ : ℝ} (hf : ∀ i ∈ s, ContinuousAt (f i) t₀) :
    ContinuousAt (fun t => ∑ i ∈ s, f i t) t₀ := by
  induction s using Finset.induction_on with
  | empty => simpa using (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) t₀)
  | insert a s ha ih =>
    have hfun : (fun t => ∑ i ∈ insert a s, f i t) = fun t => f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuousAt_finset_prod' {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℝ → ℝ} {t₀ : ℝ} (hf : ∀ i ∈ s, ContinuousAt (f i) t₀) :
    ContinuousAt (fun t => ∏ i ∈ s, f i t) t₀ := by
  induction s using Finset.induction_on with
  | empty => simpa using (continuousAt_const : ContinuousAt (fun _ : ℝ => (1 : ℝ)) t₀)
  | insert a s ha ih =>
    have hfun : (fun t => ∏ i ∈ insert a s, f i t) = fun t => f a t * ∏ i ∈ s, f i t := by
      ext t; exact Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- The determinant of a continuous matrix-valued function `t ↦ A t` is continuous. -/
private lemma continuousAt_det_of_entries {m : ℕ} {A : ℝ → Matrix (Fin m) (Fin m) ℝ} {t₀ : ℝ}
    (hA : ∀ i j : Fin m, ContinuousAt (fun t => A t i j) t₀) :
    ContinuousAt (fun t => (A t).det) t₀ := by
  have hfun : (fun t => (A t).det) =
      fun t => ∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ • ∏ i : Fin m, A t (σ i) i := by
    ext t; exact Matrix.det_apply (A t)
  rw [hfun]
  refine continuousAt_finset_sum' Finset.univ fun σ _ => ?_
  refine ContinuousAt.const_smul ?_ _
  exact continuousAt_finset_prod' Finset.univ fun i _ => hA (σ i) i

/-- Each Cramer coordinate `(A t).cramer 1 i` is continuous when every entry of `A t` is continuous. -/
private lemma continuousAt_cramer_ones_of_entries {m : ℕ} {A : ℝ → Matrix (Fin m) (Fin m) ℝ}
    {t₀ : ℝ} (hA : ∀ i j : Fin m, ContinuousAt (fun t => A t i j) t₀) (i : Fin m) :
    ContinuousAt (fun t => (A t).cramer (fun _ => 1) i) t₀ := by
  have hfun : (fun t => (A t).cramer (fun _ => 1) i) =
      fun t => (Matrix.updateCol (A t) i (fun _ => 1)).det := by
    ext t; exact Matrix.cramer_apply (A t) (fun _ => 1) i
  rw [hfun]
  apply continuousAt_det_of_entries
  intro r c
  by_cases hci : c = i
  · subst hci
    have : (fun t => Matrix.updateCol (A t) c (fun _ => 1) r c) = fun _ => (1 : ℝ) := by
      ext t; simp
    rw [this]; exact continuousAt_const
  · have : (fun t => Matrix.updateCol (A t) i (fun _ => 1) r c) = fun t => A t r c := by
      ext t; simp [hci]
    rw [this]; exact hA r c

/-! ### Part 4: Main Openness Bridge & Global Nondegeneracy Upgrade for `W1`–`W6` -/

/-- **Lyapunov Openness Bridge (Fixed-q Quotient Perturbation)**:
Given a weighted quotient `(N₀, w)` with `hw : ∀ c, 0 < w c`, `hN₀ : IsNonEdgeMatrix N₀`,
an exact inhibition ratio `q > 1`, and a base point `ε₀ ∈ (0, 1)` with `δ₀ = q * ε₀ / (1 - ε₀)`
at which `M₀ = quotientMatrix N₀ w ε₀ δ₀` admits both `FullSupportPositive M₀` and an exact
rational `LDLᵀ` Lyapunov certificate `(P, LP, LQ, dP, dQ)`:
there exists a rational `ε ∈ (0, 1)` with `δ = q * ε / (1 - ε)` such that the full
`blowupSize w`-neuron blow-up CTLN `G(N₀, w)` at `(ε, δ)` has exact ratio `q`, legal
parameters, full-support positivity, positive-stability, and **global** `IsNondegenerate`. -/
theorem exists_globally_nondegenerate_blowup_of_lyapunov {m : ℕ}
    (N₀ : Matrix (Fin m) (Fin m) ℚ) (w : Fin m → ℕ) (q ε₀ : ℚ)
    (P LP LQ : Matrix (Fin m) (Fin m) ℚ) (dP dQ : Fin m → ℚ)
    (hw : ∀ c : Fin m, 0 < w c)
    (hN₀ : IsNonEdgeMatrix N₀)
    (hq : 1 < q)
    (hε₀_pos : 0 < ε₀) (hε₀_lt : ε₀ < 1)
    (hpos₀ : FullSupportPositive (quotientMatrix N₀ w ε₀ (q * ε₀ / (1 - ε₀))))
    (hcert₀ : checkLyapunovCert (quotientMatrixFast N₀ w ε₀ (q * ε₀ / (1 - ε₀)))
      P LP LQ dP dQ = true) :
    let N_full := blowupNonEdge N₀ (blowupClass w)
    ∃ ε δ : ℚ,
      IsNonEdgeMatrix N_full ∧
      LegalParams ε δ ∧
      inhibitionRatio ε δ = q ∧
      FullSupportPositive (ctlnMatrix N_full ε δ) ∧
      PositiveStable (ctlnMatrix N_full ε δ) ∧
      IsNondegenerate (ctlnMatrix N_full ε δ) := by
  intro N_full
  set M₀ : Matrix (Fin m) (Fin m) ℚ := quotientMatrix N₀ w ε₀ (q * ε₀ / (1 - ε₀))
  have hcert₀' : checkLyapunovCert M₀ P LP LQ dP dQ = true := by
    dsimp only [M₀]
    rwa [quotientMatrix_eq_fast]
  have hstab₀ : PositiveStable M₀ :=
    positiveStable_of_checkLyapunovCert M₀ P LP LQ dP dQ hcert₀'
  have hdet₀ : M₀.det ≠ 0 := positiveStable_det_ne_zero hstab₀
  obtain ⟨η, hη_pos, hstab_near⟩ := positiveStable_of_lyapunov_perturbation hcert₀'
  -- Express `x₀` from `hpos₀` via Cramer's rule at `M₀`.
  obtain ⟨x₀, hx₀_pos, hx₀_eq⟩ := hpos₀
  have hx₀_cramer : ∀ i : Fin m, (M₀.det)⁻¹ * M₀.cramer (fun _ => 1) i = x₀ i := by
    have hcr_eq : M₀.mulVec ((M₀.det)⁻¹ • M₀.cramer (fun _ => 1)) = fun _ => 1 := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ hdet₀, one_smul]
    have huniq := positiveStable_unique_fixedPoint hstab₀ hcr_eq hx₀_eq
    intro i
    simpa [Pi.smul_apply, smul_eq_mul] using congr_fun huniq i
  -- Real continuity at `t₀ = (ε₀ : ℝ)`.
  set t₀ : ℝ := (ε₀ : ℝ)
  have ht₀_lt : t₀ < 1 := by
    dsimp only [t₀]; exact_mod_cast hε₀_lt
  have ht₀_ne : t₀ ≠ 1 := ne_of_lt ht₀_lt
  have hcont_entry : ∀ i j : Fin m, ContinuousAt (fun t => quotientMatrixReal N₀ w q t i j) t₀ :=
    continuousAt_quotientMatrixReal_entry N₀ w q ht₀_ne
  have hcont_det : ContinuousAt (fun t => (quotientMatrixReal N₀ w q t).det) t₀ :=
    continuousAt_det_of_entries hcont_entry
  have hdet_t₀ : (quotientMatrixReal N₀ w q t₀).det = (M₀.det : ℝ) := by
    rw [← quotientMatrix_map_real N₀ w q ε₀]
    have hmap := (algebraMap ℚ ℝ).map_det M₀
    simpa [RingHom.mapMatrix_apply, eq_ratCast] using hmap.symm
  have hdet_t₀_ne : (quotientMatrixReal N₀ w q t₀).det ≠ 0 := by
    rw [hdet_t₀]; exact_mod_cast hdet₀
  -- Open neighborhood conditions in `nhds t₀`.
  have hev_det : ∀ᶠ t in nhds t₀, (quotientMatrixReal N₀ w q t).det ≠ 0 :=
    hcont_det.eventually (isOpen_ne.mem_nhds hdet_t₀_ne)
  have hev_entries : ∀ᶠ t in nhds t₀,
      ∀ i j : Fin m, |quotientMatrixReal N₀ w q t i j - quotientMatrixReal N₀ w q t₀ i j| < η := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    have hsub : ContinuousAt
        (fun t => |quotientMatrixReal N₀ w q t i j - quotientMatrixReal N₀ w q t₀ i j|) t₀ :=
      ((hcont_entry i j).sub continuousAt_const).abs
    have hval : |quotientMatrixReal N₀ w q t₀ i j - quotientMatrixReal N₀ w q t₀ i j| < η := by
      simpa using hη_pos
    exact hsub.eventually (isOpen_gt' η |>.mem_nhds hval)
  have hev_cramer : ∀ᶠ t in nhds t₀,
      ∀ i : Fin m, 0 < ((quotientMatrixReal N₀ w q t).det)⁻¹ *
        (quotientMatrixReal N₀ w q t).cramer (fun _ => 1) i := by
    rw [Filter.eventually_all]
    intro i
    have hcont_i : ContinuousAt
        (fun t => ((quotientMatrixReal N₀ w q t).det)⁻¹ *
          (quotientMatrixReal N₀ w q t).cramer (fun _ => 1) i) t₀ :=
      (hcont_det.inv₀ hdet_t₀_ne).mul (continuousAt_cramer_ones_of_entries hcont_entry i)
    have hval_i :
        ((quotientMatrixReal N₀ w q t₀).det)⁻¹ *
          (quotientMatrixReal N₀ w q t₀).cramer (fun _ => 1) i = (x₀ i : ℝ) := by
      have hcr_t₀ : (quotientMatrixReal N₀ w q t₀).cramer (fun _ => 1) i =
          (M₀.cramer (fun _ => 1) i : ℝ) := by
        rw [Matrix.cramer_apply, Matrix.cramer_apply]
        have hupd : Matrix.updateCol (quotientMatrixReal N₀ w q t₀) i (fun _ => 1) =
            (Matrix.updateCol M₀ i (fun _ => 1)).map (algebraMap ℚ ℝ) := by
          rw [← quotientMatrix_map_real N₀ w q ε₀]
          ext r c
          by_cases hci : c = i
          · subst hci; simp
          · simp [hci, M₀]
        rw [hupd]
        have hmap := (algebraMap ℚ ℝ).map_det (Matrix.updateCol M₀ i (fun _ => 1))
        simpa [RingHom.mapMatrix_apply, eq_ratCast] using hmap.symm
      rw [hdet_t₀, hcr_t₀, ← hx₀_cramer i]
      push_cast
      rfl
    have hpos_i : 0 < ((quotientMatrixReal N₀ w q t₀).det)⁻¹ *
        (quotientMatrixReal N₀ w q t₀).cramer (fun _ => 1) i := by
      rw [hval_i]; exact_mod_cast hx₀_pos i
    exact hcont_i.eventually (isOpen_lt' (0 : ℝ) |>.mem_nhds hpos_i)
  have hev_all := (hev_det.and hev_entries).and hev_cramer
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp hev_all
  -- Pick a rational radius `0 < ρ < r` and form `(a, b) ⊆ (0, 1)` around `ε₀`.
  obtain ⟨ρ, hρ_pos, hρ_lt⟩ := exists_rat_btwn hr_pos
  have hρ_pos_q : (0 : ℚ) < ρ := by exact_mod_cast hρ_pos
  set a : ℚ := max 0 (ε₀ - ρ)
  set b : ℚ := min 1 (ε₀ + ρ)
  have ha : 0 ≤ a := le_max_left 0 _
  have hb : b ≤ 1 := min_le_left 1 _
  have ha_lt_ε₀ : a < ε₀ := max_lt hε₀_pos (by linarith)
  have hε₀_lt_b : ε₀ < b := lt_min hε₀_lt (by linarith)
  have hab : a < b := lt_trans ha_lt_ε₀ hε₀_lt_b
  -- Apply Lemma 2.1 (`exists_eps_nondegenerate_in_Ioo`) to `N_full` on `(a, b)`.
  obtain ⟨ε, hε_gt_a, hε_lt_b, hnondeg⟩ :=
    exists_eps_nondegenerate_in_Ioo N_full q a b hq ha hab hb
  have hε_pos : 0 < ε := lt_of_le_of_lt ha hε_gt_a
  have hε_lt : ε < 1 := lt_of_lt_of_le hε_lt_b hb
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε_lt
  have h1ε_ne : 1 - ε ≠ 0 := ne_of_gt h1ε_pos
  have hε_dist : dist (ε : ℝ) t₀ < r := by
    rw [Real.dist_eq]
    have hlo : ε₀ - ρ < ε := lt_of_le_of_lt (le_max_right 0 _) hε_gt_a
    have hhi : ε < ε₀ + ρ := lt_of_lt_of_le hε_lt_b (min_le_right 1 _)
    have habs_q : |ε - ε₀| < ρ := abs_lt.mpr ⟨by linarith, by linarith⟩
    have habs_r : |(ε : ℝ) - t₀| < (ρ : ℝ) := by
      have : ((|ε - ε₀| : ℚ) : ℝ) < (ρ : ℝ) := by exact_mod_cast habs_q
      simpa [t₀] using this
    exact lt_trans habs_r hρ_lt
  obtain ⟨⟨hdet_ε_R, hentry_ε_R⟩, hcramer_ε_R⟩ := hr_ball hε_dist
  set δ : ℚ := q * ε / (1 - ε)
  set M_ε : Matrix (Fin m) (Fin m) ℚ := quotientMatrix N₀ w ε δ
  have hδ_pos : 0 < δ := div_pos (mul_pos (by linarith) hε_pos) h1ε_pos
  have hratio : inhibitionRatio ε δ = q := by
    unfold inhibitionRatio
    dsimp [δ]
    have hε_ne : ε ≠ 0 := ne_of_gt hε_pos
    field_simp [h1ε_ne, hε_ne]
  have hleg : LegalParams ε δ :=
    (legalParams_iff_ratio_gt_one hε_pos hδ_pos).mpr (by rw [hratio]; exact hq)
  -- Positive-stability of `M_ε` via Part 2 (`hstab_near`).
  have hstab_ε : PositiveStable M_ε := by
    apply hstab_near M_ε
    intro i j
    have h1 := hentry_ε_R i j
    have hm1 : quotientMatrixReal N₀ w q (ε : ℝ) i j = (M_ε i j : ℝ) := by
      have := congr_fun (congr_fun (quotientMatrix_map_real N₀ w q ε) i) j
      simpa [Matrix.map_apply, eq_ratCast, M_ε, δ] using this.symm
    have hm0 : quotientMatrixReal N₀ w q t₀ i j = (M₀ i j : ℝ) := by
      have := congr_fun (congr_fun (quotientMatrix_map_real N₀ w q ε₀) i) j
      simpa [Matrix.map_apply, eq_ratCast, M₀, t₀] using this.symm
    rwa [hm1, hm0] at h1
  -- Full-support positivity of `M_ε` via Cramer's rule.
  have hdet_ε : M_ε.det ≠ 0 := by
    have hcast : (quotientMatrixReal N₀ w q (ε : ℝ)).det = (M_ε.det : ℝ) := by
      rw [← quotientMatrix_map_real N₀ w q ε]
      have hmap := (algebraMap ℚ ℝ).map_det M_ε
      simpa [RingHom.mapMatrix_apply, eq_ratCast, M_ε, δ] using hmap.symm
    rw [hcast] at hdet_ε_R
    exact_mod_cast hdet_ε_R
  have hpos_ε : FullSupportPositive M_ε := by
    refine ⟨(M_ε.det)⁻¹ • M_ε.cramer (fun _ => 1), ?_, ?_⟩
    · intro i
      have hi_R := hcramer_ε_R i
      have hdet_cast : (quotientMatrixReal N₀ w q (ε : ℝ)).det = (M_ε.det : ℝ) := by
        rw [← quotientMatrix_map_real N₀ w q ε]
        have hmap := (algebraMap ℚ ℝ).map_det M_ε
        simpa [RingHom.mapMatrix_apply, eq_ratCast, M_ε, δ] using hmap.symm
      have hcr_cast : (quotientMatrixReal N₀ w q (ε : ℝ)).cramer (fun _ => 1) i =
          (M_ε.cramer (fun _ => 1) i : ℝ) := by
        rw [Matrix.cramer_apply, Matrix.cramer_apply]
        have hupd : Matrix.updateCol (quotientMatrixReal N₀ w q (ε : ℝ)) i (fun _ => 1) =
            (Matrix.updateCol M_ε i (fun _ => 1)).map (algebraMap ℚ ℝ) := by
          rw [← quotientMatrix_map_real N₀ w q ε]
          ext r c
          by_cases hci : c = i
          · subst hci; simp
          · simp [hci, M_ε, δ]
        rw [hupd]
        have hmap := (algebraMap ℚ ℝ).map_det (Matrix.updateCol M_ε i (fun _ => 1))
        simpa [RingHom.mapMatrix_apply, eq_ratCast] using hmap.symm
      rw [hdet_cast, hcr_cast] at hi_R
      have hi_q : 0 < (M_ε.det)⁻¹ * M_ε.cramer (fun _ => 1) i := by
        exact_mod_cast hi_R
      simpa [Pi.smul_apply, smul_eq_mul] using hi_q
    · rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ hdet_ε, one_smul]
  -- Lift positivity & stability to `ctlnMatrix N_full ε δ` via Lemma 2.2 (`blowup_witness_of_quotient`).
  have hlift := blowup_witness_of_quotient N₀ w ε δ hw hN₀ hleg hpos_ε hstab_ε
  rcases hlift with ⟨hN_full, hleg_full, hpos_full, hstab_full, _⟩
  exact ⟨ε, δ, hN_full, hleg_full, hratio, hpos_full, hstab_full, hnondeg⟩

/-- Helper to transport a globally nondegenerate blow-up witness along `blowupSize w = n`. -/
private lemma cast_globally_nondegenerate_witness {m n : ℕ}
    (N₀ : Matrix (Fin m) (Fin m) ℚ) (w : Fin m → ℕ) (q ε₀ : ℚ)
    (P LP LQ : Matrix (Fin m) (Fin m) ℚ) (dP dQ : Fin m → ℚ)
    (hsize : blowupSize w = n)
    (hw : ∀ c : Fin m, 0 < w c)
    (hN₀ : IsNonEdgeMatrix N₀)
    (hq : 1 < q)
    (hε₀_pos : 0 < ε₀) (hε₀_lt : ε₀ < 1)
    (hpos₀ : FullSupportPositive (quotientMatrix N₀ w ε₀ (q * ε₀ / (1 - ε₀))))
    (hcert₀ : checkLyapunovCert (quotientMatrixFast N₀ w ε₀ (q * ε₀ / (1 - ε₀)))
      P LP LQ dP dQ = true) :
    ∃ (N : Matrix (Fin n) (Fin n) ℚ) (ε δ : ℚ),
      IsNonEdgeMatrix N ∧ LegalParams ε δ ∧ inhibitionRatio ε δ = q ∧
      FullSupportPositive (ctlnMatrix N ε δ) ∧ PositiveStable (ctlnMatrix N ε δ) ∧
      IsNondegenerate (ctlnMatrix N ε δ) := by
  obtain ⟨ε, δ, hN, hleg, hrat, hpos, hstab, hnd⟩ :=
    exists_globally_nondegenerate_blowup_of_lyapunov N₀ w q ε₀ P LP LQ dP dQ
      hw hN₀ hq hε₀_pos hε₀_lt hpos₀ hcert₀
  have hcast : ∀ (k : ℕ) (hk : blowupSize w = k),
      ∃ (N : Matrix (Fin k) (Fin k) ℚ) (ε δ : ℚ),
        IsNonEdgeMatrix N ∧ LegalParams ε δ ∧ inhibitionRatio ε δ = q ∧
        FullSupportPositive (ctlnMatrix N ε δ) ∧ PositiveStable (ctlnMatrix N ε δ) ∧
        IsNondegenerate (ctlnMatrix N ε δ) := by
    intro k hk
    subst hk
    exact ⟨blowupNonEdge N₀ (blowupClass w), ε, δ, hN, hleg, hrat, hpos, hstab, hnd⟩
  exact hcast n hsize

/-- **Stage 2 Milestone 2 Headline Theorem (`W1`–`W6` All Globally Nondegenerate in Lean 4)**:
All six finite lower bounds on `q*(n)` (`n = 6, 8, 32, 107, 100339, 10069305` at
`q = 583/500, 33/25, 2, 13/5, 9/2, 13/2`) are machine-certified in Lean 4 with **full global**
`IsNondegenerate` across all `2^n - 1` subsets. -/
theorem all_six_witnesses_globally_nondegenerate :
    (∃ (N : Matrix (Fin 6) (Fin 6) ℚ) (ε δ : ℚ),
      IsNonEdgeMatrix N ∧ LegalParams ε δ ∧ inhibitionRatio ε δ = 583 / 500 ∧
      FullSupportPositive (ctlnMatrix N ε δ) ∧ PositiveStable (ctlnMatrix N ε δ) ∧
      IsNondegenerate (ctlnMatrix N ε δ)) ∧
    (∃ (N : Matrix (Fin 8) (Fin 8) ℚ) (ε δ : ℚ),
      IsNonEdgeMatrix N ∧ LegalParams ε δ ∧ inhibitionRatio ε δ = 33 / 25 ∧
      FullSupportPositive (ctlnMatrix N ε δ) ∧ PositiveStable (ctlnMatrix N ε δ) ∧
      IsNondegenerate (ctlnMatrix N ε δ)) ∧
    (∃ (N : Matrix (Fin 32) (Fin 32) ℚ) (ε δ : ℚ),
      IsNonEdgeMatrix N ∧ LegalParams ε δ ∧ inhibitionRatio ε δ = 2 ∧
      FullSupportPositive (ctlnMatrix N ε δ) ∧ PositiveStable (ctlnMatrix N ε δ) ∧
      IsNondegenerate (ctlnMatrix N ε δ)) ∧
    (∃ (N : Matrix (Fin 107) (Fin 107) ℚ) (ε δ : ℚ),
      IsNonEdgeMatrix N ∧ LegalParams ε δ ∧ inhibitionRatio ε δ = 13 / 5 ∧
      FullSupportPositive (ctlnMatrix N ε δ) ∧ PositiveStable (ctlnMatrix N ε δ) ∧
      IsNondegenerate (ctlnMatrix N ε δ)) ∧
    (∃ (N : Matrix (Fin 100339) (Fin 100339) ℚ) (ε δ : ℚ),
      IsNonEdgeMatrix N ∧ LegalParams ε δ ∧ inhibitionRatio ε δ = 9 / 2 ∧
      FullSupportPositive (ctlnMatrix N ε δ) ∧ PositiveStable (ctlnMatrix N ε δ) ∧
      IsNondegenerate (ctlnMatrix N ε δ)) ∧
    (∃ (N : Matrix (Fin 10069305) (Fin 10069305) ℚ) (ε δ : ℚ),
      IsNonEdgeMatrix N ∧ LegalParams ε δ ∧ inhibitionRatio ε δ = 13 / 2 ∧
      FullSupportPositive (ctlnMatrix N ε δ) ∧ PositiveStable (ctlnMatrix N ε δ) ∧
      IsNondegenerate (ctlnMatrix N ε δ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- W1: n = 6, q = 583/500 (already globally nondegenerate in Stage 1)
    obtain ⟨N, hN, hleg, hrat, hpos, hstab, _, hnd⟩ := Witness.W1_n6_q1166.exists_counterexample
    have hq1 : Witness.W1_n6_q1166.q = 583 / 500 := by
      norm_num [Witness.W1_n6_q1166.q, mkRat]
    exact ⟨N, Witness.W1_n6_q1166.ε, Witness.W1_n6_q1166.δ, hN, hleg, hq1 ▸ hrat, hpos, hstab, hnd⟩
  · -- W2: n = 8, q = 33/25 (already globally nondegenerate in Stage 1)
    obtain ⟨N, hN, hleg, hrat, hpos, hstab, _, hnd⟩ := Witness.W2_n8_plastic_q132.exists_counterexample
    have hq2 : Witness.W2_n8_plastic_q132.q = 33 / 25 := by
      norm_num [Witness.W2_n8_plastic_q132.q, mkRat]
    exact ⟨N, Witness.W2_n8_plastic_q132.ε, Witness.W2_n8_plastic_q132.δ,
      hN, hleg, hq2 ▸ hrat, hpos, hstab, hnd⟩
  · -- W3: n = 32, q = 2
    have hδ3 : (2 : ℚ) * Witness.W3_k2_n32_q200.ε / (1 - Witness.W3_k2_n32_q200.ε) =
        Witness.W3_k2_n32_q200.δ := by
      norm_num [Witness.W3_k2_n32_q200.ε, Witness.W3_k2_n32_q200.δ, mkRat]
    refine cast_globally_nondegenerate_witness
      Witness.W3_k2_n32_q200.N₀ Witness.W3_k2_n32_q200.w 2 Witness.W3_k2_n32_q200.ε
      Witness.W3_k2_n32_q200.P Witness.W3_k2_n32_q200.LP Witness.W3_k2_n32_q200.LQ
      Witness.W3_k2_n32_q200.dP Witness.W3_k2_n32_q200.dQ
      Witness.W3_k2_n32_q200.blowupSize_eq Witness.W3_k2_n32_q200.weights_pos
      Witness.W3_k2_n32_q200.nonEdge_N₀ (by norm_num)
      (by norm_num [Witness.W3_k2_n32_q200.ε, mkRat])
      (by norm_num [Witness.W3_k2_n32_q200.ε, mkRat])
      (hδ3.symm ▸ Witness.W3_k2_n32_q200.quotient_positive)
      (by rw [hδ3]; decide +kernel)
  · -- W4: n = 107, q = 13/5
    have hδ4 : (13 / 5 : ℚ) * Witness.W4_k2_n107_q260.ε / (1 - Witness.W4_k2_n107_q260.ε) =
        Witness.W4_k2_n107_q260.δ := by
      norm_num [Witness.W4_k2_n107_q260.ε, Witness.W4_k2_n107_q260.δ, mkRat]
    refine cast_globally_nondegenerate_witness
      Witness.W4_k2_n107_q260.N₀ Witness.W4_k2_n107_q260.w (13 / 5) Witness.W4_k2_n107_q260.ε
      Witness.W4_k2_n107_q260.P Witness.W4_k2_n107_q260.LP Witness.W4_k2_n107_q260.LQ
      Witness.W4_k2_n107_q260.dP Witness.W4_k2_n107_q260.dQ
      Witness.W4_k2_n107_q260.blowupSize_eq Witness.W4_k2_n107_q260.weights_pos
      Witness.W4_k2_n107_q260.nonEdge_N₀ (by norm_num)
      (by norm_num [Witness.W4_k2_n107_q260.ε, mkRat])
      (by norm_num [Witness.W4_k2_n107_q260.ε, mkRat])
      (hδ4.symm ▸ Witness.W4_k2_n107_q260.quotient_positive)
      (by rw [hδ4]; decide +kernel)
  · -- W5: n = 100339, q = 9/2
    have hδ5 : (9 / 2 : ℚ) * Witness.W5_k3_q450.ε / (1 - Witness.W5_k3_q450.ε) =
        Witness.W5_k3_q450.δ := by
      norm_num [Witness.W5_k3_q450.ε, Witness.W5_k3_q450.δ, mkRat]
    refine cast_globally_nondegenerate_witness
      Witness.W5_k3_q450.N₀ Witness.W5_k3_q450.w (9 / 2) Witness.W5_k3_q450.ε
      Witness.W5_k3_q450.P Witness.W5_k3_q450.LP Witness.W5_k3_q450.LQ
      Witness.W5_k3_q450.dP Witness.W5_k3_q450.dQ
      Witness.W5_k3_q450.blowupSize_eq Witness.W5_k3_q450.weights_pos
      Witness.W5_k3_q450.nonEdge_N₀ (by norm_num)
      (by norm_num [Witness.W5_k3_q450.ε, mkRat])
      (by norm_num [Witness.W5_k3_q450.ε, mkRat])
      (hδ5.symm ▸ Witness.W5_k3_q450.quotient_positive)
      (by rw [hδ5]; decide +kernel)
  · -- W6: n = 10069305, q = 13/2
    have hδ6 : (13 / 2 : ℚ) * Witness.W6_k4_q650.ε / (1 - Witness.W6_k4_q650.ε) =
        Witness.W6_k4_q650.δ := by
      norm_num [Witness.W6_k4_q650.ε, Witness.W6_k4_q650.δ, mkRat]
    refine cast_globally_nondegenerate_witness
      Witness.W6_k4_q650.N₀ Witness.W6_k4_q650.w (13 / 2) Witness.W6_k4_q650.ε
      Witness.W6_k4_q650.P Witness.W6_k4_q650.LP Witness.W6_k4_q650.LQ
      Witness.W6_k4_q650.dP Witness.W6_k4_q650.dQ
      Witness.W6_k4_q650.blowupSize_eq Witness.W6_k4_q650.weights_pos
      Witness.W6_k4_q650.nonEdge_N₀ (by norm_num)
      (by norm_num [Witness.W6_k4_q650.ε, mkRat])
      (by norm_num [Witness.W6_k4_q650.ε, mkRat])
      (hδ6.symm ▸ Witness.W6_k4_q650.quotient_positive)
      (by rw [hδ6]; decide +kernel)

end CTLN
