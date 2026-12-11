import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# Paper 3 Tier 1 General Lemma: Exact Sherman–Morrison Similarity & Determinant Factorization

This module formalizes **Lemma 2.5.1** (and the algebraic half of **Lemma 2.5.2**) from
`PAPER3_SUPERLOG_PROOF_SPEC.md` over an arbitrary field `𝕜` and arbitrary finite index type `ι`
(pure matrix algebra, zero complex analysis, standard axioms only).

Given core class weights `w : ι → 𝕜` with sum `S := ∑ j, w j`, clone weight `K : 𝕜`
(`K ≠ 0`, `K + S ≠ 0`), coupling scalar `c : 𝕜`, and effective core matrix `M_eff : Matrix ι ι 𝕜`:

1. **`smMatrix_mul_smMatrixInv` / `smMatrixInv_mul_smMatrix` / `smMatrix_inv_eq`**:
   `(I + K⁻¹ • 1 wᵀ)⁻¹ = I - (K + S)⁻¹ • 1 wᵀ`.
2. **`shermanMorrison_exact_cancellation`**:
   `(I - (K + S)⁻¹ • 1 wᵀ) * (I + c • M_eff + K⁻¹ • 1 wᵀ) = I + c • M_K`,
   where `M_K := M_eff - (K + S)⁻¹ • (1 wᵀ * M_eff)` cancels the `K⁻¹ • 1 wᵀ` term identically.
3. **`reducedCloneMatrix_similar_effectivePerturbed` & `reducedCloneMatrix_charpoly_eq`**:
   For `w i = (s i)^2` (`s i ≠ 0`), conjugating the orthonormal-basis reduced clone matrix
   `C_K = (I + K⁻¹ s sᵀ)⁻¹ (I + K⁻¹ s sᵀ + c D_s M_eff D_s⁻¹)` by `D_s⁻¹ (·) D_s` yields
   `I + c • M_K` identically, hence `charpoly C_K = charpoly (I + c • M_K)`.
4. **`det_sub_effectivePerturbedMatrix`**:
   Whenever `(λ I - M_eff) * R = I`, the Matrix Determinant Lemma gives
   `det (λ I - M_K) = det (λ I - M_eff) * ((K + λ * (w ⬝ᵥ (R *ᵥ 1))) / (K + S))`.
-/

namespace CTLN

open Matrix BigOperators

/-! ### Part 1: Rank-One Outer Product & Sherman–Morrison Inverse -/

/-- The all-ones vector `1 : ι → 𝕜`. -/
def onesVec {ι 𝕜 : Type*} [One 𝕜] : ι → 𝕜 := fun _ => 1

/-- Rank-one product rule: `(u₁ v₁ᵀ) * (u₂ v₂ᵀ) = (v₁ ⬝ᵥ u₂) • (u₁ v₂ᵀ)`. -/
lemma vecMulVec_mul_vecMulVec {ι 𝕜 : Type*} [Fintype ι] [CommRing 𝕜]
    (u₁ v₁ u₂ v₂ : ι → 𝕜) :
    Matrix.vecMulVec u₁ v₁ * Matrix.vecMulVec u₂ v₂ =
      (dotProduct v₁ u₂) • Matrix.vecMulVec u₁ v₂ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
    dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

/-- Right multiplication of a rank-one matrix by an arbitrary matrix:
`(u vᵀ) * A = u (v ᵥ* A)ᵀ`. -/
lemma vecMulVec_mul_matrix {ι 𝕜 : Type*} [Fintype ι] [CommRing 𝕜]
    (u v : ι → 𝕜) (A : Matrix ι ι 𝕜) :
    Matrix.vecMulVec u v * A = Matrix.vecMulVec u (v ᵥ* A) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.vecMul, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

/-- Diagonal conjugation of a rank-one outer product:
`diag(a) * (u vᵀ) * diag(b) = (a * u) (v * b)ᵀ`. -/
lemma diagonal_mul_vecMulVec_mul_diagonal {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [CommRing 𝕜]
    (a b u v : ι → 𝕜) :
    Matrix.diagonal a * Matrix.vecMulVec u v * Matrix.diagonal b =
      Matrix.vecMulVec (fun i => a i * u i) (fun j => v j * b j) := by
  ext i j
  simp [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.vecMulVec_apply, mul_assoc]

/-- The Sherman–Morrison rank-one matrix `I + K⁻¹ • 1 wᵀ`. -/
def smMatrix {ι 𝕜 : Type*} [DecidableEq ι] [Field 𝕜] (K : 𝕜) (w : ι → 𝕜) : Matrix ι ι 𝕜 :=
  1 + K⁻¹ • Matrix.vecMulVec onesVec w

/-- The closed-form Sherman–Morrison inverse `I - (K + ∑ j, w j)⁻¹ • 1 wᵀ`. -/
def smMatrixInv {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Field 𝕜]
    (K : 𝕜) (w : ι → 𝕜) : Matrix ι ι 𝕜 :=
  1 - (K + ∑ j : ι, w j)⁻¹ • Matrix.vecMulVec onesVec w

/-- Right inverse identity: `(I + K⁻¹ • 1 wᵀ) * (I - (K + S)⁻¹ • 1 wᵀ) = I`. -/
theorem smMatrix_mul_smMatrixInv {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Field 𝕜]
    {K : 𝕜} {w : ι → 𝕜} (hK : K ≠ 0) (hKS : K + ∑ j : ι, w j ≠ 0) :
    smMatrix K w * smMatrixInv K w = 1 := by
  set S : 𝕜 := ∑ j : ι, w j
  have hdot : dotProduct w (onesVec : ι → 𝕜) = S := by
    simp [dotProduct, onesVec, S]
  have hcoef : K⁻¹ - (K + S)⁻¹ - K⁻¹ * (K + S)⁻¹ * S = 0 := by
    field_simp [hK, hKS]
    ring
  unfold smMatrix smMatrixInv
  rw [add_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one,
      Matrix.smul_mul, Matrix.mul_smul,
      vecMulVec_mul_vecMulVec, hdot, smul_smul, smul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  change (1 : Matrix ι ι 𝕜) i j - (K + S)⁻¹ * Matrix.vecMulVec onesVec w i j +
      (K⁻¹ * Matrix.vecMulVec onesVec w i j -
        K⁻¹ * (K + S)⁻¹ * S * Matrix.vecMulVec onesVec w i j) =
    (1 : Matrix ι ι 𝕜) i j
  linear_combination hcoef * Matrix.vecMulVec onesVec w i j

/-- Left inverse identity: `(I - (K + S)⁻¹ • 1 wᵀ) * (I + K⁻¹ • 1 wᵀ) = I`. -/
theorem smMatrixInv_mul_smMatrix {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Field 𝕜]
    {K : 𝕜} {w : ι → 𝕜} (hK : K ≠ 0) (hKS : K + ∑ j : ι, w j ≠ 0) :
    smMatrixInv K w * smMatrix K w = 1 := by
  set S : 𝕜 := ∑ j : ι, w j
  have hdot : dotProduct w (onesVec : ι → 𝕜) = S := by
    simp [dotProduct, onesVec, S]
  have hcoef : K⁻¹ - (K + S)⁻¹ - (K + S)⁻¹ * K⁻¹ * S = 0 := by
    field_simp [hK, hKS]
    ring
  unfold smMatrix smMatrixInv
  rw [sub_mul, mul_add, mul_add, one_mul, one_mul, mul_one,
      Matrix.smul_mul, Matrix.mul_smul,
      vecMulVec_mul_vecMulVec, hdot, smul_smul, smul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  change (1 : Matrix ι ι 𝕜) i j + K⁻¹ * Matrix.vecMulVec onesVec w i j -
      ((K + S)⁻¹ * Matrix.vecMulVec onesVec w i j +
        (K + S)⁻¹ * K⁻¹ * S * Matrix.vecMulVec onesVec w i j) =
    (1 : Matrix ι ι 𝕜) i j
  linear_combination hcoef * Matrix.vecMulVec onesVec w i j

/-- Exact matrix inverse formula `(I + K⁻¹ • 1 wᵀ)⁻¹ = I - (K + S)⁻¹ • 1 wᵀ`. -/
theorem smMatrix_inv_eq {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Field 𝕜]
    {K : 𝕜} {w : ι → 𝕜} (hK : K ≠ 0) (hKS : K + ∑ j : ι, w j ≠ 0) :
    (smMatrix K w)⁻¹ = smMatrixInv K w :=
  Matrix.inv_eq_right_inv (smMatrix_mul_smMatrixInv hK hKS)

/-! ### Part 2: Exact Cancellation & Similarity of the Clone-Reduced Matrix `C_K` -/

/-- The unreduced clone-coupled matrix `I + c • M_eff + K⁻¹ • 1 wᵀ`. -/
def rawCloneMatrix {ι 𝕜 : Type*} [DecidableEq ι] [Field 𝕜]
    (c K : 𝕜) (w : ι → 𝕜) (M_eff : Matrix ι ι 𝕜) : Matrix ι ι 𝕜 :=
  1 + c • M_eff + K⁻¹ • Matrix.vecMulVec onesVec w

/-- The effective finite-`K` rank-one perturbed matrix
`M_K := M_eff - (K + S)⁻¹ • (1 wᵀ * M_eff)`. -/
def effectivePerturbedMatrix {ι 𝕜 : Type*} [Fintype ι] [Field 𝕜]
    (K : 𝕜) (w : ι → 𝕜) (M_eff : Matrix ι ι 𝕜) : Matrix ι ι 𝕜 :=
  M_eff - (K + ∑ j : ι, w j)⁻¹ • (Matrix.vecMulVec onesVec w * M_eff)

/-- **Lemma 2.5.1 (Exact Cancellation Identity)**:
Left-multiplying `I + c • M_eff + K⁻¹ • 1 wᵀ` by `(I + K⁻¹ • 1 wᵀ)⁻¹ = I - (K + S)⁻¹ • 1 wᵀ`
cancels the `K⁻¹ • 1 wᵀ` term identically and yields `I + c • M_K`. -/
theorem shermanMorrison_exact_cancellation {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Field 𝕜]
    {c K : 𝕜} {w : ι → 𝕜} (hK : K ≠ 0) (hKS : K + ∑ j : ι, w j ≠ 0)
    (M_eff : Matrix ι ι 𝕜) :
    smMatrixInv K w * rawCloneMatrix c K w M_eff =
      1 + c • effectivePerturbedMatrix K w M_eff := by
  have hraw : rawCloneMatrix c K w M_eff = smMatrix K w + c • M_eff := by
    unfold rawCloneMatrix smMatrix
    abel
  rw [hraw, mul_add, smMatrixInv_mul_smMatrix hK hKS, Matrix.mul_smul]
  congr 1
  congr 1
  unfold smMatrixInv effectivePerturbedMatrix
  rw [sub_mul, one_mul, Matrix.smul_mul]

/-- The symmetric orthonormal-basis Gram matrix `L_Kᵀ L_K = I + K⁻¹ s sᵀ`, where `w i = (s i)^2`. -/
def orthonormalGram {ι 𝕜 : Type*} [DecidableEq ι] [Field 𝕜] (K : 𝕜) (s : ι → 𝕜) : Matrix ι ι 𝕜 :=
  1 + K⁻¹ • Matrix.vecMulVec s s

/-- Closed-form inverse of `orthonormalGram K s`: `I - (K + ∑ j, (s j)^2)⁻¹ s sᵀ`. -/
def orthonormalGramInv {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Field 𝕜]
    (K : 𝕜) (s : ι → 𝕜) : Matrix ι ι 𝕜 :=
  1 - (K + ∑ j : ι, s j ^ 2)⁻¹ • Matrix.vecMulVec s s

/-- Diagonal conjugation maps `L_Kᵀ L_K = I + K⁻¹ s sᵀ` to `I + K⁻¹ 1 wᵀ` (`w i = (s i)^2`). -/
lemma orthonormalGram_conj_eq_smMatrix {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Field 𝕜]
    {K : 𝕜} {s : ι → 𝕜} (hs : ∀ i, s i ≠ 0) :
    Matrix.diagonal (fun i => (s i)⁻¹) * orthonormalGram K s * Matrix.diagonal s =
      smMatrix K (fun i => s i ^ 2) := by
  unfold orthonormalGram smMatrix
  rw [mul_add, add_mul, mul_one, Matrix.diagonal_mul_diagonal]
  have hdiag1 : Matrix.diagonal (fun i => (s i)⁻¹ * s i) = (1 : Matrix ι ι 𝕜) := by
    ext i j
    by_cases h : i = j
    · subst h; simp [inv_mul_cancel₀ (hs i)]
    · simp [h]
  rw [hdiag1, Matrix.mul_smul, Matrix.smul_mul, diagonal_mul_vecMulVec_mul_diagonal]
  congr 2
  ext i j
  simp [Matrix.vecMulVec_apply, onesVec, inv_mul_cancel₀ (hs i), sq]

/-- Diagonal conjugation maps `(L_Kᵀ L_K)⁻¹` to `smMatrixInv K (fun i => s i ^ 2)`. -/
lemma orthonormalGramInv_conj_eq_smMatrixInv {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Field 𝕜]
    {K : 𝕜} {s : ι → 𝕜} (hs : ∀ i, s i ≠ 0) :
    Matrix.diagonal (fun i => (s i)⁻¹) * orthonormalGramInv K s * Matrix.diagonal s =
      smMatrixInv K (fun i => s i ^ 2) := by
  unfold orthonormalGramInv smMatrixInv
  rw [mul_sub, sub_mul, mul_one, Matrix.diagonal_mul_diagonal]
  have hdiag1 : Matrix.diagonal (fun i => (s i)⁻¹ * s i) = (1 : Matrix ι ι 𝕜) := by
    ext i j
    by_cases h : i = j
    · subst h; simp [inv_mul_cancel₀ (hs i)]
    · simp [h]
  rw [hdiag1, Matrix.mul_smul, Matrix.smul_mul, diagonal_mul_vecMulVec_mul_diagonal]
  congr 2
  ext i j
  simp [Matrix.vecMulVec_apply, onesVec, inv_mul_cancel₀ (hs i), sq]

/-- Exact inverse verification for `orthonormalGram K s`. -/
theorem orthonormalGram_mul_inv {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Field 𝕜]
    {K : 𝕜} {s : ι → 𝕜} (hK : K ≠ 0) (hKS : K + ∑ j : ι, s j ^ 2 ≠ 0) :
    orthonormalGram K s * orthonormalGramInv K s = 1 := by
  set S : 𝕜 := ∑ j : ι, s j ^ 2
  have hdot : dotProduct s s = S := by
    simp [dotProduct, sq, S]
  have hcoef : K⁻¹ - (K + S)⁻¹ - K⁻¹ * (K + S)⁻¹ * S = 0 := by
    field_simp [hK, hKS]
    ring
  unfold orthonormalGram orthonormalGramInv
  rw [add_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one,
      Matrix.smul_mul, Matrix.mul_smul,
      vecMulVec_mul_vecMulVec, hdot, smul_smul, smul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  change (1 : Matrix ι ι 𝕜) i j - (K + S)⁻¹ * Matrix.vecMulVec s s i j +
      (K⁻¹ * Matrix.vecMulVec s s i j -
        K⁻¹ * (K + S)⁻¹ * S * Matrix.vecMulVec s s i j) =
    (1 : Matrix ι ι 𝕜) i j
  linear_combination hcoef * Matrix.vecMulVec s s i j

/-- The orthonormal-basis reduced clone matrix
`C_K := (L_Kᵀ L_K)⁻¹ (L_Kᵀ L_K + c D_s M_eff D_s⁻¹)`. -/
def reducedCloneMatrix {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Field 𝕜]
    (c K : 𝕜) (s : ι → 𝕜) (M_eff : Matrix ι ι 𝕜) : Matrix ι ι 𝕜 :=
  orthonormalGramInv K s *
    (orthonormalGram K s +
      c • (Matrix.diagonal s * M_eff * Matrix.diagonal (fun i => (s i)⁻¹)))

/-- **Lemma 2.5.1 (Exact Diagonal Similarity)**:
Conjugating `C_K = reducedCloneMatrix c K s M_eff` by `D_s⁻¹ (·) D_s` produces
`I + c • M_K` identically (with `w i = (s i)^2`). -/
theorem reducedCloneMatrix_similar_effectivePerturbed
    {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Field 𝕜]
    {c K : 𝕜} {s : ι → 𝕜} (hs : ∀ i, s i ≠ 0)
    (hK : K ≠ 0) (hKS : K + ∑ j : ι, s j ^ 2 ≠ 0)
    (M_eff : Matrix ι ι 𝕜) :
    Matrix.diagonal (fun i => (s i)⁻¹) * reducedCloneMatrix c K s M_eff * Matrix.diagonal s =
      1 + c • effectivePerturbedMatrix K (fun i => s i ^ 2) M_eff := by
  set D : Matrix ι ι 𝕜 := Matrix.diagonal s
  set Dinv : Matrix ι ι 𝕜 := Matrix.diagonal (fun i => (s i)⁻¹)
  have hDDinv : D * Dinv = 1 := by
    ext i j
    by_cases h : i = j
    · subst h; simp [D, Dinv, mul_inv_cancel₀ (hs i)]
    · simp [D, Dinv, h]
  have hDinvD : Dinv * D = 1 := by
    ext i j
    by_cases h : i = j
    · subst h; simp [D, Dinv, inv_mul_cancel₀ (hs i)]
    · simp [D, Dinv, h]
  have hinner :
      Dinv * (orthonormalGram K s + c • (D * M_eff * Dinv)) * D =
        rawCloneMatrix c K (fun i => s i ^ 2) M_eff := by
    rw [mul_add, add_mul, orthonormalGram_conj_eq_smMatrix hs,
        Matrix.mul_smul, Matrix.smul_mul]
    have hM : Dinv * (D * M_eff * Dinv) * D = M_eff := by
      calc Dinv * (D * M_eff * Dinv) * D
          = (Dinv * D) * M_eff * (Dinv * D) := by simp [Matrix.mul_assoc]
        _ = 1 * M_eff * 1 := by rw [hDinvD]
        _ = M_eff := by simp
    rw [hM]
    unfold smMatrix rawCloneMatrix
    abel
  calc Dinv * reducedCloneMatrix c K s M_eff * D
      = (Dinv * orthonormalGramInv K s * D) *
          (Dinv * (orthonormalGram K s + c • (D * M_eff * Dinv)) * D) := by
        unfold reducedCloneMatrix
        calc Dinv * (orthonormalGramInv K s * (orthonormalGram K s + c • (D * M_eff * Dinv))) * D
            = Dinv * orthonormalGramInv K s * 1 *
                (orthonormalGram K s + c • (D * M_eff * Dinv)) * D := by
              simp [Matrix.mul_assoc]
          _ = Dinv * orthonormalGramInv K s * (D * Dinv) *
                (orthonormalGram K s + c • (D * M_eff * Dinv)) * D := by
              rw [hDDinv]
          _ = (Dinv * orthonormalGramInv K s * D) *
                (Dinv * (orthonormalGram K s + c • (D * M_eff * Dinv)) * D) := by
              simp [Matrix.mul_assoc]
    _ = smMatrixInv K (fun i => s i ^ 2) * rawCloneMatrix c K (fun i => s i ^ 2) M_eff := by
        rw [orthonormalGramInv_conj_eq_smMatrixInv hs, hinner]
    _ = 1 + c • effectivePerturbedMatrix K (fun i => s i ^ 2) M_eff :=
        shermanMorrison_exact_cancellation hK hKS M_eff

/-- **Characteristic Polynomial Equality for `C_K`**:
`C_K` and `I + c • M_K` have the exact same characteristic polynomial. -/
theorem reducedCloneMatrix_charpoly_eq
    {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Field 𝕜]
    {c K : 𝕜} {s : ι → 𝕜} (hs : ∀ i, s i ≠ 0)
    (hK : K ≠ 0) (hKS : K + ∑ j : ι, s j ^ 2 ≠ 0)
    (M_eff : Matrix ι ι 𝕜) :
    (reducedCloneMatrix c K s M_eff).charpoly =
      (1 + c • effectivePerturbedMatrix K (fun i => s i ^ 2) M_eff).charpoly := by
  rw [← reducedCloneMatrix_similar_effectivePerturbed hs hK hKS M_eff]
  have hDDinv : Matrix.diagonal s * Matrix.diagonal (fun i => (s i)⁻¹) = (1 : Matrix ι ι 𝕜) := by
    ext i j
    by_cases h : i = j
    · subst h; simp [mul_inv_cancel₀ (hs i)]
    · simp [h]
  calc (reducedCloneMatrix c K s M_eff).charpoly
      = (1 * reducedCloneMatrix c K s M_eff).charpoly := by simp
    _ = ((Matrix.diagonal s * Matrix.diagonal (fun i => (s i)⁻¹)) *
          reducedCloneMatrix c K s M_eff).charpoly := by rw [hDDinv]
    _ = (Matrix.diagonal s * (Matrix.diagonal (fun i => (s i)⁻¹) *
          reducedCloneMatrix c K s M_eff)).charpoly := by rw [Matrix.mul_assoc]
    _ = (Matrix.diagonal (fun i => (s i)⁻¹) * reducedCloneMatrix c K s M_eff *
          Matrix.diagonal s).charpoly := Matrix.charpoly_mul_comm _ _

/-! ### Part 3: Matrix Determinant Lemma & Exact Finite-`K` Boundary-Crossing Determinant Formula -/

/-- Rank-one Matrix Determinant Lemma: `det (I + u vᵀ) = 1 + v ⬝ᵥ u`. -/
theorem det_one_add_vecMulVec {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [CommRing 𝕜]
    (u v : ι → 𝕜) :
    (1 + Matrix.vecMulVec u v).det = 1 + dotProduct v u := by
  have hrep : Matrix.vecMulVec u v = Matrix.replicateCol Unit u * Matrix.replicateRow Unit v := by
    ext i j
    simp [Matrix.vecMulVec_apply, Matrix.mul_apply]
  rw [hrep]
  exact Matrix.det_one_add_replicateCol_mul_replicateRow u v

/-- **Lemma 2.5.2 (Exact Determinant Factorization for `λ I - M_K`)**:
For any scalar `lam : 𝕜` where `(lam • 1 - M_eff)` has right inverse `R`,
`det (lam • 1 - M_K) = det (lam • 1 - M_eff) * ((K + lam * (w ⬝ᵥ (R *ᵥ 1))) / (K + S))`. -/
theorem det_sub_effectivePerturbedMatrix {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Field 𝕜]
    {K lam : 𝕜} {w : ι → 𝕜} (hKS : K + ∑ j : ι, w j ≠ 0)
    (M_eff R : Matrix ι ι 𝕜) (hR : (lam • (1 : Matrix ι ι 𝕜) - M_eff) * R = 1) :
    (lam • (1 : Matrix ι ι 𝕜) - effectivePerturbedMatrix K w M_eff).det =
      (lam • (1 : Matrix ι ι 𝕜) - M_eff).det *
        ((K + lam * dotProduct w (R *ᵥ onesVec)) / (K + ∑ j : ι, w j)) := by
  set S : 𝕜 := ∑ j : ι, w j
  have hMR : M_eff * R = lam • R - 1 := by
    have h1 : lam • R - M_eff * R = 1 := by
      simpa [sub_mul, Matrix.smul_mul, one_mul] using hR
    calc M_eff * R = lam • R - (lam • R - M_eff * R) := by abel
      _ = lam • R - 1 := by rw [h1]
  have hprod :
      (lam • (1 : Matrix ι ι 𝕜) - effectivePerturbedMatrix K w M_eff) * R =
        1 + Matrix.vecMulVec onesVec ((K + S)⁻¹ • (w ᵥ* (M_eff * R))) := by
    have hsplit :
        lam • (1 : Matrix ι ι 𝕜) - effectivePerturbedMatrix K w M_eff =
          (lam • 1 - M_eff) + (K + S)⁻¹ • (Matrix.vecMulVec onesVec w * M_eff) := by
      unfold effectivePerturbedMatrix
      abel
    rw [hsplit, add_mul, hR, Matrix.smul_mul, Matrix.mul_assoc, vecMulVec_mul_matrix]
    congr 1
    ext i j
    simp [Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, mul_left_comm]
  have hdet_prod :
      (lam • (1 : Matrix ι ι 𝕜) - effectivePerturbedMatrix K w M_eff).det * R.det =
        (K + lam * dotProduct w (R *ᵥ onesVec)) / (K + S) := by
    rw [← Matrix.det_mul, hprod, det_one_add_vecMulVec]
    have hdot_eval :
        dotProduct ((K + S)⁻¹ • (w ᵥ* (M_eff * R))) onesVec =
          (K + S)⁻¹ * (lam * dotProduct w (R *ᵥ onesVec) - S) := by
      rw [smul_dotProduct, ← Matrix.dotProduct_mulVec]
      congr 1
      rw [hMR, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_sub, dotProduct_smul, smul_eq_mul]
      have hS : dotProduct w (onesVec : ι → 𝕜) = S := by
        simp [dotProduct, onesVec, S]
      rw [hS]
    rw [hdot_eval]
    field_simp [hKS]
    ring
  have hdet_R : (lam • (1 : Matrix ι ι 𝕜) - M_eff).det * R.det = 1 := by
    rw [← Matrix.det_mul, hR, Matrix.det_one]
  calc (lam • (1 : Matrix ι ι 𝕜) - effectivePerturbedMatrix K w M_eff).det
      = (lam • (1 : Matrix ι ι 𝕜) - effectivePerturbedMatrix K w M_eff).det *
          ((lam • (1 : Matrix ι ι 𝕜) - M_eff).det * R.det) := by rw [hdet_R, mul_one]
    _ = (lam • (1 : Matrix ι ι 𝕜) - M_eff).det *
          ((lam • (1 : Matrix ι ι 𝕜) - effectivePerturbedMatrix K w M_eff).det * R.det) := by
        ring
    _ = (lam • (1 : Matrix ι ι 𝕜) - M_eff).det *
          ((K + lam * dotProduct w (R *ᵥ onesVec)) / (K + S)) := by rw [hdet_prod]

end CTLN
