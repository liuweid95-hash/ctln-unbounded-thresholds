import CTLN.Defs
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma

/-!
# Lemma 2.1: Weighted Clique Blow-Up Quotient Reduction

This file formalizes Lemma 2.1 of
*Unbounded Parameter Thresholds for Non-Clique Stable Fixed Points in CTLNs* (Weida Liu, 2026).

Given an `m × m` non-edge matrix `N₀` and positive integer cluster weights `w : Fin m → ℕ`,
let `n = ∑ c, w c` and let `G(N₀, w)` be the `n`-vertex blow-up directed graph obtained by
replacing each class `c` with an internal clique of size `w c`.

We prove:
1. **Exact Characteristic Polynomial Factorization** (`blowup_charpoly_rat`, `blowup_charpoly_complex`):
   `charpoly (I_n - W) = (X - C ε) ^ (n - m) * charpoly M_quot`.
2. **Transverse Eigenspace** (`ctlnMatrix_blowup_transverse`, `transverse_finrank`):
   On the `(n - m)`-dimensional transverse subspace `ker(Pᵀ)` of vectors summing to `0` within
   each cluster, `I_n - W` acts as scalar multiplication by `+ε`.
3. **Spectral Reduction** (`blowup_eigenvalue_dichotomy`, `blowup_positiveStable_iff`):
   Every complex eigenvalue of `I_n - W` is either `+ε` or an eigenvalue of `M_quot`.
   Hence for `ε > 0`, `PositiveStable (I_n - W) ↔ PositiveStable M_quot`.
4. **Positivity Lifting & Cluster-Constancy** (`blowup_fullSupportPositive_iff`,
   `blowup_fixedPoint_clusterConstant`):
   `FullSupportPositive (I_n - W) ↔ FullSupportPositive M_quot`, and when `ε ≠ 0` every
   fixed point of `I_n - W` is automatically cluster-constant.
5. **Non-Clique Preservation** (`blowup_isNonEdgeMatrix`) and a unified witness-lifting theorem
   (`blowup_witness_of_quotient`).
-/

namespace CTLN

open Matrix BigOperators Polynomial

/-- Total number of neurons `n = ∑ c, w c` in a weighted clique blow-up. -/
def blowupSize {m : ℕ} (w : Fin m → ℕ) : ℕ :=
  ∑ c : Fin m, w c

/-- Canonical equivalence between `(Σ c : Fin m, Fin (w c))` and `Fin (blowupSize w)`. -/
noncomputable def blowupEquiv {m : ℕ} (w : Fin m → ℕ) :
    (Σ c : Fin m, Fin (w c)) ≃ Fin (blowupSize w) :=
  Fintype.equivFinOfCardEq (by simp [blowupSize])

/-- Canonical cluster assignment `Fin (blowupSize w) → Fin m` whose `c`-th fiber has size `w c`. -/
noncomputable def blowupClass {m : ℕ} (w : Fin m → ℕ) : Fin (blowupSize w) → Fin m :=
  fun u => ((blowupEquiv w).symm u).1

/-- Each cluster `c` in the canonical blow-up has exact cardinality `w c`. -/
theorem blowupClass_card {m : ℕ} (w : Fin m → ℕ) (c : Fin m) :
    (Finset.univ.filter fun u : Fin (blowupSize w) => blowupClass w u = c).card = w c := by
  let emb : Fin (w c) ↪ Fin (blowupSize w) :=
    ⟨fun x => blowupEquiv w ⟨c, x⟩, fun x y hxy => by
      have h := (blowupEquiv w).injective hxy
      exact eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩
  have hset :
      (Finset.univ.filter fun u : Fin (blowupSize w) => blowupClass w u = c) =
        Finset.univ.map emb := by
    ext u
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · intro h
      have hc : ((blowupEquiv w).symm u).1 = c := (Finset.mem_filter.mp h).2
      cases hsu : (blowupEquiv w).symm u with
      | mk c' x =>
        rw [hsu] at hc
        subst hc
        refine ⟨x, ?_⟩
        change blowupEquiv w ⟨c', x⟩ = u
        rw [← hsu]
        exact (blowupEquiv w).apply_symm_apply u
    · rintro ⟨x, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change ((blowupEquiv w).symm (blowupEquiv w ⟨c, x⟩)).1 = c
      simp
  rw [hset, Finset.card_map, Finset.card_fin]

/-- The `n × n` blow-up non-edge matrix induced by `N₀` and cluster assignment `cls`.
Distinct vertices in the same cluster have `N_full u v = N₀ c c = 0`, forming internal cliques. -/
def blowupNonEdge {n m : ℕ} (N₀ : Matrix (Fin m) (Fin m) ℚ) (cls : Fin n → Fin m) :
    Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun u v => N₀ (cls u) (cls v)

/-- The `m × m` quotient matrix
`M_quot(ε, δ) = ε I_m + (1 - ε) 1_m wᵀ + (δ + ε) N₀ diag(w)`. -/
def quotientMatrix {m : ℕ} (N₀ : Matrix (Fin m) (Fin m) ℚ) (w : Fin m → ℕ) (ε δ : ℚ) :
    Matrix (Fin m) (Fin m) ℚ :=
  ε • (1 : Matrix (Fin m) (Fin m) ℚ) +
  (1 - ε) • Matrix.of (fun _ j => (w j : ℚ)) +
  (δ + ε) • (N₀ * Matrix.diagonal (fun j => (w j : ℚ)))

/-- Entrywise formula for `quotientMatrix`, matching Equation (3) and `verify_all_witnesses.py`. -/
lemma quotientMatrix_apply {m : ℕ} (N₀ : Matrix (Fin m) (Fin m) ℚ) (w : Fin m → ℕ)
    (ε δ : ℚ) (i j : Fin m) :
    quotientMatrix N₀ w ε δ i j =
      (if i = j then ε else 0) + (1 - ε) * (w j : ℚ) + (δ + ε) * N₀ i j * (w j : ℚ) := by
  simp only [quotientMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.of_apply, Matrix.mul_diagonal, smul_eq_mul]
  split_ifs <;> ring

/-- Kernel-friendly entrywise representation of `quotientMatrix` (avoids `Finset.sum` in `decide`). -/
def quotientMatrixFast {m : ℕ} (N₀ : Matrix (Fin m) (Fin m) ℚ) (w : Fin m → ℕ) (ε δ : ℚ) :
    Matrix (Fin m) (Fin m) ℚ :=
  Matrix.of fun i j =>
    (if i = j then ε else 0) + (1 - ε) * (w j : ℚ) + (δ + ε) * N₀ i j * (w j : ℚ)

lemma quotientMatrix_eq_fast {m : ℕ} (N₀ : Matrix (Fin m) (Fin m) ℚ) (w : Fin m → ℕ) (ε δ : ℚ) :
    quotientMatrix N₀ w ε δ = quotientMatrixFast N₀ w ε δ := by
  ext i j
  exact quotientMatrix_apply N₀ w ε δ i j

/-- Cluster indicator matrix `P ∈ {0, 1}^{n × m}` with `P u c = 1` iff `cls u = c`. -/
def clusterIndicator {n m : ℕ} (cls : Fin n → Fin m) : Matrix (Fin n) (Fin m) ℚ :=
  Matrix.of fun u c => if cls u = c then 1 else 0

/-- Cluster averaging matrix `R = diag(w)⁻¹ Pᵀ ∈ ℚ^{m × n}`. -/
def clusterAverage {n m : ℕ} (cls : Fin n → Fin m) (w : Fin m → ℕ) : Matrix (Fin m) (Fin n) ℚ :=
  Matrix.diagonal (fun c => (w c : ℚ)⁻¹) * (clusterIndicator cls)ᵀ

section BlowupIdentities

variable {n m : ℕ} (N₀ : Matrix (Fin m) (Fin m) ℚ) (cls : Fin n → Fin m) (w : Fin m → ℕ)

/-- If every cluster `c` has size `w c`, then `∑ c, w c = n`. -/
lemma sum_weights_eq_n (hcard : ∀ c : Fin m, (Finset.univ.filter fun u => cls u = c).card = w c) :
    ∑ c : Fin m, w c = n := by
  have hpart :
      ∑ c : Fin m, (Finset.univ.filter fun u : Fin n => cls u = c).card =
        (Finset.univ : Finset (Fin n)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext u
      simp
    · intro c₁ _ c₂ _ hne
      show Disjoint (Finset.univ.filter fun u => cls u = c₁)
        (Finset.univ.filter fun u => cls u = c₂)
      rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      exact hne ((Finset.mem_filter.mp hu₁).2.symm.trans (Finset.mem_filter.mp hu₂).2)
  simpa [hcard] using hpart

/-- Positive cluster weights imply `m ≤ n`. -/
lemma classes_le_neurons (hw : ∀ c : Fin m, 0 < w c)
    (hcard : ∀ c : Fin m, (Finset.univ.filter fun u => cls u = c).card = w c) :
    m ≤ n := by
  have h1 : m = ∑ _c : Fin m, 1 := by simp
  rw [h1, ← sum_weights_eq_n cls w hcard]
  exact Finset.sum_le_sum fun c _ => hw c

/-- Positive cluster weights imply `cls` is surjective. -/
lemma cls_surjective (hw : ∀ c : Fin m, 0 < w c)
    (hcard : ∀ c : Fin m, (Finset.univ.filter fun u => cls u = c).card = w c) :
    Function.Surjective cls := by
  intro c
  have hpos : 0 < (Finset.univ.filter fun u => cls u = c).card := by
    rw [hcard c]; exact hw c
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
  exact ⟨u, (Finset.mem_filter.mp hu).2⟩

/-- Non-clique property lifts from `N₀` to the blow-up `blowupNonEdge N₀ cls`. -/
theorem blowup_isNonEdgeMatrix (hw : ∀ c : Fin m, 0 < w c)
    (hcard : ∀ c : Fin m, (Finset.univ.filter fun u => cls u = c).card = w c)
    (hN₀ : IsNonEdgeMatrix N₀) :
    IsNonEdgeMatrix (blowupNonEdge N₀ cls) := by
  obtain ⟨hdiag, h01, i₀, j₀, hij⟩ := hN₀
  have hsurj := cls_surjective cls w hw hcard
  obtain ⟨u₀, hu₀⟩ := hsurj i₀
  obtain ⟨v₀, hv₀⟩ := hsurj j₀
  refine ⟨fun u => hdiag (cls u), fun u v => h01 (cls u) (cls v), ?_⟩
  exact ⟨u₀, v₀, by simp [blowupNonEdge, hu₀, hv₀, hij]⟩

/-- `Pᵀ * P = diag(w)`. -/
lemma clusterIndicator_transpose_mul_self
    (hcard : ∀ c : Fin m, (Finset.univ.filter fun u => cls u = c).card = w c) :
    (clusterIndicator cls)ᵀ * clusterIndicator cls = Matrix.diagonal (fun c => (w c : ℚ)) := by
  ext c₁ c₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, clusterIndicator, Matrix.of_apply,
    Matrix.diagonal]
  by_cases h : c₁ = c₂
  · subst h
    have hterm : ∀ u : Fin n,
        (if cls u = c₁ then (1 : ℚ) else 0) * (if cls u = c₁ then 1 else 0) =
          if cls u = c₁ then 1 else 0 := by
      intro u; split_ifs <;> norm_num
    simp_rw [hterm]
    simp only [↓reduceIte]
    rw [Finset.sum_boole, hcard c₁]
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun u _ => ?_
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) h
    · simp
    · simp
    · simp

/-- `R * P = I_m`. -/
lemma clusterAverage_mul_indicator (hw : ∀ c : Fin m, 0 < w c)
    (hcard : ∀ c : Fin m, (Finset.univ.filter fun u => cls u = c).card = w c) :
    clusterAverage cls w * clusterIndicator cls = 1 := by
  unfold clusterAverage
  rw [Matrix.mul_assoc, clusterIndicator_transpose_mul_self cls w hcard, Matrix.diagonal_mul_diagonal]
  ext c₁ c₂
  by_cases h : c₁ = c₂
  · subst h
    have hne : (w c₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hw c₁))
    simp [Matrix.diagonal, hne]
  · simp [Matrix.diagonal, h]

/-- `P *ᵥ y` is the cluster-constant lift `u ↦ y (cls u)`. -/
lemma clusterIndicator_mulVec (y : Fin m → ℚ) :
    (clusterIndicator cls).mulVec y = fun u => y (cls u) := by
  ext u
  simp [Matrix.mulVec, dotProduct, clusterIndicator]

/-- `P * N₀ * Pᵀ = blowupNonEdge N₀ cls`. -/
lemma blowupNonEdge_eq_indicator_mul :
    blowupNonEdge N₀ cls = clusterIndicator cls * N₀ * (clusterIndicator cls)ᵀ := by
  ext u v
  simp [blowupNonEdge, Matrix.mul_apply, clusterIndicator]

/-- `J_n = P * J_m * Pᵀ`. -/
lemma allOnesMatrix_eq_indicator_mul :
    allOnesMatrix n = clusterIndicator cls * allOnesMatrix m * (clusterIndicator cls)ᵀ := by
  simpa [blowupNonEdge, allOnesMatrix] using
    blowupNonEdge_eq_indicator_mul (allOnesMatrix m) cls

/-- `J_m * diag(w) = fun _ j => (w j : ℚ)`. -/
lemma allOnes_mul_diagonal_w :
    allOnesMatrix m * Matrix.diagonal (fun j => (w j : ℚ)) = Matrix.of (fun _ j => (w j : ℚ)) := by
  ext i j
  simp [allOnesMatrix, Matrix.mul_diagonal]

/-- Factorized form of `M_full - ε I_n` as `P * K * Pᵀ`. -/
lemma ctlnMatrix_blowup_sub_eps (ε δ : ℚ) :
    ctlnMatrix (blowupNonEdge N₀ cls) ε δ - ε • (1 : Matrix (Fin n) (Fin n) ℚ) =
      clusterIndicator cls *
        (((1 - ε) • allOnesMatrix m + (δ + ε) • N₀) * (clusterIndicator cls)ᵀ) := by
  unfold ctlnMatrix
  rw [add_assoc, add_sub_cancel_left,
      allOnesMatrix_eq_indicator_mul cls, blowupNonEdge_eq_indicator_mul N₀ cls]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_smul]
  simp only [Matrix.mul_assoc]

/-- Factorized form of `M_quot - ε I_m` as `K * Pᵀ * P`. -/
lemma quotientMatrix_sub_eps (ε δ : ℚ)
    (hcard : ∀ c : Fin m, (Finset.univ.filter fun u => cls u = c).card = w c) :
    quotientMatrix N₀ w ε δ - ε • (1 : Matrix (Fin m) (Fin m) ℚ) =
      (((1 - ε) • allOnesMatrix m + (δ + ε) • N₀) * (clusterIndicator cls)ᵀ) *
        clusterIndicator cls := by
  unfold quotientMatrix
  rw [add_assoc, add_sub_cancel_left, Matrix.mul_assoc,
      clusterIndicator_transpose_mul_self cls w hcard,
      Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, allOnes_mul_diagonal_w]

/-- **Intertwining on `im(P)`**: `(I_n - W) * P = P * M_quot`. -/
theorem ctlnMatrix_blowup_mul_indicator (ε δ : ℚ)
    (hcard : ∀ c : Fin m, (Finset.univ.filter fun u => cls u = c).card = w c) :
    ctlnMatrix (blowupNonEdge N₀ cls) ε δ * clusterIndicator cls =
      clusterIndicator cls * quotientMatrix N₀ w ε δ := by
  have h1 := ctlnMatrix_blowup_sub_eps N₀ cls ε δ
  have h2 := quotientMatrix_sub_eps N₀ cls w ε δ hcard
  have hsub :
      (ctlnMatrix (blowupNonEdge N₀ cls) ε δ - ε • 1) * clusterIndicator cls =
        clusterIndicator cls * (quotientMatrix N₀ w ε δ - ε • 1) := by
    rw [h1, h2, Matrix.mul_assoc]
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one] at hsub
  exact sub_left_inj.mp hsub

/-- **Intertwining with cluster average `R`**: `R * (I_n - W) = M_quot * R`. -/
theorem clusterAverage_mul_ctlnMatrix_blowup (ε δ : ℚ) (hw : ∀ c : Fin m, 0 < w c)
    (hcard : ∀ c : Fin m, (Finset.univ.filter fun u => cls u = c).card = w c) :
    clusterAverage cls w * ctlnMatrix (blowupNonEdge N₀ cls) ε δ =
      quotientMatrix N₀ w ε δ * clusterAverage cls w := by
  have hRP : clusterAverage cls w * clusterIndicator cls = 1 :=
    clusterAverage_mul_indicator cls w hw hcard
  have h1 := ctlnMatrix_blowup_sub_eps N₀ cls ε δ
  have h2 := quotientMatrix_sub_eps N₀ cls w ε δ hcard
  have hsub :
      clusterAverage cls w * (ctlnMatrix (blowupNonEdge N₀ cls) ε δ - ε • 1) =
        (quotientMatrix N₀ w ε δ - ε • 1) * clusterAverage cls w := by
    rw [h1, ← Matrix.mul_assoc, hRP, Matrix.one_mul, h2]
    unfold clusterAverage
    have hD : (clusterIndicator cls)ᵀ * clusterIndicator cls *
        Matrix.diagonal (fun c => (w c : ℚ)⁻¹) = 1 := by
      rw [clusterIndicator_transpose_mul_self cls w hcard, Matrix.diagonal_mul_diagonal]
      ext c₁ c₂
      by_cases h : c₁ = c₂
      · subst h
        have hne : (w c₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hw c₁))
        simp [Matrix.diagonal, hne]
      · simp [Matrix.diagonal, h]
    calc
      ((1 - ε) • allOnesMatrix m + (δ + ε) • N₀) * (clusterIndicator cls)ᵀ
          = ((1 - ε) • allOnesMatrix m + (δ + ε) • N₀) * 1 * (clusterIndicator cls)ᵀ := by
            rw [Matrix.mul_one]
      _ = ((1 - ε) • allOnesMatrix m + (δ + ε) • N₀) *
            ((clusterIndicator cls)ᵀ * clusterIndicator cls *
              Matrix.diagonal (fun c => (w c : ℚ)⁻¹)) * (clusterIndicator cls)ᵀ := by
            rw [hD]
      _ = (((1 - ε) • allOnesMatrix m + (δ + ε) • N₀) * (clusterIndicator cls)ᵀ *
            clusterIndicator cls) *
            (Matrix.diagonal (fun c => (w c : ℚ)⁻¹) * (clusterIndicator cls)ᵀ) := by
            simp only [Matrix.mul_assoc]
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul] at hsub
  exact sub_left_inj.mp hsub

/-- **Lemma 2.1 (Exact Characteristic Polynomial Factorization over `ℚ`)**:
`charpoly (I_n - W) = (X - C ε) ^ (n - m) * charpoly M_quot`. -/
theorem blowup_charpoly_rat (ε δ : ℚ) (hw : ∀ c : Fin m, 0 < w c)
    (hcard : ∀ c : Fin m, (Finset.univ.filter fun u => cls u = c).card = w c) :
    (ctlnMatrix (blowupNonEdge N₀ cls) ε δ).charpoly =
      (X - C ε) ^ (n - m) * (quotientMatrix N₀ w ε δ).charpoly := by
  set M_full := ctlnMatrix (blowupNonEdge N₀ cls) ε δ
  set M_quot := quotientMatrix N₀ w ε δ
  have hle : Fintype.card (Fin m) ≤ Fintype.card (Fin n) := by
    simpa using classes_le_neurons cls w hw hcard
  have hshift :
      (M_full - Matrix.scalar (Fin n) ε).charpoly =
        X ^ (n - m) * (M_quot - Matrix.scalar (Fin m) ε).charpoly := by
    have hsc_n : Matrix.scalar (Fin n) ε = ε • (1 : Matrix (Fin n) (Fin n) ℚ) := by
      ext i j; by_cases h : i = j <;> simp [Matrix.scalar_apply, h]
    have hsc_m : Matrix.scalar (Fin m) ε = ε • (1 : Matrix (Fin m) (Fin m) ℚ) := by
      ext i j; by_cases h : i = j <;> simp [Matrix.scalar_apply, h]
    rw [hsc_n, hsc_m, ctlnMatrix_blowup_sub_eps N₀ cls ε δ, quotientMatrix_sub_eps N₀ cls w ε δ hcard]
    simpa using Matrix.charpoly_mul_comm_of_le (clusterIndicator cls)
      (((1 - ε) • allOnesMatrix m + (δ + ε) • N₀) * (clusterIndicator cls)ᵀ) hle
  have hcomp_full :
      M_full.charpoly = (M_full - Matrix.scalar (Fin n) ε).charpoly.comp (X - C ε) := by
    rw [Matrix.charpoly_sub_scalar, Polynomial.comp_assoc]
    have hlin : (X + C ε).comp (X - C ε) = X := by
      simp [Polynomial.add_comp, Polynomial.C_comp]
    rw [hlin, Polynomial.comp_X]
  have hcomp_quot :
      M_quot.charpoly = (M_quot - Matrix.scalar (Fin m) ε).charpoly.comp (X - C ε) := by
    rw [Matrix.charpoly_sub_scalar, Polynomial.comp_assoc]
    have hlin : (X + C ε).comp (X - C ε) = X := by
      simp [Polynomial.add_comp, Polynomial.C_comp]
    rw [hlin, Polynomial.comp_X]
  rw [hcomp_full, hshift, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp, ← hcomp_quot]

/-- Mapping a rational matrix to `ℂ` commutes with taking its characteristic polynomial. -/
lemma charpoly_matToComplex {k : ℕ} (A : Matrix (Fin k) (Fin k) ℚ) :
    (matToComplex A).charpoly = A.charpoly.map (algebraMap ℚ ℂ) := by
  unfold Matrix.charpoly matToComplex
  have hdet := (Polynomial.mapRingHom (algebraMap ℚ ℂ)).map_det A.charmatrix
  change (A.map (algebraMap ℚ ℂ)).charmatrix.det =
    (Polynomial.mapRingHom (algebraMap ℚ ℂ)) A.charmatrix.det
  rw [hdet]
  congr 1
  ext i j
  by_cases h : i = j
  · subst h
    simp [Matrix.charmatrix, Matrix.scalar_apply]
  · simp [Matrix.charmatrix, Matrix.scalar_apply, h]

/-- **Lemma 2.1 (Exact Characteristic Polynomial Factorization over `ℂ`)**:
`charpoly (I_n - W)_ℂ = (X - C (ε : ℂ)) ^ (n - m) * charpoly (M_quot)_ℂ`. -/
theorem blowup_charpoly_complex (ε δ : ℚ) (hw : ∀ c : Fin m, 0 < w c)
    (hcard : ∀ c : Fin m, (Finset.univ.filter fun u => cls u = c).card = w c) :
    (matToComplex (ctlnMatrix (blowupNonEdge N₀ cls) ε δ)).charpoly =
      (X - C (ε : ℂ)) ^ (n - m) * (matToComplex (quotientMatrix N₀ w ε δ)).charpoly := by
  have hrat := blowup_charpoly_rat N₀ cls w ε δ hw hcard
  have hmap := congr_arg (Polynomial.map (algebraMap ℚ ℂ)) hrat
  rw [← charpoly_matToComplex, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C, ← charpoly_matToComplex] at hmap
  simpa using hmap

/-- **Transverse Action**: On `ker(Pᵀ)`, `I_n - W` acts as scalar multiplication by `+ε`. -/
theorem ctlnMatrix_blowup_transverse (ε δ : ℚ) {z : Fin n → ℂ}
    (hz : (matToComplex (clusterIndicator cls)ᵀ).mulVec z = 0) :
    (matToComplex (ctlnMatrix (blowupNonEdge N₀ cls) ε δ)).mulVec z = (ε : ℂ) • z := by
  have hsub := ctlnMatrix_blowup_sub_eps N₀ cls ε δ
  have hC :
      matToComplex (ctlnMatrix (blowupNonEdge N₀ cls) ε δ) -
        (ε : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) =
      matToComplex (clusterIndicator cls) *
        (matToComplex ((1 - ε) • allOnesMatrix m + (δ + ε) • N₀) *
          matToComplex (clusterIndicator cls)ᵀ) := by
    have h1 := congr_arg matToComplex hsub
    have hsubC :
        matToComplex (ctlnMatrix (blowupNonEdge N₀ cls) ε δ -
            ε • (1 : Matrix (Fin n) (Fin n) ℚ)) =
          matToComplex (ctlnMatrix (blowupNonEdge N₀ cls) ε δ) -
            (ε : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      ext i j
      by_cases h : i = j <;> simp [matToComplex, h]
    rw [hsubC, matToComplex_mul, matToComplex_mul] at h1
    exact h1
  have hzero :
      (matToComplex (ctlnMatrix (blowupNonEdge N₀ cls) ε δ) -
        (ε : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVec z = 0 := by
    rw [hC, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hz]
    simp
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hzero
  exact sub_eq_zero.mp hzero

/-- The transverse subspace `ker(Pᵀ)` has complex dimension exactly `n - m`. -/
theorem transverse_finrank (hw : ∀ c : Fin m, 0 < w c)
    (hcard : ∀ c : Fin m, (Finset.univ.filter fun u => cls u = c).card = w c) :
    Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin (matToComplex (clusterIndicator cls)ᵀ))) =
      n - m := by
  set f : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ) := Matrix.mulVecLin (matToComplex (clusterIndicator cls)ᵀ)
  have hsurj : Function.Surjective f := by
    intro y
    refine ⟨(matToComplex (clusterIndicator cls)).mulVec
      ((matToComplex (Matrix.diagonal (fun c => (w c : ℚ)⁻¹))).mulVec y), ?_⟩
    show (matToComplex (clusterIndicator cls)ᵀ).mulVec
      ((matToComplex (clusterIndicator cls)).mulVec
        ((matToComplex (Matrix.diagonal (fun c => (w c : ℚ)⁻¹))).mulVec y)) = y
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← matToComplex_mul, ← matToComplex_mul,
        clusterIndicator_transpose_mul_self cls w hcard, Matrix.diagonal_mul_diagonal]
    have h1 : Matrix.diagonal (fun c : Fin m => (w c : ℚ) * (w c : ℚ)⁻¹) = 1 := by
      ext c₁ c₂
      by_cases h : c₁ = c₂
      · subst h
        have hne : (w c₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hw c₁))
        simp [Matrix.diagonal, hne]
      · simp [Matrix.diagonal, h]
    rw [h1, matToComplex_one, Matrix.one_mulVec]
  have hrange : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrn
  omega

/-- **Lemma 2.1 (Part 1a - Eigenvalue Dichotomy)**:
Every complex eigenvalue `μ` of `I_n - W` is either `+ε` (transverse mode) or an eigenvalue
of `M_quot`. -/
theorem blowup_eigenvalue_dichotomy (ε δ : ℚ) (hw : ∀ c : Fin m, 0 < w c)
    (hcard : ∀ c : Fin m, (Finset.univ.filter fun u => cls u = c).card = w c)
    (μ : ℂ) (v : Fin n → ℂ) (hv : v ≠ 0)
    (hMv : (matToComplex (ctlnMatrix (blowupNonEdge N₀ cls) ε δ)).mulVec v = μ • v) :
    μ = (ε : ℂ) ∨
      ∃ y : Fin m → ℂ, y ≠ 0 ∧ (matToComplex (quotientMatrix N₀ w ε δ)).mulVec y = μ • y := by
  by_cases htrans : (matToComplex (clusterIndicator cls)ᵀ).mulVec v = 0
  · left
    have hεv := ctlnMatrix_blowup_transverse N₀ cls ε δ htrans
    rw [hMv] at hεv
    have hsub : (μ - (ε : ℂ)) • v = 0 := by
      rw [sub_smul, hεv, sub_self]
    rcases smul_eq_zero.mp hsub with h0 | hv0
    · exact sub_eq_zero.mp h0
    · exact absurd hv0 hv
  · right
    set y : Fin m → ℂ := (matToComplex (clusterAverage cls w)).mulVec v
    have hy_ne : y ≠ 0 := by
      intro hy0
      apply htrans
      have hDy : (matToComplex (Matrix.diagonal (fun c => (w c : ℚ)))).mulVec y = 0 := by
        rw [hy0, Matrix.mulVec_zero]
      have hmul :
          Matrix.diagonal (fun c => (w c : ℚ)) * clusterAverage cls w = (clusterIndicator cls)ᵀ := by
        unfold clusterAverage
        rw [← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
        have h1 : Matrix.diagonal (fun c : Fin m => (w c : ℚ) * (w c : ℚ)⁻¹) = 1 := by
          ext c₁ c₂
          by_cases h : c₁ = c₂
          · subst h
            have hne : (w c₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hw c₁))
            simp [Matrix.diagonal, hne]
          · simp [Matrix.diagonal, h]
        rw [h1, Matrix.one_mul]
      rw [Matrix.mulVec_mulVec, ← matToComplex_mul, hmul] at hDy
      exact hDy
    refine ⟨y, hy_ne, ?_⟩
    have hint := congr_arg matToComplex (clusterAverage_mul_ctlnMatrix_blowup N₀ cls w ε δ hw hcard)
    rw [matToComplex_mul, matToComplex_mul] at hint
    calc
      (matToComplex (quotientMatrix N₀ w ε δ)).mulVec y
          = (matToComplex (quotientMatrix N₀ w ε δ) * matToComplex (clusterAverage cls w)).mulVec v := by
            rw [Matrix.mulVec_mulVec]
      _ = (matToComplex (clusterAverage cls w) *
            matToComplex (ctlnMatrix (blowupNonEdge N₀ cls) ε δ)).mulVec v := by
            rw [← hint]
      _ = (matToComplex (clusterAverage cls w)).mulVec
            ((matToComplex (ctlnMatrix (blowupNonEdge N₀ cls) ε δ)).mulVec v) := by
            rw [Matrix.mulVec_mulVec]
      _ = (matToComplex (clusterAverage cls w)).mulVec (μ • v) := by rw [hMv]
      _ = μ • y := by rw [Matrix.mulVec_smul]

/-- **Lemma 2.1 (Part 1b - Spectral Stability Lifting)**:
For `ε > 0`, positive-stability of `M_quot` implies positive-stability of the full `n`-neuron
matrix `I_n - W`. -/
theorem blowup_positiveStable_of_quotient (ε δ : ℚ) (hε : 0 < ε) (hw : ∀ c : Fin m, 0 < w c)
    (hcard : ∀ c : Fin m, (Finset.univ.filter fun u => cls u = c).card = w c)
    (hstab : PositiveStable (quotientMatrix N₀ w ε δ)) :
    PositiveStable (ctlnMatrix (blowupNonEdge N₀ cls) ε δ) := by
  intro μ v hv hMv
  rcases blowup_eigenvalue_dichotomy N₀ cls w ε δ hw hcard μ v hv hMv with rfl | ⟨y, hy, hMy⟩
  · have : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
    simpa using this
  · exact hstab μ y hy hMy

/-- **Lemma 2.1 (Part 1c - Exact Spectral Stability Equivalence)**:
For `ε > 0`, `PositiveStable (I_n - W) ↔ PositiveStable M_quot`. -/
theorem blowup_positiveStable_iff (ε δ : ℚ) (hε : 0 < ε) (hw : ∀ c : Fin m, 0 < w c)
    (hcard : ∀ c : Fin m, (Finset.univ.filter fun u => cls u = c).card = w c) :
    PositiveStable (ctlnMatrix (blowupNonEdge N₀ cls) ε δ) ↔
      PositiveStable (quotientMatrix N₀ w ε δ) := by
  refine ⟨fun hfull μ y hy hMy => ?_, blowup_positiveStable_of_quotient N₀ cls w ε δ hε hw hcard⟩
  set v : Fin n → ℂ := (matToComplex (clusterIndicator cls)).mulVec y
  have hv : v ≠ 0 := by
    intro hv0
    apply hy
    have hRP := congr_arg matToComplex (clusterAverage_mul_indicator cls w hw hcard)
    rw [matToComplex_mul, matToComplex_one] at hRP
    calc
      y = (1 : Matrix (Fin m) (Fin m) ℂ).mulVec y := by rw [Matrix.one_mulVec]
      _ = (matToComplex (clusterAverage cls w) * matToComplex (clusterIndicator cls)).mulVec y := by
            rw [hRP]
      _ = (matToComplex (clusterAverage cls w)).mulVec v := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hv0, Matrix.mulVec_zero]
  have hMv : (matToComplex (ctlnMatrix (blowupNonEdge N₀ cls) ε δ)).mulVec v = μ • v := by
    have hint := congr_arg matToComplex (ctlnMatrix_blowup_mul_indicator N₀ cls w ε δ hcard)
    rw [matToComplex_mul, matToComplex_mul] at hint
    calc
      (matToComplex (ctlnMatrix (blowupNonEdge N₀ cls) ε δ)).mulVec v
          = (matToComplex (ctlnMatrix (blowupNonEdge N₀ cls) ε δ) *
              matToComplex (clusterIndicator cls)).mulVec y := by rw [Matrix.mulVec_mulVec]
      _ = (matToComplex (clusterIndicator cls) *
            matToComplex (quotientMatrix N₀ w ε δ)).mulVec y := by rw [hint]
      _ = (matToComplex (clusterIndicator cls)).mulVec
            ((matToComplex (quotientMatrix N₀ w ε δ)).mulVec y) := by rw [Matrix.mulVec_mulVec]
      _ = (matToComplex (clusterIndicator cls)).mulVec (μ • y) := by rw [hMy]
      _ = μ • v := by rw [Matrix.mulVec_smul]
  exact hfull μ v hv hMv

/-- **Lemma 2.1 (Part 2a - Exact Positivity Equivalence)**:
`I_n - W` admits a strictly positive fixed point iff `M_quot` does. -/
theorem blowup_fullSupportPositive_iff (ε δ : ℚ) (hw : ∀ c : Fin m, 0 < w c)
    (hcard : ∀ c : Fin m, (Finset.univ.filter fun u => cls u = c).card = w c) :
    FullSupportPositive (ctlnMatrix (blowupNonEdge N₀ cls) ε δ) ↔
      FullSupportPositive (quotientMatrix N₀ w ε δ) := by
  constructor
  · rintro ⟨x, hx_pos, hx_eq⟩
    set y : Fin m → ℚ := (clusterAverage cls w).mulVec x
    refine ⟨y, ?_, ?_⟩
    · intro c
      have hyc :
          y c = (w c : ℚ)⁻¹ * ∑ u ∈ Finset.univ.filter (fun u => cls u = c), x u := by
        have h1 : y = (Matrix.diagonal (fun c => (w c : ℚ)⁻¹)).mulVec
            ((clusterIndicator cls)ᵀ.mulVec x) := by
          simp only [y, clusterAverage, Matrix.mulVec_mulVec]
        rw [h1, Matrix.mulVec_diagonal]
        congr 1
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, clusterIndicator,
          Matrix.of_apply, ite_mul, one_mul, zero_mul]
        rw [Finset.sum_filter]
      rw [hyc]
      have hw_pos : (0 : ℚ) < (w c : ℚ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (hw c))
      have hne : (Finset.univ.filter fun u => cls u = c).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have := hcard c
        rw [hemp, Finset.card_empty] at this
        have := hw c
        omega
      have hsum_pos : 0 < ∑ u ∈ Finset.univ.filter (fun u => cls u = c), x u :=
        Finset.sum_pos (fun u _ => hx_pos u) hne
      exact mul_pos hw_pos hsum_pos
    · have hR1 : (clusterAverage cls w).mulVec (fun _ => 1) = fun _ => 1 := by
        have hP1 : (clusterIndicator cls).mulVec (fun _ => 1) = fun _ => 1 := by
          rw [clusterIndicator_mulVec]
        calc
          (clusterAverage cls w).mulVec (fun _ => 1)
              = (clusterAverage cls w).mulVec ((clusterIndicator cls).mulVec (fun _ => 1)) := by
                rw [hP1]
          _ = (clusterAverage cls w * clusterIndicator cls).mulVec (fun _ => 1) := by
                rw [Matrix.mulVec_mulVec]
          _ = fun _ => 1 := by
                rw [clusterAverage_mul_indicator cls w hw hcard, Matrix.one_mulVec]
      calc
        (quotientMatrix N₀ w ε δ).mulVec y
            = (quotientMatrix N₀ w ε δ * clusterAverage cls w).mulVec x := by
              rw [Matrix.mulVec_mulVec]
        _ = (clusterAverage cls w * ctlnMatrix (blowupNonEdge N₀ cls) ε δ).mulVec x := by
              rw [clusterAverage_mul_ctlnMatrix_blowup N₀ cls w ε δ hw hcard]
        _ = (clusterAverage cls w).mulVec ((ctlnMatrix (blowupNonEdge N₀ cls) ε δ).mulVec x) := by
              rw [Matrix.mulVec_mulVec]
        _ = (clusterAverage cls w).mulVec (fun _ => 1) := by rw [hx_eq]
        _ = fun _ => 1 := hR1
  · rintro ⟨y, hy_pos, hy_eq⟩
    set x : Fin n → ℚ := (clusterIndicator cls).mulVec y
    refine ⟨x, ?_, ?_⟩
    · intro u
      simp only [x, clusterIndicator_mulVec]
      exact hy_pos (cls u)
    · calc
        (ctlnMatrix (blowupNonEdge N₀ cls) ε δ).mulVec x
            = (ctlnMatrix (blowupNonEdge N₀ cls) ε δ * clusterIndicator cls).mulVec y := by
              rw [Matrix.mulVec_mulVec]
        _ = (clusterIndicator cls * quotientMatrix N₀ w ε δ).mulVec y := by
              rw [ctlnMatrix_blowup_mul_indicator N₀ cls w ε δ hcard]
        _ = (clusterIndicator cls).mulVec ((quotientMatrix N₀ w ε δ).mulVec y) := by
              rw [Matrix.mulVec_mulVec]
        _ = (clusterIndicator cls).mulVec (fun _ => 1) := by rw [hy_eq]
        _ = fun _ => 1 := by rw [clusterIndicator_mulVec]

/-- **Lemma 2.1 (Part 2b - Cluster-Constancy of Fixed Points)**:
When `ε ≠ 0`, every solution `x` to `(I_n - W) *ᵥ x = 1` is automatically cluster-constant:
`x = P *ᵥ (R *ᵥ x)`. -/
theorem blowup_fixedPoint_clusterConstant (ε δ : ℚ) (hε : ε ≠ 0) (hw : ∀ c : Fin m, 0 < w c)
    (hcard : ∀ c : Fin m, (Finset.univ.filter fun u => cls u = c).card = w c)
    {x : Fin n → ℚ} (hx : (ctlnMatrix (blowupNonEdge N₀ cls) ε δ).mulVec x = fun _ => 1) :
    x = (clusterIndicator cls).mulVec ((clusterAverage cls w).mulVec x) := by
  set z : Fin n → ℚ := x - (clusterIndicator cls).mulVec ((clusterAverage cls w).mulVec x)
  have hPtz : (clusterIndicator cls)ᵀ.mulVec z = 0 := by
    have hPR : (clusterIndicator cls)ᵀ * clusterIndicator cls * clusterAverage cls w =
        (clusterIndicator cls)ᵀ := by
      unfold clusterAverage
      rw [clusterIndicator_transpose_mul_self cls w hcard, ← Matrix.mul_assoc]
      have h1 : Matrix.diagonal (fun c : Fin m => (w c : ℚ)) *
          Matrix.diagonal (fun c : Fin m => (w c : ℚ)⁻¹) = 1 := by
        rw [Matrix.diagonal_mul_diagonal]
        ext c₁ c₂
        by_cases h : c₁ = c₂
        · subst h
          have hne : (w c₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hw c₁))
          simp [Matrix.diagonal, hne]
        · simp [Matrix.diagonal, h]
      rw [h1, Matrix.one_mul]
    simp only [z, Matrix.mulVec_sub]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hPR, sub_self]
  have hMz_zero : (ctlnMatrix (blowupNonEdge N₀ cls) ε δ).mulVec z = 0 := by
    have hR1 : (clusterAverage cls w).mulVec (fun _ => 1) = fun _ => 1 := by
      have hP1 : (clusterIndicator cls).mulVec (fun _ => 1) = fun _ => 1 := by
        rw [clusterIndicator_mulVec]
      calc
        (clusterAverage cls w).mulVec (fun _ => 1)
            = (clusterAverage cls w).mulVec ((clusterIndicator cls).mulVec (fun _ => 1)) := by
              rw [hP1]
        _ = (clusterAverage cls w * clusterIndicator cls).mulVec (fun _ => 1) := by
              rw [Matrix.mulVec_mulVec]
        _ = fun _ => 1 := by
              rw [clusterAverage_mul_indicator cls w hw hcard, Matrix.one_mulVec]
    have hMPR : (ctlnMatrix (blowupNonEdge N₀ cls) ε δ).mulVec
        ((clusterIndicator cls).mulVec ((clusterAverage cls w).mulVec x)) = fun _ => 1 := by
      have h1 :
          ctlnMatrix (blowupNonEdge N₀ cls) ε δ * clusterIndicator cls * clusterAverage cls w =
            clusterIndicator cls * (clusterAverage cls w * ctlnMatrix (blowupNonEdge N₀ cls) ε δ) := by
        rw [ctlnMatrix_blowup_mul_indicator N₀ cls w ε δ hcard, Matrix.mul_assoc,
            ← clusterAverage_mul_ctlnMatrix_blowup N₀ cls w ε δ hw hcard]
      calc
        (ctlnMatrix (blowupNonEdge N₀ cls) ε δ).mulVec
            ((clusterIndicator cls).mulVec ((clusterAverage cls w).mulVec x))
            = (ctlnMatrix (blowupNonEdge N₀ cls) ε δ * clusterIndicator cls *
                clusterAverage cls w).mulVec x := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (clusterIndicator cls *
              (clusterAverage cls w * ctlnMatrix (blowupNonEdge N₀ cls) ε δ)).mulVec x := by
              rw [h1]
        _ = (clusterIndicator cls).mulVec
              ((clusterAverage cls w).mulVec ((ctlnMatrix (blowupNonEdge N₀ cls) ε δ).mulVec x)) := by
              simp only [Matrix.mulVec_mulVec]
        _ = (clusterIndicator cls).mulVec ((clusterAverage cls w).mulVec (fun _ => 1)) := by
              rw [hx]
        _ = fun _ => 1 := by rw [hR1, clusterIndicator_mulVec]
    simp only [z, Matrix.mulVec_sub, hx, hMPR, sub_self]
  have hMz_eps : (ctlnMatrix (blowupNonEdge N₀ cls) ε δ).mulVec z = ε • z := by
    have hsub := ctlnMatrix_blowup_sub_eps N₀ cls ε δ
    have h0 : (ctlnMatrix (blowupNonEdge N₀ cls) ε δ - ε • 1).mulVec z = 0 := by
      rw [hsub, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPtz]
      simp
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h0
    exact sub_eq_zero.mp h0
  rw [hMz_zero] at hMz_eps
  have hz0 : z = 0 := (smul_eq_zero.mp hMz_eps.symm).resolve_left hε
  exact sub_eq_zero.mp hz0

end BlowupIdentities

/-- **Unified Witness-Lifting Theorem**:
Certifying the `m × m` quotient matrix `M_quot` lifts directly to the full `n = blowupSize w`
neuron CTLN `G(N₀, w)`: non-clique, legal parameters, unique strictly positive full-support
fixed point, positive-stability (all complex eigenvalues have `Re(μ) > 0`), and nonsingularity. -/
theorem blowup_witness_of_quotient {m : ℕ}
    (N₀ : Matrix (Fin m) (Fin m) ℚ) (w : Fin m → ℕ) (ε δ : ℚ)
    (hw : ∀ c : Fin m, 0 < w c)
    (hN₀ : IsNonEdgeMatrix N₀)
    (hleg : LegalParams ε δ)
    (hpos : FullSupportPositive (quotientMatrix N₀ w ε δ))
    (hstab : PositiveStable (quotientMatrix N₀ w ε δ)) :
    let N_full := blowupNonEdge N₀ (blowupClass w)
    let M_full := ctlnMatrix N_full ε δ
    IsNonEdgeMatrix N_full ∧
    LegalParams ε δ ∧
    FullSupportPositive M_full ∧
    PositiveStable M_full ∧
    M_full.det ≠ 0 := by
  intro N_full M_full
  have hcard := blowupClass_card w
  have hN_full := blowup_isNonEdgeMatrix N₀ (blowupClass w) w hw hcard hN₀
  have hpos_full := (blowup_fullSupportPositive_iff N₀ (blowupClass w) w ε δ hw hcard).mpr hpos
  have hstab_full :=
    blowup_positiveStable_of_quotient N₀ (blowupClass w) w ε δ hleg.1 hw hcard hstab
  have hdet_full := positiveStable_det_ne_zero hstab_full
  exact ⟨hN_full, hleg, hpos_full, hstab_full, hdet_full⟩

/-! ### Exact Count-Tuple Nondegeneracy Reduction for Weighted Clique Blow-Ups -/

/-- Active class indices `{c : Fin m | 0 < s c}` as a duplicate-free list. -/
def activeList {m : ℕ} (s : Fin m → ℕ) : List (Fin m) :=
  (List.finRange m).filter fun c => decide (0 < s c)

lemma mem_activeList_iff {m : ℕ} (s : Fin m → ℕ) (c : Fin m) :
    c ∈ activeList s ↔ 0 < s c := by
  simp [activeList]

lemma nodup_activeList {m : ℕ} (s : Fin m → ℕ) : (activeList s).Nodup :=
  (List.nodup_finRange m).filter _

/-- Restricted quotient matrix on the active classes of a count tuple `s : Fin m → ℕ`. -/
def subQuotientMatrix {m : ℕ} (N₀ : Matrix (Fin m) (Fin m) ℚ) (s : Fin m → ℕ) (ε δ : ℚ) :
    Matrix (Fin (activeList s).length) (Fin (activeList s).length) ℚ :=
  let act : Fin (activeList s).length → Fin m := fun a => (activeList s).get a
  quotientMatrixFast (Matrix.of fun a b => N₀ (act a) (act b)) (fun a => s (act a)) ε δ

/-- Decidable nondegeneracy checker for a single nonempty count tuple `s : Fin m → ℕ`. -/
def checkCountTupleNondegen {m : ℕ} (N₀ : Matrix (Fin m) (Fin m) ℚ) (s : Fin m → ℕ) (ε δ : ℚ) :
    Bool :=
  let k := (activeList s).length
  let act : Fin k → Fin m := fun a => (activeList s).get a
  let Ms := subQuotientMatrix N₀ s ε δ
  match certifiedInverse Ms with
  | none => false
  | some Minv =>
    let y : Fin k → ℚ := fun a => (List.finRange k).foldl (fun acc b => acc + Minv a b) 0
    ((List.finRange k).all fun a => decide (y a ≠ 0)) &&
    ((List.finRange m).all fun c =>
      if s c == 0 then
        let ax_c :=
          (List.finRange k).foldl
            (fun acc b => acc + ((1 - ε) + (δ + ε) * N₀ c (act b)) * (s (act b) : ℚ) * y b) 0
        decide (ax_c ≠ 1)
      else true)

/-- Enumerate all count tuples `s : Fin m → ℕ` with `∀ c, s c ≤ w c`. -/
def allCountTuples : (m : ℕ) → (Fin m → ℕ) → List (Fin m → ℕ)
  | 0, _ => [Fin.elim0]
  | m + 1, w =>
    let rest := allCountTuples m (fun i => w i.succ)
    (List.range (w 0 + 1)).flatMap fun v =>
      rest.map fun f => Fin.cases v f

lemma mem_allCountTuples :
    ∀ {m : ℕ} (w s : Fin m → ℕ), (∀ c : Fin m, s c ≤ w c) → s ∈ allCountTuples m w
  | 0, w, s, _ => by
    simp only [allCountTuples, List.mem_singleton]
    funext i
    exact Fin.elim0 i
  | m + 1, w, s, hs => by
    simp only [allCountTuples, List.mem_flatMap, List.mem_range, List.mem_map]
    refine ⟨s 0, Nat.lt_succ_of_le (hs 0), fun i => s i.succ, ?_, ?_⟩
    · exact mem_allCountTuples (fun i => w i.succ) (fun i => s i.succ) (fun i => hs i.succ)
    · funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => rfl

/-- Decidable checker verifying nondegeneracy across ALL nonempty count tuples `s ≤ w`,
which covers all `2^n - 1` nonempty subsets of the blow-up graph `G(N₀, w)`. -/
def checkAllCountTuplesNondegen {m : ℕ} (N₀ : Matrix (Fin m) (Fin m) ℚ)
    (w : Fin m → ℕ) (ε δ : ℚ) : Bool :=
  (allCountTuples m w).all fun s =>
    if (List.finRange m).any (fun c => decide (0 < s c)) then
      checkCountTupleNondegen N₀ s ε δ
    else true

/-- Helper: `eval 0 (A.charpoly) = (-1)^d * A.det` for a `d × d` matrix `A` over `ℚ`. -/
private lemma eval_zero_charpoly {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) :
    Polynomial.eval 0 A.charpoly = (-1 : ℚ) ^ d * A.det := by
  unfold Matrix.charpoly
  have hmap :
      Polynomial.eval 0 A.charmatrix.det =
        ((Polynomial.evalRingHom (0 : ℚ)).mapMatrix A.charmatrix).det := by
    simpa using (Polynomial.evalRingHom (0 : ℚ)).map_det A.charmatrix
  have hmat : (Polynomial.evalRingHom (0 : ℚ)).mapMatrix A.charmatrix = -A := by
    ext i j
    by_cases h : i = j
    · subst h; simp [Matrix.charmatrix, Matrix.scalar_apply]
    · simp [Matrix.charmatrix, Matrix.scalar_apply, h]
  rw [hmap, hmat, Matrix.det_neg, Fintype.card_fin]

/-- Helper: if `ε ≠ 0` and `det M_quot ≠ 0`, then `det (I_n - W) ≠ 0` for any weighted blow-up. -/
lemma blowup_det_ne_zero_of_quotient {n m : ℕ}
    (N₀ : Matrix (Fin m) (Fin m) ℚ) (cls : Fin n → Fin m) (w : Fin m → ℕ) (ε δ : ℚ)
    (hε : ε ≠ 0) (hw : ∀ c : Fin m, 0 < w c)
    (hcard : ∀ c : Fin m, (Finset.univ.filter fun u => cls u = c).card = w c)
    (hdetQ : (quotientMatrix N₀ w ε δ).det ≠ 0) :
    (ctlnMatrix (blowupNonEdge N₀ cls) ε δ).det ≠ 0 := by
  have hcp := blowup_charpoly_rat N₀ cls w ε δ hw hcard
  have hev := congr_arg (Polynomial.eval 0) hcp
  rw [eval_zero_charpoly, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, eval_zero_charpoly] at hev
  intro hdetF
  rw [hdetF, mul_zero] at hev
  have hne1 : (0 - ε) ^ (n - m) ≠ 0 := pow_ne_zero _ (by simpa using neg_ne_zero.mpr hε)
  have hne2 : (-1 : ℚ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
  exact mul_ne_zero hne1 (mul_ne_zero hne2 hdetQ) hev.symm

private lemma foldl_finRange_eq_sum_quot {k : ℕ} (f : Fin k → ℚ) :
    (List.finRange k).foldl (fun acc j => acc + f j) 0 = ∑ j : Fin k, f j := by
  have haux : ∀ (l : List (Fin k)) (init : ℚ),
      l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a t ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      ring
  rw [haux, zero_add, ← Fin.sum_univ_def]

/-- **Exact Blow-Up Nondegeneracy Theorem**:
If `ε ≠ 0` and every nonempty count tuple `s ≤ w` passes `checkCountTupleNondegen`, then
the full `n`-neuron weighted clique blow-up CTLN `I_n - W` is **globally nondegenerate**
(`IsNondegenerate`) across all `2^n - 1` nonempty subsets `σ ⊆ Fin n`. -/
theorem blowup_isNondegenerate_of_check {n m : ℕ}
    (N₀ : Matrix (Fin m) (Fin m) ℚ) (cls : Fin n → Fin m) (w : Fin m → ℕ) (ε δ : ℚ)
    (hε : ε ≠ 0)
    (hcard : ∀ c : Fin m, (Finset.univ.filter fun u => cls u = c).card = w c)
    (hchk : checkAllCountTuplesNondegen N₀ w ε δ = true) :
    IsNondegenerate (ctlnMatrix (blowupNonEdge N₀ cls) ε δ) := by
  set M_full := ctlnMatrix (blowupNonEdge N₀ cls) ε δ
  intro σ hσ_ne
  -- Count tuple s(c) = |{u ∈ σ | cls u = c}|
  let s : Fin m → ℕ := fun c => (σ.filter fun u => cls u = c).card
  have hs_le : ∀ c : Fin m, s c ≤ w c := by
    intro c
    rw [← hcard c]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ σ))
  have hs_pos_ex : ∃ c : Fin m, 0 < s c := by
    obtain ⟨u₀, hu₀⟩ := hσ_ne
    refine ⟨cls u₀, Finset.card_pos.mpr ⟨u₀, Finset.mem_filter.mpr ⟨hu₀, rfl⟩⟩⟩
  have hs_mem : s ∈ allCountTuples m w := mem_allCountTuples w s hs_le
  have hchk_s : checkCountTupleNondegen N₀ s ε δ = true := by
    unfold checkAllCountTuplesNondegen at hchk
    simp only [List.all_eq_true] at hchk
    have h1 := hchk s hs_mem
    have hany : (List.finRange m).any (fun c => decide (0 < s c)) = true := by
      rw [List.any_eq_true]
      obtain ⟨c₀, hc₀⟩ := hs_pos_ex
      exact ⟨c₀, List.mem_finRange c₀, decide_eq_true hc₀⟩
    simpa [hany] using h1
  -- Active class indexing
  set k := (activeList s).length
  let act : Fin k → Fin m := fun a => (activeList s).get a
  have hact_inj : Function.Injective act :=
    fun _ _ hab => (List.Nodup.get_inj_iff (nodup_activeList s)).mp hab
  have hact_pos : ∀ a : Fin k, 0 < s (act a) := fun a =>
    (mem_activeList_iff s (act a)).mp (List.get_mem (activeList s) a)
  let N_sub : Matrix (Fin k) (Fin k) ℚ := Matrix.of fun a b => N₀ (act a) (act b)
  let w_sub : Fin k → ℕ := fun a => s (act a)
  -- Unpack certifiedInverse on Ms = quotientMatrix N_sub w_sub ε δ
  have hMs_eq : subQuotientMatrix N₀ s ε δ = quotientMatrix N_sub w_sub ε δ := by
    unfold subQuotientMatrix
    exact (quotientMatrix_eq_fast N_sub w_sub ε δ).symm
  unfold checkCountTupleNondegen at hchk_s
  cases hinv : certifiedInverse (subQuotientMatrix N₀ s ε δ) with
  | none =>
    simp [hinv] at hchk_s
  | some Minv =>
    simp only [hinv, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
      forall_true_left, decide_eq_true_eq] at hchk_s
    obtain ⟨hy_ne, hout_chk⟩ := hchk_s
    have hinv_spec := certifiedInverse_spec hinv
    rw [hMs_eq] at hinv_spec
    obtain ⟨hMul1, hdetQ⟩ := hinv_spec
    let y : Fin k → ℚ := Minv.mulVec (fun _ => 1)
    have hy_eq_fold : ∀ a : Fin k,
        (List.finRange k).foldl (fun acc b => acc + Minv a b) 0 = y a := by
      intro a
      rw [foldl_finRange_eq_sum_quot]
      simp [y, Matrix.mulVec, dotProduct]
    have hy_nonzero : ∀ a : Fin k, y a ≠ 0 := by
      intro a
      rw [← hy_eq_fold a]
      exact hy_ne a
    have hMy : (quotientMatrix N_sub w_sub ε δ).mulVec y = fun _ => 1 := by
      dsimp only [y]
      rw [Matrix.mulVec_mulVec, hMul1, Matrix.one_mulVec]
    -- Reindex σ via eσ : Fin σ.card ≃ σ
    let eσ : Fin σ.card ≃ σ := (Fintype.equivFinOfCardEq (Fintype.card_coe σ)).symm
    -- Induced cluster map cls_σ : Fin σ.card → Fin k
    have hcls_mem : ∀ u : Fin σ.card, cls (eσ u).1 ∈ activeList s := by
      intro u
      rw [mem_activeList_iff]
      exact Finset.card_pos.mpr ⟨(eσ u).1, Finset.mem_filter.mpr ⟨(eσ u).2, rfl⟩⟩
    let cls_σ : Fin σ.card → Fin k := fun u =>
      ⟨(activeList s).idxOf (cls (eσ u).1), List.idxOf_lt_length_of_mem (hcls_mem u)⟩
    have hact_cls_σ : ∀ u : Fin σ.card, act (cls_σ u) = cls (eσ u).1 := by
      intro u
      exact List.getElem_idxOf (List.idxOf_lt_length_of_mem (hcls_mem u))
    -- Fiber cardinality of cls_σ is exactly w_sub a = s (act a)
    have hcard_σ : ∀ a : Fin k, (Finset.univ.filter fun u : Fin σ.card => cls_σ u = a).card = w_sub a := by
      intro a
      have hbij :
          (Finset.univ.filter fun u : Fin σ.card => cls_σ u = a).card =
            (σ.filter fun v => cls v = act a).card := by
        refine Finset.card_bij (fun u _ => (eσ u).1) ?_ ?_ ?_
        · intro u hu
          have hca : cls_σ u = a := (Finset.mem_filter.mp hu).2
          refine Finset.mem_filter.mpr ⟨(eσ u).2, ?_⟩
          rw [← hca, hact_cls_σ u]
        · intro u₁ _ u₂ _ heq
          exact eσ.injective (Subtype.ext heq)
        · intro v hv
          obtain ⟨hvσ, hvcls⟩ := Finset.mem_filter.mp hv
          refine ⟨eσ.symm ⟨v, hvσ⟩, ?_, by simp⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          apply hact_inj
          rw [hact_cls_σ]
          simpa using hvcls
      exact hbij
    -- Submatrix M_full|_{σ,σ} reindexed by eσ equals ctlnMatrix (blowupNonEdge N_sub cls_σ) ε δ
    have hsub_reindex :
        (M_full.submatrix (Subtype.val : σ → Fin n) Subtype.val).submatrix eσ eσ =
          ctlnMatrix (blowupNonEdge N_sub cls_σ) ε δ := by
      ext u v
      simp only [M_full, ctlnMatrix, Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, allOnesMatrix, blowupNonEdge, Matrix.of_apply, smul_eq_mul, N_sub,
        hact_cls_σ]
      have heq_iff : (eσ u).1 = (eσ v).1 ↔ u = v := by
        constructor
        · intro h; exact eσ.injective (Subtype.ext h)
        · intro h; rw [h]
      simp [heq_iff]
    -- Part 1: det(M_full|_{σ,σ}) ≠ 0
    have hdet_reindex :
        ((M_full.submatrix (Subtype.val : σ → Fin n) Subtype.val).submatrix eσ eσ).det ≠ 0 := by
      rw [hsub_reindex]
      exact blowup_det_ne_zero_of_quotient N_sub cls_σ w_sub ε δ hε hact_pos hcard_σ hdetQ
    have hdet_σ : (M_full.submatrix (Subtype.val : σ → Fin n) Subtype.val).det ≠ 0 := by
      rwa [Matrix.det_submatrix_equiv_self] at hdet_reindex
    -- Part 2: cluster-constant solution xσ on σ
    let xσ : σ → ℚ := fun j => y (cls_σ (eσ.symm j))
    have hxσ_eq : (M_full.submatrix (Subtype.val : σ → Fin n) Subtype.val).mulVec xσ = fun _ => 1 := by
      have hlift : (ctlnMatrix (blowupNonEdge N_sub cls_σ) ε δ).mulVec (fun u => y (cls_σ u)) =
          fun _ => 1 := by
        have hP := ctlnMatrix_blowup_mul_indicator N_sub cls_σ w_sub ε δ hcard_σ
        calc
          (ctlnMatrix (blowupNonEdge N_sub cls_σ) ε δ).mulVec (fun u => y (cls_σ u))
              = (ctlnMatrix (blowupNonEdge N_sub cls_σ) ε δ).mulVec
                  ((clusterIndicator cls_σ).mulVec y) := by rw [clusterIndicator_mulVec]
          _ = (ctlnMatrix (blowupNonEdge N_sub cls_σ) ε δ * clusterIndicator cls_σ).mulVec y := by
                rw [Matrix.mulVec_mulVec]
          _ = (clusterIndicator cls_σ * quotientMatrix N_sub w_sub ε δ).mulVec y := by rw [hP]
          _ = (clusterIndicator cls_σ).mulVec ((quotientMatrix N_sub w_sub ε δ).mulVec y) := by
                rw [← Matrix.mulVec_mulVec]
          _ = fun _ => 1 := by rw [hMy, clusterIndicator_mulVec]
      ext i
      have hi := congr_fun hlift (eσ.symm i)
      rw [← hsub_reindex] at hi
      calc
        (M_full.submatrix (Subtype.val : σ → Fin n) Subtype.val).mulVec xσ i
            = ∑ j : σ, M_full i.1 j.1 * y (cls_σ (eσ.symm j)) := rfl
        _ = ∑ u : Fin σ.card, M_full i.1 (eσ u).1 * y (cls_σ u) := by
            rw [← Equiv.sum_comp eσ]
            refine Finset.sum_congr rfl fun u _ => ?_
            simp
        _ = ((M_full.submatrix (Subtype.val : σ → Fin n) Subtype.val).submatrix eσ eσ).mulVec
              (fun u => y (cls_σ u)) (eσ.symm i) := by
            simp [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
        _ = 1 := hi
    -- Part 3: outside neurons i ∉ σ satisfy ∑ j : σ, M_full i j * xσ j ≠ 1
    have hout : ∀ i : Fin n, i ∉ σ → (∑ j : σ, M_full i j.1 * xσ j) ≠ 1 := by
      intro i hi_not
      have hsum_group :
          (∑ j : σ, M_full i j.1 * xσ j) =
            ∑ b : Fin k, ((1 - ε) + (δ + ε) * N₀ (cls i) (act b)) * (s (act b) : ℚ) * y b := by
        rw [← Equiv.sum_comp eσ]
        have hterm : ∀ u : Fin σ.card,
            M_full i (eσ u).1 * xσ (eσ u) =
              ((1 - ε) + (δ + ε) * N₀ (cls i) (act (cls_σ u))) * y (cls_σ u) := by
          intro u
          have hne : i ≠ (eσ u).1 := fun h => hi_not (h ▸ (eσ u).2)
          simp only [M_full, ctlnMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
            hne, ↓reduceIte, allOnesMatrix, blowupNonEdge, Matrix.of_apply, smul_eq_mul,
            mul_zero, zero_add, mul_one, xσ, Equiv.symm_apply_apply, hact_cls_σ]
        simp_rw [hterm]
        rw [← Finset.sum_fiberwise_of_maps_to (g := cls_σ) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hconst :
            ∑ u ∈ Finset.univ.filter (fun u : Fin σ.card => cls_σ u = b),
                ((1 - ε) + (δ + ε) * N₀ (cls i) (act (cls_σ u))) * y (cls_σ u) =
              ∑ _u ∈ Finset.univ.filter (fun u : Fin σ.card => cls_σ u = b),
                ((1 - ε) + (δ + ε) * N₀ (cls i) (act b)) * y b := by
          refine Finset.sum_congr rfl fun u hu => ?_
          rw [(Finset.mem_filter.mp hu).2]
        rw [hconst, Finset.sum_const, nsmul_eq_mul, hcard_σ b]
        dsimp only [w_sub]
        ring
      rw [hsum_group]
      by_cases hs0 : s (cls i) = 0
      · have hc := hout_chk (cls i)
        simp only [hs0, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hc
        rw [foldl_finRange_eq_sum_quot] at hc
        have hfold_y :
            (∑ b : Fin k, ((1 - ε) + (δ + ε) * N₀ (cls i) (act b)) * (s (act b) : ℚ) *
              (List.finRange k).foldl (fun acc x => acc + Minv b x) 0) =
            (∑ b : Fin k, ((1 - ε) + (δ + ε) * N₀ (cls i) (act b)) * (s (act b) : ℚ) * y b) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [hy_eq_fold b]
        rwa [← hfold_y]
      · have hpos_i : 0 < s (cls i) := Nat.pos_of_ne_zero hs0
        have hmem_i : cls i ∈ activeList s := (mem_activeList_iff s (cls i)).mpr hpos_i
        let a₀ : Fin k := ⟨(activeList s).idxOf (cls i), List.idxOf_lt_length_of_mem hmem_i⟩
        have ha₀ : act a₀ = cls i := List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem_i)
        have hrow := congr_fun hMy a₀
        simp only [Matrix.mulVec, dotProduct, quotientMatrix_apply, N_sub, Matrix.of_apply,
          w_sub, ha₀] at hrow
        have hsplit :
            (∑ b : Fin k,
                ((if a₀ = b then ε else 0) + (1 - ε) * (s (act b) : ℚ) +
                  (δ + ε) * N₀ (cls i) (act b) * (s (act b) : ℚ)) * y b) =
              ε * y a₀ +
                ∑ b : Fin k, ((1 - ε) + (δ + ε) * N₀ (cls i) (act b)) * (s (act b) : ℚ) * y b := by
          have h1 : ∀ b : Fin k,
              ((if a₀ = b then ε else 0) + (1 - ε) * (s (act b) : ℚ) +
                (δ + ε) * N₀ (cls i) (act b) * (s (act b) : ℚ)) * y b =
              (if a₀ = b then ε * y b else 0) +
                ((1 - ε) + (δ + ε) * N₀ (cls i) (act b)) * (s (act b) : ℚ) * y b := by
            intro b; split_ifs <;> ring
          simp_rw [h1]
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
          simp
        rw [hsplit] at hrow
        intro hEq1
        rw [hEq1] at hrow
        have hzero : ε * y a₀ = 0 := by linarith
        exact mul_ne_zero hε (hy_nonzero a₀) hzero
    exact ⟨hdet_σ, xσ, hxσ_eq, fun j => hy_nonzero (cls_σ (eσ.symm j)), hout⟩

end CTLN
