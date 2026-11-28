import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# Core Definitions and Lyapunov Stability Criterion for CTLNs

This file defines:
- Non-edge matrices `IsNonEdgeMatrix` of loopless non-clique directed graphs,
- Legal CTLN parameter ranges `LegalParams` and the inhibition ratio `inhibitionRatio`,
- The CTLN matrix `ctlnMatrix` representing `I_n - W`,
- Full-support positive fixed points `FullSupportPositive`,
- Complex positive-stability `PositiveStable` (every complex eigenvalue satisfies `Re(μ) > 0`),
- Exact rational `LDLᵀ` factorization certificates and the Lyapunov positive-stability theorem
  `positiveStable_of_lyapunov_ldlt`,
- Verified decidable rational checkers for kernel-level witness certification.
-/

namespace CTLN

open Matrix BigOperators

/-- A rational `n × n` matrix is a non-edge matrix of a loopless non-clique directed graph if
it has zero diagonal, `{0, 1}` entries, and at least one non-edge (entry equal to `1`). -/
def IsNonEdgeMatrix {n : ℕ} (N : Matrix (Fin n) (Fin n) ℚ) : Prop :=
  (∀ i : Fin n, N i i = 0) ∧
  (∀ i j : Fin n, N i j = 0 ∨ N i j = 1) ∧
  (∃ i j : Fin n, N i j = 1)

/-- Legal CTLN parameter range: `ε > 0`, `δ > 0`, and `ε < δ / (δ + 1)`. -/
def LegalParams (ε δ : ℚ) : Prop :=
  0 < ε ∧ 0 < δ ∧ ε < δ / (δ + 1)

/-- Dimensionless inhibition ratio `q = δ (1 - ε) / ε`. -/
def inhibitionRatio (ε δ : ℚ) : ℚ :=
  δ * (1 - ε) / ε

/-- For positive `ε, δ`, the legal parameter range is equivalent to `q > 1`. -/
theorem legalParams_iff_ratio_gt_one {ε δ : ℚ} (hε : 0 < ε) (hδ : 0 < δ) :
    LegalParams ε δ ↔ 1 < inhibitionRatio ε δ := by
  unfold LegalParams inhibitionRatio
  have hδ1 : 0 < δ + 1 := by linarith
  constructor
  · rintro ⟨_, _, hlt⟩
    rw [lt_div_iff₀ hδ1] at hlt
    rw [one_lt_div hε]
    linarith
  · intro hq
    refine ⟨hε, hδ, ?_⟩
    rw [one_lt_div hε] at hq
    rw [lt_div_iff₀ hδ1]
    linarith

/-- The `n × n` all-ones matrix `J_n`. -/
def allOnesMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun _ _ => 1

/-- The CTLN matrix `I_n - W = ε I_n + (1 - ε) J_n + (δ + ε) N`. -/
def ctlnMatrix {n : ℕ} (N : Matrix (Fin n) (Fin n) ℚ) (ε δ : ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  ε • (1 : Matrix (Fin n) (Fin n) ℚ) + (1 - ε) • allOnesMatrix n + (δ + ε) • N

/-- A CTLN matrix admits a strictly positive full-support fixed point (with external drive `θ = 1`). -/
def FullSupportPositive {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) : Prop :=
  ∃ x : Fin n → ℚ, (∀ i, 0 < x i) ∧ M.mulVec x = fun _ => 1

/-- Cast a rational matrix to a complex matrix entrywise. -/
noncomputable def matToComplex {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℚ) : Matrix (Fin n) (Fin m) ℂ :=
  M.map (algebraMap ℚ ℂ)

@[simp]
lemma matToComplex_apply {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℚ) (i : Fin n) (j : Fin m) :
    matToComplex M i j = ((M i j : ℚ) : ℂ) := rfl

lemma matToComplex_add {n m : ℕ} (A B : Matrix (Fin n) (Fin m) ℚ) :
    matToComplex (A + B) = matToComplex A + matToComplex B := by
  ext i j; simp [matToComplex]

lemma matToComplex_smul {n m : ℕ} (c : ℚ) (A : Matrix (Fin n) (Fin m) ℚ) :
    matToComplex (c • A) = (c : ℂ) • matToComplex A := by
  ext i j; simp [matToComplex]

lemma matToComplex_mul {n k m : ℕ} (A : Matrix (Fin n) (Fin k) ℚ) (B : Matrix (Fin k) (Fin m) ℚ) :
    matToComplex (A * B) = matToComplex A * matToComplex B := by
  ext i j
  simp [matToComplex, Matrix.mul_apply]

lemma matToComplex_transpose {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℚ) :
    matToComplex Aᵀ = (matToComplex A)ᵀ := by
  ext i j; rfl

lemma matToComplex_one {n : ℕ} :
    matToComplex (1 : Matrix (Fin n) (Fin n) ℚ) = (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext i j
  by_cases h : i = j <;> simp [matToComplex, Matrix.one_apply, h]

lemma matToComplex_diagonal {n : ℕ} (d : Fin n → ℚ) :
    matToComplex (Matrix.diagonal d) = Matrix.diagonal (fun i => (d i : ℂ)) := by
  ext i j
  by_cases h : i = j <;> simp [matToComplex, Matrix.diagonal, h]

/-- A rational matrix `M` is positive-stable if every complex eigenvalue `μ` satisfies `Re(μ) > 0`. -/
def PositiveStable {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) : Prop :=
  ∀ (μ : ℂ) (v : Fin n → ℂ), v ≠ 0 → (matToComplex M).mulVec v = μ • v → 0 < μ.re

/-- Positive-stability implies every root of the complex characteristic polynomial has `Re(μ) > 0`. -/
theorem positiveStable_charpoly_roots {n : ℕ} {M : Matrix (Fin n) (Fin n) ℚ}
    (hM : PositiveStable M) (μ : ℂ) (hroot : (matToComplex M).charpoly.IsRoot μ) :
    0 < μ.re := by
  have hdet : (Matrix.scalar (Fin n) μ - matToComplex M).det = 0 := by
    rw [Matrix.charpoly, Polynomial.IsRoot.def] at hroot
    have hmap :
        Polynomial.eval μ (matToComplex M).charmatrix.det =
          ((Polynomial.evalRingHom μ).mapMatrix (matToComplex M).charmatrix).det := by
      simpa using (Polynomial.evalRingHom μ).map_det (matToComplex M).charmatrix
    have hmat :
        (Polynomial.evalRingHom μ).mapMatrix (matToComplex M).charmatrix =
          Matrix.scalar (Fin n) μ - matToComplex M := by
      ext i j
      by_cases h : i = j
      · subst h
        simp [Matrix.charmatrix, Matrix.scalar]
      · simp [Matrix.charmatrix, Matrix.scalar, h]
    rw [hmap, hmat] at hroot
    exact hroot
  obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hMv : (matToComplex M).mulVec v = μ • v := by
    have h1 : (Matrix.scalar (Fin n) μ).mulVec v - (matToComplex M).mulVec v = 0 := by
      rwa [← Matrix.sub_mulVec]
    have h2 : (Matrix.scalar (Fin n) μ).mulVec v = μ • v := by
      ext i
      simp [Matrix.scalar, Matrix.mulVec_diagonal]
    rw [h2] at h1
    exact (sub_eq_zero.mp h1).symm
  exact hM μ v hv_ne hMv

/-- Positive-stability implies `M` is nonsingular (`det M ≠ 0`). -/
theorem positiveStable_det_ne_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℚ}
    (hM : PositiveStable M) : M.det ≠ 0 := by
  intro hdet
  have hdetC : (matToComplex M).det = 0 := by
    have h := (algebraMap ℚ ℂ).map_det M
    simpa [matToComplex, RingHom.mapMatrix_apply, hdet] using h.symm
  obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetC
  have h0 : 0 < (0 : ℂ).re := hM 0 v hv_ne (by simpa using hv_eq)
  simp at h0

/-- Positive-stability implies uniqueness of the fixed point `M *ᵥ x = 1`. -/
theorem positiveStable_unique_fixedPoint {n : ℕ} {M : Matrix (Fin n) (Fin n) ℚ}
    (hM : PositiveStable M) {x y : Fin n → ℚ}
    (hx : M.mulVec x = fun _ => 1) (hy : M.mulVec y = fun _ => 1) : x = y := by
  have hsub : M.mulVec (x - y) = 0 := by
    rw [Matrix.mulVec_sub, hx, hy, sub_self]
  have hzero : x - y = 0 := by
    by_contra hne
    have hdet := Matrix.exists_mulVec_eq_zero_iff.mp ⟨x - y, hne, hsub⟩
    exact positiveStable_det_ne_zero hM hdet
  exact sub_eq_zero.mp hzero

/-! ### Exact Rational `LDLᵀ` Certificates and Lyapunov Positive-Stability -/

/-- A rational matrix `L` is unit lower triangular: `1` on the diagonal and `0` strictly above. -/
structure IsUnitLowerTriangular {n : ℕ} (L : Matrix (Fin n) (Fin n) ℚ) : Prop where
  diag_one : ∀ i : Fin n, L i i = 1
  upper_zero : ∀ i j : Fin n, i < j → L i j = 0

/-- If `L` is unit lower triangular, then `Lᵀ` has trivial complex kernel. -/
lemma mulVec_transpose_eq_zero_of_unitLower {n : ℕ} {L : Matrix (Fin n) (Fin n) ℚ}
    (hL : IsUnitLowerTriangular L) {v : Fin n → ℂ}
    (hv : (matToComplex Lᵀ).mulVec v = 0) : v = 0 := by
  have hdown : ∀ k : ℕ, ∀ i : Fin n, n - 1 - i.val < k → v i = 0 := by
    intro k
    induction k with
    | zero =>
      intro i hi
      omega
    | succ k ih =>
      intro i hi
      have hrow : ∑ j : Fin n, ((L j i : ℚ) : ℂ) * v j = 0 := by
        have := congr_fun hv i
        simpa [Matrix.mulVec, dotProduct, matToComplex] using this
      have hsplit :
          ∑ j : Fin n, ((L j i : ℚ) : ℂ) * v j = ((L i i : ℚ) : ℂ) * v i := by
        refine Finset.sum_eq_single i ?_ ?_
        · intro j _ hji
          rcases lt_or_gt_of_ne hji with hlt | hgt
          · rw [hL.upper_zero j i hlt]
            simp
          · have hlt_k : n - 1 - j.val < k := by omega
            rw [ih j hlt_k]
            simp
        · intro hi_mem
          exact absurd (Finset.mem_univ i) hi_mem
      rw [hsplit, hL.diag_one i] at hrow
      simpa using hrow
  funext i
  exact hdown n i (by omega)

/-- Complex conjugation commutes with multiplying by a rational matrix. -/
lemma star_mulVec_matToComplex {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℚ) (v : Fin m → ℂ) :
    star ((matToComplex A).mulVec v) = (matToComplex A).mulVec (star v) := by
  ext i
  simp [Matrix.mulVec, dotProduct, matToComplex]

/-- Hermitian quadratic form of a rational matrix with an `LDLᵀ` factorization. -/
lemma hermitianForm_of_ldlt {n : ℕ} {A L : Matrix (Fin n) (Fin n) ℚ} {d : Fin n → ℚ}
    (hA : A = L * Matrix.diagonal d * Lᵀ) (v : Fin n → ℂ) :
    dotProduct (star v) ((matToComplex A).mulVec v) =
      ∑ i : Fin n, (d i : ℂ) * (star ((matToComplex Lᵀ).mulVec v i) *
        (matToComplex Lᵀ).mulVec v i) := by
  set u : Fin n → ℂ := (matToComplex Lᵀ).mulVec v
  have h1 : (matToComplex A).mulVec v =
      (matToComplex L).mulVec ((Matrix.diagonal (fun i => (d i : ℂ))).mulVec u) := by
    rw [hA, matToComplex_mul, matToComplex_mul, matToComplex_diagonal]
    simp [u, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← matToComplex_transpose,
      ← star_mulVec_matToComplex]
  change dotProduct (star u) ((Matrix.diagonal (fun i => (d i : ℂ))).mulVec u) = _
  simp [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The Hermitian quadratic form of a matrix with a positive rational `LDLᵀ` certificate is
purely real and strictly positive on every nonzero complex vector. -/
lemma hermitianForm_pos_of_ldlt {n : ℕ} {A L : Matrix (Fin n) (Fin n) ℚ} {d : Fin n → ℚ}
    (hL : IsUnitLowerTriangular L) (hd : ∀ i, 0 < d i)
    (hA : A = L * Matrix.diagonal d * Lᵀ) {v : Fin n → ℂ} (hv : v ≠ 0) :
    0 < (dotProduct (star v) ((matToComplex A).mulVec v)).re ∧
    (dotProduct (star v) ((matToComplex A).mulVec v)).im = 0 := by
  set u : Fin n → ℂ := (matToComplex Lᵀ).mulVec v
  have hu : u ≠ 0 := fun h => hv (mulVec_transpose_eq_zero_of_unitLower hL h)
  have hform := hermitianForm_of_ldlt hA v
  have hterm : ∀ i : Fin n,
      (d i : ℂ) * (star (u i) * u i) = (((d i : ℝ) * Complex.normSq (u i) : ℝ) : ℂ) := by
    intro i
    have hmul : star (u i) * u i = (Complex.normSq (u i) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
    rw [hmul]
    push_cast
    rfl
  rw [hform]
  have hsum :
      ∑ i : Fin n, (d i : ℂ) * (star (u i) * u i) =
        ((∑ i : Fin n, (d i : ℝ) * Complex.normSq (u i) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => hterm i
  rw [hsum, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨?_, rfl⟩
  have hex : ∃ i₀ : Fin n, u i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hu (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  refine Finset.sum_pos' (fun i _ => ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · have hdi : (0 : ℝ) < (d i : ℝ) := by exact_mod_cast hd i
    exact mul_nonneg (le_of_lt hdi) (Complex.normSq_nonneg _)
  · have hdi : (0 : ℝ) < (d i₀ : ℝ) := by exact_mod_cast hd i₀
    have hns : 0 < Complex.normSq (u i₀) := Complex.normSq_pos.mpr hi₀
    exact mul_pos hdi hns

/-- **Lyapunov Positive-Stability Theorem via Exact Rational `LDLᵀ` Certificates.**
If `P = L_P D_P L_Pᵀ ≻ 0` and `P M + Mᵀ P = L_Q D_Q L_Qᵀ ≻ 0` both admit exact rational
`LDLᵀ` factorizations with positive diagonals, then every complex eigenvalue of `M` has
strictly positive real part (`PositiveStable M`). -/
theorem positiveStable_of_lyapunov_ldlt {m : ℕ}
    (M P LP LQ : Matrix (Fin m) (Fin m) ℚ) (dP dQ : Fin m → ℚ)
    (hLP : IsUnitLowerTriangular LP)
    (hdP : ∀ i, 0 < dP i)
    (hP_eq : P = LP * Matrix.diagonal dP * LPᵀ)
    (hLQ : IsUnitLowerTriangular LQ)
    (hdQ : ∀ i, 0 < dQ i)
    (hQ_eq : P * M + Mᵀ * P = LQ * Matrix.diagonal dQ * LQᵀ) :
    PositiveStable M := by
  intro μ v hv hMv
  have hP_pos := hermitianForm_pos_of_ldlt hLP hdP hP_eq hv
  have hQ_pos := hermitianForm_pos_of_ldlt hLQ hdQ hQ_eq hv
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
    have hμ_re : (μ + star μ).re = 2 * μ.re := by
      simp; ring
    have hμ_im : (μ + star μ).im = 0 := by
      simp
    rw [hμ_re, hμ_im]
    ring
  have hpos_prod : 0 < (2 * μ.re) * a.re := by
    rw [← hre]
    exact hQ_pos.1
  have ha_pos : 0 < a.re := hP_pos.1
  nlinarith

/-! ### Verified Decidable Checkers for Witness Certification -/

/-- Decidable check that `N` is a valid non-edge matrix of a non-clique graph. -/
def checkNonEdge {m : ℕ} (N : Matrix (Fin m) (Fin m) ℚ) : Bool :=
  ((List.finRange m).all fun i => decide (N i i = 0)) &&
  ((List.finRange m).all fun i => (List.finRange m).all fun j =>
    decide (N i j = 0) || decide (N i j = 1)) &&
  ((List.finRange m).any fun i => (List.finRange m).any fun j =>
    decide (N i j = 1))

theorem isNonEdgeMatrix_of_checkNonEdge {m : ℕ} {N : Matrix (Fin m) (Fin m) ℚ}
    (h : checkNonEdge N = true) : IsNonEdgeMatrix N := by
  unfold checkNonEdge at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_finRange,
    forall_true_left, true_and, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hdiag, h01⟩, i, j, hij⟩ := h
  exact ⟨hdiag, h01, ⟨i, j, hij⟩⟩

/-- Decidable check that `y` is a strictly positive solution to `M *ᵥ y = 1`. -/
def checkFullSupportPositive {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ) (y : Fin m → ℚ) : Bool :=
  (List.finRange m).all fun i =>
    decide (0 < y i) &&
    decide (((List.finRange m).foldl (fun acc j => acc + M i j * y j) 0) = 1)

private lemma foldl_add_eq_sum {α : Type*} (l : List α) (f : α → ℚ) (init : ℚ) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    ring

private lemma foldl_finRange_eq_sum {m : ℕ} (f : Fin m → ℚ) :
    (List.finRange m).foldl (fun acc j => acc + f j) 0 = ∑ j : Fin m, f j := by
  rw [foldl_add_eq_sum, zero_add, ← Fin.sum_univ_def]

theorem fullSupportPositive_of_check {m : ℕ} {M : Matrix (Fin m) (Fin m) ℚ} {y : Fin m → ℚ}
    (h : checkFullSupportPositive M y = true) : FullSupportPositive M := by
  unfold checkFullSupportPositive at h
  simp only [List.all_eq_true, List.mem_finRange, forall_true_left,
    Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨y, fun i => (h i).1, ?_⟩
  ext i
  have hi := (h i).2
  rw [foldl_finRange_eq_sum] at hi
  simpa [Matrix.mulVec, dotProduct] using hi

/-- Decidable check that `L` is unit lower triangular. -/
def checkUnitLower {m : ℕ} (L : Matrix (Fin m) (Fin m) ℚ) : Bool :=
  (List.finRange m).all fun i =>
    decide (L i i = 1) &&
    ((List.finRange m).all fun j =>
      if i.val < j.val then decide (L i j = 0) else true)

theorem isUnitLowerTriangular_of_check {m : ℕ} {L : Matrix (Fin m) (Fin m) ℚ}
    (h : checkUnitLower L = true) : IsUnitLowerTriangular L := by
  unfold checkUnitLower at h
  simp only [List.all_eq_true, List.mem_finRange, forall_true_left,
    Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨fun i => (h i).1, fun i j hij => ?_⟩
  have := (h i).2 j
  simpa [hij] using this

/-- Compute the `(i, j)` entry of `L * diag(d) * Lᵀ` skipping upper-triangular zeros of `L`. -/
def ldltEntry {m : ℕ} (L : Matrix (Fin m) (Fin m) ℚ) (d : Fin m → ℚ) (i j : Fin m) : ℚ :=
  (List.finRange m).foldl
    (fun acc k => if k.val ≤ i.val ∧ k.val ≤ j.val then acc + L i k * d k * L j k else acc) 0

lemma ldltEntry_eq {m : ℕ} {L : Matrix (Fin m) (Fin m) ℚ} (hL : IsUnitLowerTriangular L)
    (d : Fin m → ℚ) (i j : Fin m) :
    ldltEntry L d i j = (L * Matrix.diagonal d * Lᵀ) i j := by
  unfold ldltEntry
  have hfold :
      (List.finRange m).foldl
        (fun acc k => if k.val ≤ i.val ∧ k.val ≤ j.val then acc + L i k * d k * L j k else acc) 0 =
      (List.finRange m).foldl
        (fun acc k => acc + (if k.val ≤ i.val ∧ k.val ≤ j.val then L i k * d k * L j k else 0)) 0 := by
    congr 1
    funext acc k
    split_ifs <;> simp
  rw [hfold, foldl_finRange_eq_sum]
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  split_ifs with hk
  · ring
  · have hlt : i < k ∨ j < k := by
      rcases not_and_or.mp hk with hi | hj
      · left; exact Fin.lt_def.mpr (by omega)
      · right; exact Fin.lt_def.mpr (by omega)
    rcases hlt with hik | hjk
    · rw [hL.upper_zero i k hik]; simp
    · rw [hL.upper_zero j k hjk]; simp

/-- Decidable check of an exact rational `LDLᵀ` factorization for a symmetric matrix `A`.
Only checks the lower triangle `j ≤ i` (assuming `Aᵀ = A`). -/
def checkLDLTSymm {m : ℕ} (A L : Matrix (Fin m) (Fin m) ℚ) (d : Fin m → ℚ) : Bool :=
  checkUnitLower L &&
  ((List.finRange m).all fun i => decide (0 < d i)) &&
  ((List.finRange m).all fun i =>
    (List.finRange m).all fun j =>
      if j.val ≤ i.val then decide (A i j = ldltEntry L d i j) else true)

lemma symm_ldlt {m : ℕ} (L : Matrix (Fin m) (Fin m) ℚ) (d : Fin m → ℚ) :
    (L * Matrix.diagonal d * Lᵀ)ᵀ = L * Matrix.diagonal d * Lᵀ := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]

theorem ldlt_of_checkLDLTSymm {m : ℕ} {A L : Matrix (Fin m) (Fin m) ℚ} {d : Fin m → ℚ}
    (hAsymm : Aᵀ = A) (h : checkLDLTSymm A L d = true) :
    IsUnitLowerTriangular L ∧ (∀ i, 0 < d i) ∧ A = L * Matrix.diagonal d * Lᵀ := by
  unfold checkLDLTSymm at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_true_left,
    decide_eq_true_eq] at h
  obtain ⟨⟨hL_chk, hd⟩, hentry⟩ := h
  have hL := isUnitLowerTriangular_of_check hL_chk
  refine ⟨hL, hd, ?_⟩
  ext i j
  by_cases hji : j.val ≤ i.val
  · have h1 := hentry i j
    simp only [hji, ↓reduceIte, decide_eq_true_eq] at h1
    rw [h1, ldltEntry_eq hL d i j]
  · have hij : i.val ≤ j.val := by omega
    have h1 := hentry j i
    simp only [hij, ↓reduceIte, decide_eq_true_eq] at h1
    have hAij : A i j = A j i := by
      simpa using congr_fun (congr_fun hAsymm j) i
    have hRij : (L * Matrix.diagonal d * Lᵀ) i j = (L * Matrix.diagonal d * Lᵀ) j i := by
      simpa using congr_fun (congr_fun (symm_ldlt L d) j) i
    rw [hAij, h1, ldltEntry_eq hL d j i, ← hRij]

/-- Decidable check that `P` is symmetric (`P i j = P j i`). -/
def checkSymm {m : ℕ} (P : Matrix (Fin m) (Fin m) ℚ) : Bool :=
  (List.finRange m).all fun i =>
    (List.finRange m).all fun j =>
      if j.val < i.val then decide (P i j = P j i) else true

theorem symm_of_checkSymm {m : ℕ} {P : Matrix (Fin m) (Fin m) ℚ}
    (h : checkSymm P = true) : Pᵀ = P := by
  unfold checkSymm at h
  simp only [List.all_eq_true, List.mem_finRange, forall_true_left] at h
  ext i j
  rw [Matrix.transpose_apply]
  rcases lt_trichotomy i.val j.val with hlt | heq | hgt
  · have h1 := h j i
    simp only [hlt, ↓reduceIte, decide_eq_true_eq] at h1
    exact h1
  · have : i = j := Fin.ext heq
    subst this; rfl
  · have h1 := h i j
    simp only [hgt, ↓reduceIte, decide_eq_true_eq] at h1
    exact h1.symm

/-- Decidable check of the Lyapunov `LDLᵀ` factorization of `Q = P * M + Mᵀ * P` on `j ≤ i`. -/
def checkLyapunovQ {m : ℕ} (M P LQ : Matrix (Fin m) (Fin m) ℚ) (dQ : Fin m → ℚ) : Bool :=
  checkUnitLower LQ &&
  ((List.finRange m).all fun i => decide (0 < dQ i)) &&
  ((List.finRange m).all fun i =>
    (List.finRange m).all fun j =>
      if j.val ≤ i.val then
        let qij :=
          (List.finRange m).foldl (fun acc k => acc + P i k * M k j + M k i * P k j) 0
        decide (qij = ldltEntry LQ dQ i j)
      else true)

/-- End-to-end decidable Lyapunov `LDLᵀ` certificate verifier implying `PositiveStable M`. -/
def checkLyapunovCert {m : ℕ}
    (M P LP LQ : Matrix (Fin m) (Fin m) ℚ) (dP dQ : Fin m → ℚ) : Bool :=
  checkSymm P && checkLDLTSymm P LP dP && checkLyapunovQ M P LQ dQ

theorem positiveStable_of_checkLyapunovCert {m : ℕ}
    (M P LP LQ : Matrix (Fin m) (Fin m) ℚ) (dP dQ : Fin m → ℚ)
    (h : checkLyapunovCert M P LP LQ dP dQ = true) :
    PositiveStable M := by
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
        rw [hstep, foldl_finRange_eq_sum, Finset.sum_add_distrib]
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
  exact positiveStable_of_lyapunov_ldlt M P LP LQ dP dQ hLP hdP hP_eq hLQ hdQ hQ_eq

/-! ### CTLN Nondegeneracy Conditions and Certifying Rational Linear-System Verifier -/

/-- Local (full-support) nondegeneracy of a CTLN matrix `M = I_n - W`:
`det M ≠ 0` and the unique full-support fixed point has no zero coordinate. -/
def FullSupportNondegenerate {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) : Prop :=
  M.det ≠ 0 ∧ ∀ x : Fin n → ℚ, M.mulVec x = (fun _ => 1) → ∀ i : Fin n, x i ≠ 0

/-- Full-support positivity plus positive-stability automatically implies full-support
nondegeneracy. -/
theorem fullSupportNondegenerate_of_pos_stable {n : ℕ} {M : Matrix (Fin n) (Fin n) ℚ}
    (hpos : FullSupportPositive M) (hstab : PositiveStable M) :
    FullSupportNondegenerate M := by
  refine ⟨positiveStable_det_ne_zero hstab, ?_⟩
  obtain ⟨x₀, hx₀_pos, hx₀_eq⟩ := hpos
  intro x hx i
  have hEq : x = x₀ := positiveStable_unique_fixedPoint hstab hx hx₀_eq
  rw [hEq]
  exact ne_of_gt (hx₀_pos i)

/-- **Global CTLN Nondegeneracy** (Curto–Morrison–Geneson):
For every nonempty subset `σ ⊆ Fin n`:
1. the principal submatrix `M_{σ,σ}` is nonsingular (`det ≠ 0`);
2. the unique solution `xσ` to `M_{σ,σ} *ᵥ xσ = 1` satisfies `xσ i ≠ 0` for all `i ∈ σ`
   (equivalently, every inside column-replacement Cramer determinant is nonzero); and
3. for every outside neuron `i ∉ σ`, `∑ j ∈ σ, M i j * xσ j ≠ 1`, i.e., `(W xσ + 1)_i ≠ 0`
   (equivalently, every outside threshold Cramer determinant is nonzero). -/
def IsNondegenerate {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) : Prop :=
  ∀ σ : Finset (Fin n), σ.Nonempty →
    (M.submatrix (Subtype.val : σ → Fin n) Subtype.val).det ≠ 0 ∧
    ∃ xσ : σ → ℚ,
      (M.submatrix (Subtype.val : σ → Fin n) Subtype.val).mulVec xσ = (fun _ => 1) ∧
      (∀ i : σ, xσ i ≠ 0) ∧
      (∀ i : Fin n, i ∉ σ → (∑ j : σ, M i j.val * xσ j) ≠ 1)

/-- Untrusted Gauss–Jordan elimination oracle on `List (List ℚ)` returning a candidate right
inverse. Soundness is never assumed; it is checked explicitly by `checkRightInverse`. -/
def gaussJordanStep (k col : ℕ) (aug : List (List ℚ)) : Option (List (List ℚ)) :=
  let indexed := aug.zip (List.range aug.length)
  match indexed.find? (fun p => p.2 ≥ col && p.1.getD col 0 != 0) with
  | none => none
  | some (pivRow, pivIdx) =>
    let rowCol := aug.getD col []
    let swapped :=
      aug.mapIdx fun r row =>
        if r == col then pivRow
        else if r == pivIdx then rowCol
        else row
    let pivVal := pivRow.getD col 0
    let normPiv := pivRow.map (· / pivVal)
    let eliminated :=
      swapped.mapIdx fun r row =>
        if r == col then normPiv
        else
          let fac := row.getD col 0
          if fac == 0 then row
          else List.zipWith (fun a b => a - fac * b) row normPiv
    let _ := k
    some eliminated

def gaussInvList (k : ℕ) (rows : List (List ℚ)) : Option (List (List ℚ)) :=
  let aug0 :=
    (List.range k).map fun i =>
      (rows.getD i []) ++ (List.range k).map (fun j => if i == j then (1 : ℚ) else 0)
  let rec go (col : ℕ) (cur : List (List ℚ)) : Option (List (List ℚ)) :=
    if col < k then
      match gaussJordanStep k col cur with
      | none => none
      | some nxt => go (col + 1) nxt
    else
      some (cur.map (fun r => r.drop k))
  termination_by k - col
  go 0 aug0

/-- Convert a list-of-lists matrix into `Matrix (Fin k) (Fin k) ℚ`. -/
def matOfRows (k : ℕ) (rows : List (List ℚ)) : Matrix (Fin k) (Fin k) ℚ :=
  Matrix.of fun i j => (rows.getD i.val []).getD j.val 0

/-- Decidable check that `M * Minv = 1`. -/
def checkRightInverse {k : ℕ} (M Minv : Matrix (Fin k) (Fin k) ℚ) : Bool :=
  (List.finRange k).all fun i =>
    (List.finRange k).all fun j =>
      let entry := (List.finRange k).foldl (fun acc t => acc + M i t * Minv t j) 0
      decide (entry = if i = j then 1 else 0)

theorem mul_eq_one_and_det_ne_zero_of_checkRightInverse {k : ℕ}
    {M Minv : Matrix (Fin k) (Fin k) ℚ} (h : checkRightInverse M Minv = true) :
    M * Minv = 1 ∧ M.det ≠ 0 := by
  unfold checkRightInverse at h
  simp only [List.all_eq_true, List.mem_finRange, forall_true_left, decide_eq_true_eq] at h
  have hmul : M * Minv = 1 := by
    ext i j
    have hij := h i j
    rw [foldl_finRange_eq_sum] at hij
    simpa [Matrix.mul_apply, Matrix.one_apply] using hij
  refine ⟨hmul, ?_⟩
  intro hdet
  have h1 : (M * Minv).det = 1 := by rw [hmul, Matrix.det_one]
  rw [Matrix.det_mul, hdet, zero_mul] at h1
  exact zero_ne_one h1

/-- Certifying inverse finder: runs the untrusted Gauss–Jordan oracle and verifies `M * Minv = 1`. -/
def certifiedInverse {k : ℕ} (M : Matrix (Fin k) (Fin k) ℚ) : Option (Matrix (Fin k) (Fin k) ℚ) :=
  let rows := (List.finRange k).map fun i => (List.finRange k).map fun j => M i j
  match gaussInvList k rows with
  | none => none
  | some invRows =>
    let Minv := matOfRows k invRows
    if checkRightInverse M Minv then some Minv else none

theorem certifiedInverse_spec {k : ℕ} {M Minv : Matrix (Fin k) (Fin k) ℚ}
    (h : certifiedInverse M = some Minv) :
    M * Minv = 1 ∧ M.det ≠ 0 := by
  unfold certifiedInverse at h
  dsimp only at h
  cases hg : gaussInvList k ((List.finRange k).map fun i => (List.finRange k).map fun j => M i j) with
  | none =>
    simp [hg] at h
  | some invRows =>
    simp only [hg] at h
    by_cases hchk : checkRightInverse M (matOfRows k invRows) = true
    · simp only [hchk, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact mul_eq_one_and_det_ne_zero_of_checkRightInverse hchk
    · simp [hchk] at h

end CTLN
