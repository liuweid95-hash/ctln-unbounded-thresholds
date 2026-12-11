import CTLN.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Fixed-q Nondegeneracy Lemma (Lemma 2.1)

This file formalizes **Lemma 2.1 (Fixed-q Nondegeneracy Lemma)** from
*Unbounded Parameter Thresholds for Non-Clique Stable Fixed Points in Combinatorial
Threshold-Linear Networks* (Weida Liu, v1.3, Section 2):

Along the fixed-`q` parameter curve `δ(ε) = q * ε / (1 - ε)` with `q > 1`, every loopless
(in fact, arbitrary) rational `n × n` matrix `N` yields a globally nondegenerate CTLN
(`IsNondegenerate`) for all but finitely many `ε ∈ (0, 1)`. Consequently, every nonempty
open subinterval `(a, b) ⊆ (0, 1)` contains a rational `ε` at which the CTLN is globally
nondegenerate at the exact inhibition ratio `q`.

## Proof Architecture (Pure `Polynomial ℚ`)
1. **Part A**: Exact determinant formulas for `a • 1 + b • J_r` and its all-ones column
   replacement, via elementary unit-triangular factorizations (valid for all `a, b : ℚ`,
   without division).
2. **Part B**: Denominator-cleared polynomial matrix `ctlnPolyMatrix N q`, matching
   `(1 - ε) • ctlnMatrix N ε (q * ε / (1 - ε))` for `ε ≠ 1` and collapsing the `N`-term
   identically at the algebraic test point `ε_* = 1 + q`.
3. **Part C**: Evaluation of principal minor polynomials `detPoly` and column-replacement
   polynomials `colRepPoly` at `ε_* = 1 + q`, proving both are nonzero polynomials over `ℚ`.
4. **Part D**: Cramer's rule bridge reducing `IsNondegenerate` (all three conditions,
   including the outside threshold inequality) to nonvanishing of principal and
   column-replacement determinants across all nonempty subsets `σ ⊆ Fin n`.
-/

namespace CTLN

open Matrix BigOperators Polynomial

/-! ### Part A: Determinant Formulas for `a • 1 + b • J_r` -/

/-- Elementary lower-triangular helper: a `Fin r × Fin r` matrix with `1` on the diagonal
and zeros strictly above the diagonal has determinant `1`. -/
private lemma det_eq_one_of_unitLower {r : ℕ} (L : Matrix (Fin r) (Fin r) ℚ)
    (hdiag : ∀ i : Fin r, L i i = 1)
    (hupper : ∀ i j : Fin r, i < j → L i j = 0) :
    L.det = 1 := by
  have htri : L.IsLowerTriangular := by
    intro i j hij
    exact hupper i j (OrderDual.toDual_lt_toDual.mp hij)
  rw [Matrix.det_of_isLowerTriangular L htri]
  simp [hdiag]

/-- Elementary upper-triangular helper: a `Fin r × Fin r` matrix with zeros strictly below
the diagonal has determinant equal to the product of its diagonal entries. -/
private lemma det_eq_prod_diag_of_upper {r : ℕ} (U : Matrix (Fin r) (Fin r) ℚ)
    (hlower : ∀ i j : Fin r, j < i → U i j = 0) :
    U.det = ∏ i : Fin r, U i i := by
  have htri : U.IsUpperTriangular := by
    intro i j hij
    exact hlower i j hij
  exact Matrix.det_of_isUpperTriangular htri

/-- Exact determinant of `a • I_r + b • J_r` for `r > 0`:
`det(a I_r + b J_r) = a^(r - 1) * (a + r * b)`. -/
theorem det_smul_one_add_smul_allOnes {r : ℕ} (hr : 0 < r) (a b : ℚ) :
    (a • (1 : Matrix (Fin r) (Fin r) ℚ) + b • allOnesMatrix r).det =
      a ^ (r - 1) * (a + (r : ℚ) * b) := by
  cases r with
  | zero => exact absurd hr (lt_irrefl 0)
  | succ m =>
    set M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ :=
      a • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ) + b • allOnesMatrix (m + 1)
    let L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ :=
      Matrix.of fun i j =>
        if i = j then 1 else if j = 0 then -1 else 0
    let R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ :=
      Matrix.of fun i j =>
        if i = j then 1 else if j = 0 then 1 else 0
    have hLdet : L.det = 1 := by
      apply det_eq_one_of_unitLower
      · intro i; simp [L]
      · intro i j hij
        have hne : i ≠ j := ne_of_lt hij
        have hj0 : j ≠ 0 := by
          intro h0; subst h0; exact Fin.not_lt_zero i hij
        simp [L, hne, hj0]
    have hRdet : R.det = 1 := by
      apply det_eq_one_of_unitLower
      · intro i; simp [R]
      · intro i j hij
        have hne : i ≠ j := ne_of_lt hij
        have hj0 : j ≠ 0 := by
          intro h0; subst h0; exact Fin.not_lt_zero i hij
        simp [R, hne, hj0]
    have hLM : ∀ i j : Fin (m + 1),
        (L * M) i j =
          if i = 0 then (if j = 0 then a + b else b)
          else if j = i then a else if j = 0 then -a else 0 := by
      intro i j
      rw [Matrix.mul_apply]
      by_cases hi0 : i = 0
      · subst hi0
        have hsum : ∑ k : Fin (m + 1), L 0 k * M k j = M 0 j := by
          rw [Finset.sum_eq_single (0 : Fin (m + 1))]
          · simp [L]
          · intro k _ hk0
            simp [L, hk0, Ne.symm hk0]
          · intro h; exact absurd (Finset.mem_univ 0) h
        rw [hsum]
        by_cases hj0 : j = 0 <;> simp [M, allOnesMatrix, hj0, eq_comm]
      · have hsum : ∑ k : Fin (m + 1), L i k * M k j = M i j - M 0 j := by
          have hpair : ∑ k : Fin (m + 1), L i k * M k j =
              ∑ k ∈ ({i, (0 : Fin (m + 1))} : Finset (Fin (m + 1))), L i k * M k j := by
            refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
            intro k _ hk
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            simp [L, Ne.symm hk.1, hk.2]
          rw [hpair, Finset.sum_pair hi0]
          simp [L, hi0]
          ring
        rw [hsum]
        by_cases hji : j = i
        · subst hji
          simp [M, allOnesMatrix, hi0, Ne.symm hi0]
        · by_cases hj0 : j = 0
          · subst hj0
            simp [M, allOnesMatrix, hi0, hji]
          · simp [M, allOnesMatrix, hi0, hji, hj0, Ne.symm hji, Ne.symm hj0]
    have hLMR : ∀ i j : Fin (m + 1),
        (L * M * R) i j =
          if j = 0 then (if i = 0 then a + ((m + 1 : ℕ) : ℚ) * b else 0)
          else if i = 0 then b
          else if i = j then a else 0 := by
      intro i j
      rw [Matrix.mul_apply]
      by_cases hj0 : j = 0
      · subst hj0
        have hRcol : ∀ k : Fin (m + 1), R k 0 = 1 := by
          intro k; by_cases hk : k = 0 <;> simp [R, hk]
        simp_rw [hRcol, mul_one, hLM]
        by_cases hi0 : i = 0
        · subst hi0
          simp only [↓reduceIte]
          have hsplit :
              ∑ k : Fin (m + 1), (if k = 0 then a + b else b) =
                (a + b) + ∑ k ∈ Finset.univ.erase (0 : Fin (m + 1)), b := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 1)))]
            simp only [↓reduceIte, add_right_inj]
            refine Finset.sum_congr rfl fun k hk => ?_
            simp [Finset.ne_of_mem_erase hk]
          rw [hsplit, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0),
              Finset.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
          push_cast
          ring
        · simp only [hi0, ↓reduceIte]
          have hpair :
              ∑ k : Fin (m + 1), (if k = i then a else if k = 0 then -a else 0) =
                ∑ k ∈ ({i, (0 : Fin (m + 1))} : Finset (Fin (m + 1))),
                  (if k = i then a else if k = 0 then -a else 0) := by
            refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
            intro k _ hk
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            simp [hk.1, hk.2]
          rw [hpair, Finset.sum_pair hi0]
          simp [Ne.symm hi0]
      · have hsum : ∑ k : Fin (m + 1), (L * M) i k * R k j = (L * M) i j := by
          rw [Finset.sum_eq_single j]
          · simp [R]
          · intro k _ hkj
            simp [R, hkj, hj0]
          · intro h; exact absurd (Finset.mem_univ j) h
        rw [hsum, hLM i j]
        by_cases hi0 : i = 0
        · subst hi0; simp [hj0]
        · by_cases hij : i = j
          · subst hij; simp [hj0]
          · simp [hj0, hi0, hij, Ne.symm hij]
    have hdet_eq : M.det = (L * M * R).det := by
      rw [Matrix.det_mul, Matrix.det_mul, hLdet, hRdet, one_mul, mul_one]
    rw [hdet_eq]
    rw [det_eq_prod_diag_of_upper (L * M * R)]
    · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin (m + 1)))]
      have h0 : (L * M * R) 0 0 = a + ((m + 1 : ℕ) : ℚ) * b := by
        simp [hLMR]
      have hrest :
          ∏ i ∈ Finset.univ.erase (0 : Fin (m + 1)), (L * M * R) i i = a ^ m := by
        have hconst :
            ∏ i ∈ Finset.univ.erase (0 : Fin (m + 1)), (L * M * R) i i =
              ∏ _i ∈ Finset.univ.erase (0 : Fin (m + 1)), a := by
          refine Finset.prod_congr rfl fun i hi => ?_
          have hi0 : i ≠ 0 := Finset.ne_of_mem_erase hi
          simp [hLMR, hi0]
        rw [hconst, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ 0),
            Finset.card_fin, Nat.add_sub_cancel]
      rw [h0, hrest, Nat.add_sub_cancel, mul_comm]
    · intro i j hji
      have hi0 : i ≠ 0 := by
        intro h0; subst h0; exact Fin.not_lt_zero j hji
      have hij : i ≠ j := ne_of_gt hji
      rw [hLMR i j]
      by_cases hj0 : j = 0 <;> simp [hj0, hi0, hij]

/-- Exact determinant of `a • I_r + b • J_r` with column `i` replaced by the all-ones vector:
`det(updateCol (a I_r + b J_r) i 1) = a^(r - 1)`. -/
theorem det_updateCol_ones_smul_one_add_smul_allOnes {r : ℕ} (hr : 0 < r)
    (a b : ℚ) (i : Fin r) :
    (Matrix.updateCol (a • (1 : Matrix (Fin r) (Fin r) ℚ) + b • allOnesMatrix r)
      i (fun _ => 1)).det = a ^ (r - 1) := by
  cases r with
  | zero => exact absurd hr (lt_irrefl 0)
  | succ m =>
    let e : Fin (m + 1) ≃ Fin (m + 1) := Equiv.swap i 0
    set M' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ :=
      Matrix.updateCol
        (a • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ) + b • allOnesMatrix (m + 1))
        i (fun _ => 1)
    -- Reindex by `swap i 0` so the all-ones column becomes column `0`.
    set M0 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ := Matrix.reindex e e M'
    have hM0_det : M'.det = M0.det := (Matrix.det_reindex_self e M').symm
    have hM0_entry : ∀ u v : Fin (m + 1),
        M0 u v = if v = 0 then 1 else (if u = v then a + b else b) := by
      intro u v
      change M' (e.symm u) (e.symm v) = _
      by_cases hv0 : v = 0
      · subst hv0
        have hev : e.symm 0 = i := by simp [e]
        rw [hev]
        simp [M']
      · have hev : e.symm v ≠ i := by
          intro h
          apply hv0
          have := congrArg e h
          simpa [e] using this
        have heq : (e.symm u = e.symm v) ↔ (u = v) := e.symm.injective.eq_iff
        simp only [M', Matrix.updateCol_apply, hev, hv0, ↓reduceIte, Matrix.add_apply,
          Matrix.smul_apply, Matrix.one_apply, allOnesMatrix, Matrix.of_apply, smul_eq_mul,
          mul_one, heq]
        by_cases huv : u = v <;> simp [huv]
    -- Subtract `b` times column `0` from every other column `v ≠ 0` by right-multiplying by `U`.
    let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ :=
      Matrix.of fun k v =>
        if k = v then 1 else if k = 0 then -b else 0
    have hUdet : U.det = 1 := by
      rw [det_eq_prod_diag_of_upper U]
      · simp [U]
      · intro k v hvk
        have hne : k ≠ v := ne_of_gt hvk
        have hk0 : k ≠ 0 := by
          intro h0; subst h0; exact Fin.not_lt_zero v hvk
        simp [U, hne, hk0]
    have hM0U : ∀ u v : Fin (m + 1),
        (M0 * U) u v = if v = 0 then 1 else if u = v then a else 0 := by
      intro u v
      rw [Matrix.mul_apply]
      by_cases hv0 : v = 0
      · subst hv0
        have hsum : ∑ k : Fin (m + 1), M0 u k * U k 0 = M0 u 0 := by
          rw [Finset.sum_eq_single (0 : Fin (m + 1))]
          · simp [U]
          · intro k _ hk0
            simp [U, hk0]
          · intro h; exact absurd (Finset.mem_univ 0) h
        rw [hsum, hM0_entry u 0]
        simp
      · have hsum : ∑ k : Fin (m + 1), M0 u k * U k v = M0 u v - b * M0 u 0 := by
          have hpair : ∑ k : Fin (m + 1), M0 u k * U k v =
              ∑ k ∈ ({v, (0 : Fin (m + 1))} : Finset (Fin (m + 1))), M0 u k * U k v := by
            refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
            intro k _ hk
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            simp [U, hk.1, hk.2]
          rw [hpair, Finset.sum_pair hv0]
          simp [U, Ne.symm hv0]
          ring
        rw [hsum, hM0_entry u v, hM0_entry u 0]
        by_cases huv : u = v <;> simp [hv0, huv]
    -- `M0 * U` is lower triangular with diagonal `(1, a, ..., a)`.
    have htri : (M0 * U).IsLowerTriangular := by
      intro u v huv
      have hlt : u < v := OrderDual.toDual_lt_toDual.mp huv
      have hv0 : v ≠ 0 := by
        intro h0; subst h0; exact Fin.not_lt_zero u hlt
      have huv_ne : u ≠ v := ne_of_lt hlt
      rw [hM0U u v]
      simp [hv0, huv_ne]
    rw [hM0_det]
    have hmul_det : M0.det = (M0 * U).det := by
      rw [Matrix.det_mul, hUdet, mul_one]
    rw [hmul_det, Matrix.det_of_isLowerTriangular (M0 * U) htri]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin (m + 1)))]
    have h0 : (M0 * U) 0 0 = 1 := by simp [hM0U]
    have hrest : ∏ u ∈ Finset.univ.erase (0 : Fin (m + 1)), (M0 * U) u u = a ^ m := by
      have hconst :
          ∏ u ∈ Finset.univ.erase (0 : Fin (m + 1)), (M0 * U) u u =
            ∏ _u ∈ Finset.univ.erase (0 : Fin (m + 1)), a := by
        refine Finset.prod_congr rfl fun u hu => ?_
        have hu0 : u ≠ 0 := Finset.ne_of_mem_erase hu
        simp [hM0U, hu0]
      rw [hconst, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ 0),
          Finset.card_fin, Nat.add_sub_cancel]
    rw [h0, hrest, one_mul, Nat.add_sub_cancel]

/-- Scaling all columns except column `i` of a matrix by a nonzero scalar `c` scales the
determinant by `c ^ (card α - 1)`. -/
private lemma det_updateCol_smul_matrix {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℚ) (c : ℚ) (hc : c ≠ 0) (i : α) (v : α → ℚ) :
    (Matrix.updateCol (c • A) i v).det =
      c ^ (Fintype.card α - 1) * (Matrix.updateCol A i v).det := by
  have hcard : 1 ≤ Fintype.card α := Fintype.card_pos_iff.mpr ⟨i⟩
  have h1 : Matrix.updateCol (c • A) i v = c • Matrix.updateCol A i (c⁻¹ • v) := by
    ext r j
    by_cases hji : j = i
    · subst hji
      simp [mul_inv_cancel_left₀ hc]
    · simp [hji]
  rw [h1, Matrix.det_smul, Matrix.det_updateCol_smul]
  have hpow : c ^ Fintype.card α * c⁻¹ = c ^ (Fintype.card α - 1) := by
    calc c ^ Fintype.card α * c⁻¹
        = c ^ (Fintype.card α - 1 + 1) * c⁻¹ := by rw [Nat.sub_add_cancel hcard]
      _ = c ^ (Fintype.card α - 1) * c * c⁻¹ := by rw [pow_succ]
      _ = c ^ (Fintype.card α - 1) := by rw [mul_assoc, mul_inv_cancel₀ hc, mul_one]
  calc c ^ Fintype.card α * (c⁻¹ * (Matrix.updateCol A i v).det)
      = (c ^ Fintype.card α * c⁻¹) * (Matrix.updateCol A i v).det := by ring
    _ = c ^ (Fintype.card α - 1) * (Matrix.updateCol A i v).det := by rw [hpow]

/-! ### Part B: Denominator-Cleared Polynomial Matrix `ctlnPolyMatrix` -/

/-- Denominator-cleared polynomial matrix `(1 - X) • (I_n - W(G, X, qX/(1 - X)))` over `ℚ[X]`. -/
noncomputable def ctlnPolyMatrix {n : ℕ} (N : Matrix (Fin n) (Fin n) ℚ) (q : ℚ) :
    Matrix (Fin n) (Fin n) (Polynomial ℚ) :=
  ((X : Polynomial ℚ) * (1 - X)) • (1 : Matrix (Fin n) (Fin n) (Polynomial ℚ)) +
  ((1 - (X : Polynomial ℚ)) ^ 2) • (allOnesMatrix n).map Polynomial.C +
  (C q * X + X * (1 - X)) • N.map Polynomial.C

/-- Evaluating `ctlnPolyMatrix N q` at any `ε ≠ 1` recovers `(1 - ε) • ctlnMatrix N ε (qε/(1-ε))`. -/
lemma eval_ctlnPolyMatrix {n : ℕ} (N : Matrix (Fin n) (Fin n) ℚ) (q ε : ℚ) (hε : ε ≠ 1) :
    (Polynomial.evalRingHom ε).mapMatrix (ctlnPolyMatrix N q) =
      (1 - ε) • ctlnMatrix N ε (q * ε / (1 - ε)) := by
  have h1 : 1 - ε ≠ 0 := sub_ne_zero.mpr hε.symm
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, ctlnPolyMatrix, ctlnMatrix,
    Matrix.add_apply, Matrix.smul_apply, allOnesMatrix, Matrix.of_apply, smul_eq_mul,
    Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C]
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.one_apply_eq, Polynomial.eval_one, mul_one]
    field_simp [h1]
  · simp only [Matrix.one_apply_ne hij, Polynomial.eval_zero, mul_zero, zero_add]
    field_simp [h1]

/-- At the algebraic test point `ε_* = 1 + q`, the `N`-term of `ctlnPolyMatrix N q` vanishes
identically, leaving `(-q) • ((1 + q) • I_n + (-q) • J_n)`. -/
lemma eval_ctlnPolyMatrix_testPoint {n : ℕ} (N : Matrix (Fin n) (Fin n) ℚ) (q : ℚ) :
    (Polynomial.evalRingHom (1 + q)).mapMatrix (ctlnPolyMatrix N q) =
      (-q) • ((1 + q) • (1 : Matrix (Fin n) (Fin n) ℚ) + (-q) • allOnesMatrix n) := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, ctlnPolyMatrix,
    Matrix.add_apply, Matrix.smul_apply, allOnesMatrix, Matrix.of_apply, smul_eq_mul,
    Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C]
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.one_apply_eq, Polynomial.eval_one, mul_one]
    ring
  · simp only [Matrix.one_apply_ne hij, Polynomial.eval_zero, mul_zero, zero_add]
    ring

/-! ### Part C: Nonvanishing of Principal & Column-Replacement Polynomials -/

/-- Principal minor polynomial `det((ctlnPolyMatrix N q)_{σ, σ})` over `ℚ[X]`. -/
noncomputable def detPoly {n : ℕ} (N : Matrix (Fin n) (Fin n) ℚ) (q : ℚ)
    (σ : Finset (Fin n)) : Polynomial ℚ :=
  ((ctlnPolyMatrix N q).submatrix (Subtype.val : σ → Fin n) Subtype.val).det

/-- Column-replacement Cramer polynomial `det(updateCol (ctlnPolyMatrix N q)_{σ, σ} i 1)` over `ℚ[X]`. -/
noncomputable def colRepPoly {n : ℕ} (N : Matrix (Fin n) (Fin n) ℚ) (q : ℚ)
    (σ : Finset (Fin n)) (i : σ) : Polynomial ℚ :=
  (Matrix.updateCol ((ctlnPolyMatrix N q).submatrix (Subtype.val : σ → Fin n) Subtype.val)
    i (fun _ => 1)).det

/-- Submatrix of `a • I_n + b • J_n` reindexed to `Fin σ.card` is `a • I_{σ.card} + b • J_{σ.card}`. -/
private lemma reindex_submatrix_smul_one_add_allOnes {n : ℕ} (σ : Finset (Fin n)) (a b : ℚ) :
    Matrix.reindex σ.equivFin σ.equivFin
      (((a • (1 : Matrix (Fin n) (Fin n) ℚ) + b • allOnesMatrix n).submatrix
        (Subtype.val : σ → Fin n) Subtype.val)) =
      a • (1 : Matrix (Fin σ.card) (Fin σ.card) ℚ) + b • allOnesMatrix σ.card := by
  ext u v
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, allOnesMatrix, Matrix.of_apply, smul_eq_mul, mul_one]
  have heq : ((σ.equivFin.symm u : σ).val = (σ.equivFin.symm v : σ).val) ↔ (u = v) := by
    rw [Subtype.ext_iff.symm, σ.equivFin.symm.injective.eq_iff]
  by_cases huv : u = v <;> simp [heq, huv]

/-- Evaluation of `detPoly N q σ` at `ε ≠ 1`. -/
lemma eval_detPoly {n : ℕ} (N : Matrix (Fin n) (Fin n) ℚ) (q ε : ℚ) (hε : ε ≠ 1)
    (σ : Finset (Fin n)) :
    Polynomial.eval ε (detPoly N q σ) =
      (1 - ε) ^ σ.card *
        ((ctlnMatrix N ε (q * ε / (1 - ε))).submatrix
          (Subtype.val : σ → Fin n) Subtype.val).det := by
  unfold detPoly
  have hmap := (Polynomial.evalRingHom ε).map_det
    ((ctlnPolyMatrix N q).submatrix (Subtype.val : σ → Fin n) Subtype.val)
  simp only [Polynomial.coe_evalRingHom] at hmap
  rw [hmap]
  have hsub :
      (Polynomial.evalRingHom ε).mapMatrix
        ((ctlnPolyMatrix N q).submatrix (Subtype.val : σ → Fin n) Subtype.val) =
      (1 - ε) • ((ctlnMatrix N ε (q * ε / (1 - ε))).submatrix
        (Subtype.val : σ → Fin n) Subtype.val) := by
    have hev := eval_ctlnPolyMatrix N q ε hε
    ext i j
    have := congr_fun (congr_fun hev i.val) j.val
    simpa [Matrix.submatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply] using this
  rw [hsub, Matrix.det_smul, Fintype.card_coe]

/-- Evaluation of `colRepPoly N q σ i` at `ε ≠ 1`. -/
lemma eval_colRepPoly {n : ℕ} (N : Matrix (Fin n) (Fin n) ℚ) (q ε : ℚ) (hε : ε ≠ 1)
    (σ : Finset (Fin n)) (i : σ) :
    Polynomial.eval ε (colRepPoly N q σ i) =
      (1 - ε) ^ (σ.card - 1) *
        (Matrix.updateCol
          ((ctlnMatrix N ε (q * ε / (1 - ε))).submatrix
            (Subtype.val : σ → Fin n) Subtype.val) i (fun _ => 1)).det := by
  have h1 : 1 - ε ≠ 0 := sub_ne_zero.mpr hε.symm
  unfold colRepPoly
  have hmap := (Polynomial.evalRingHom ε).map_det
    (Matrix.updateCol
      ((ctlnPolyMatrix N q).submatrix (Subtype.val : σ → Fin n) Subtype.val) i (fun _ => 1))
  simp only [Polynomial.coe_evalRingHom] at hmap
  rw [hmap]
  have hsub :
      (Polynomial.evalRingHom ε).mapMatrix
        (Matrix.updateCol
          ((ctlnPolyMatrix N q).submatrix (Subtype.val : σ → Fin n) Subtype.val) i (fun _ => 1)) =
      Matrix.updateCol
        ((1 - ε) • ((ctlnMatrix N ε (q * ε / (1 - ε))).submatrix
          (Subtype.val : σ → Fin n) Subtype.val)) i (fun _ => 1) := by
    have hev := eval_ctlnPolyMatrix N q ε hε
    ext r j
    by_cases hji : j = i
    · subst hji
      simp [RingHom.mapMatrix_apply, Matrix.map_apply]
    · have := congr_fun (congr_fun hev r.val) j.val
      simpa [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.updateCol_apply, hji,
        Matrix.submatrix_apply] using this
  rw [hsub, det_updateCol_smul_matrix _ (1 - ε) h1 i (fun _ => 1), Fintype.card_coe]

/-- Evaluation of `detPoly N q σ` at `ε_* = 1 + q` is nonzero for `q > 1` and nonempty `σ`. -/
lemma eval_detPoly_testPoint_ne_zero {n : ℕ} (N : Matrix (Fin n) (Fin n) ℚ) (q : ℚ)
    (hq : 1 < q) (σ : Finset (Fin n)) (hσ : σ.Nonempty) :
    Polynomial.eval (1 + q) (detPoly N q σ) ≠ 0 := by
  have hr : 0 < σ.card := Finset.card_pos.mpr hσ
  unfold detPoly
  have hmap := (Polynomial.evalRingHom (1 + q)).map_det
    ((ctlnPolyMatrix N q).submatrix (Subtype.val : σ → Fin n) Subtype.val)
  simp only [Polynomial.coe_evalRingHom] at hmap
  rw [hmap]
  have hsub :
      (Polynomial.evalRingHom (1 + q)).mapMatrix
        ((ctlnPolyMatrix N q).submatrix (Subtype.val : σ → Fin n) Subtype.val) =
      (-q) • (((1 + q) • (1 : Matrix (Fin n) (Fin n) ℚ) + (-q) • allOnesMatrix n).submatrix
        (Subtype.val : σ → Fin n) Subtype.val) := by
    have hev := eval_ctlnPolyMatrix_testPoint N q
    ext i j
    have := congr_fun (congr_fun hev i.val) j.val
    simpa [Matrix.submatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply] using this
  rw [hsub, Matrix.det_smul, Fintype.card_coe]
  rw [← Matrix.det_reindex_self σ.equivFin,
      reindex_submatrix_smul_one_add_allOnes σ (1 + q) (-q),
      det_smul_one_add_smul_allOnes hr (1 + q) (-q)]
  have hnq : -q ≠ 0 := by linarith
  have h1q : 1 + q ≠ 0 := by linarith
  have hlin : (1 + q) + (σ.card : ℚ) * (-q) ≠ 0 := by
    by_cases hcard1 : σ.card = 1
    · rw [hcard1]; norm_num
    · have hge2 : (2 : ℕ) ≤ σ.card := by omega
      have hge2q : (2 : ℚ) ≤ (σ.card : ℚ) := by exact_mod_cast hge2
      nlinarith
  exact mul_ne_zero (pow_ne_zero _ hnq) (mul_ne_zero (pow_ne_zero _ h1q) hlin)

/-- `detPoly N q σ` is a nonzero polynomial in `ℚ[X]` whenever `q > 1` and `σ` is nonempty. -/
lemma detPoly_ne_zero {n : ℕ} (N : Matrix (Fin n) (Fin n) ℚ) (q : ℚ)
    (hq : 1 < q) (σ : Finset (Fin n)) (hσ : σ.Nonempty) :
    detPoly N q σ ≠ 0 := by
  intro h0
  have hev := eval_detPoly_testPoint_ne_zero N q hq σ hσ
  rw [h0, Polynomial.eval_zero] at hev
  exact hev rfl

/-- Evaluation of `colRepPoly N q σ i` at `ε_* = 1 + q` is nonzero for `q > 1`. -/
lemma eval_colRepPoly_testPoint_ne_zero {n : ℕ} (N : Matrix (Fin n) (Fin n) ℚ) (q : ℚ)
    (hq : 1 < q) (σ : Finset (Fin n)) (i : σ) :
    Polynomial.eval (1 + q) (colRepPoly N q σ i) ≠ 0 := by
  have hr : 0 < σ.card := Finset.card_pos.mpr ⟨i.val, i.property⟩
  have hnq : -q ≠ 0 := by linarith
  have h1q : 1 + q ≠ 0 := by linarith
  unfold colRepPoly
  have hmap := (Polynomial.evalRingHom (1 + q)).map_det
    (Matrix.updateCol
      ((ctlnPolyMatrix N q).submatrix (Subtype.val : σ → Fin n) Subtype.val) i (fun _ => 1))
  simp only [Polynomial.coe_evalRingHom] at hmap
  rw [hmap]
  have hsub :
      (Polynomial.evalRingHom (1 + q)).mapMatrix
        (Matrix.updateCol
          ((ctlnPolyMatrix N q).submatrix (Subtype.val : σ → Fin n) Subtype.val) i (fun _ => 1)) =
      Matrix.updateCol
        ((-q) • (((1 + q) • (1 : Matrix (Fin n) (Fin n) ℚ) + (-q) • allOnesMatrix n).submatrix
          (Subtype.val : σ → Fin n) Subtype.val)) i (fun _ => 1) := by
    have hev := eval_ctlnPolyMatrix_testPoint N q
    ext r j
    by_cases hji : j = i
    · subst hji
      simp [RingHom.mapMatrix_apply, Matrix.map_apply]
    · have := congr_fun (congr_fun hev r.val) j.val
      simpa [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.updateCol_apply, hji,
        Matrix.submatrix_apply] using this
  rw [hsub, det_updateCol_smul_matrix _ (-q) hnq i (fun _ => 1), Fintype.card_coe]
  rw [← Matrix.det_reindex_self σ.equivFin]
  have hreidx :
      Matrix.reindex σ.equivFin σ.equivFin
        (Matrix.updateCol
          (((1 + q) • (1 : Matrix (Fin n) (Fin n) ℚ) + (-q) • allOnesMatrix n).submatrix
            (Subtype.val : σ → Fin n) Subtype.val) i (fun _ => 1)) =
      Matrix.updateCol
        ((1 + q) • (1 : Matrix (Fin σ.card) (Fin σ.card) ℚ) + (-q) • allOnesMatrix σ.card)
        (σ.equivFin i) (fun _ => 1) := by
    ext u v
    by_cases hvi : v = σ.equivFin i
    · subst hvi
      simp [Matrix.reindex_apply, Matrix.submatrix_apply]
    · have hsymm : σ.equivFin.symm v ≠ i := by
        intro h; apply hvi; exact σ.equivFin.symm_apply_eq.mp h
      have hbase := congr_fun (congr_fun (reindex_submatrix_smul_one_add_allOnes σ (1 + q) (-q)) u) v
      simpa [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.updateCol_apply, hvi, hsymm]
        using hbase
  rw [hreidx, det_updateCol_ones_smul_one_add_smul_allOnes hr (1 + q) (-q) (σ.equivFin i)]
  exact mul_ne_zero (pow_ne_zero _ hnq) (pow_ne_zero _ h1q)

/-- `colRepPoly N q σ i` is a nonzero polynomial in `ℚ[X]` whenever `q > 1`. -/
lemma colRepPoly_ne_zero {n : ℕ} (N : Matrix (Fin n) (Fin n) ℚ) (q : ℚ)
    (hq : 1 < q) (σ : Finset (Fin n)) (i : σ) :
    colRepPoly N q σ i ≠ 0 := by
  intro h0
  have hev := eval_colRepPoly_testPoint_ne_zero N q hq σ i
  rw [h0, Polynomial.eval_zero] at hev
  exact hev rfl

/-! ### Part D: Cramer's Rule Bridge to `IsNondegenerate` and Main Theorems -/

/-- **Algebraic Bridge (Cramer's Rule)**:
If every nonempty principal submatrix `M_{σ, σ}` and every all-ones column replacement
`updateCol M_{σ, σ} i 1` has nonzero determinant, then `M` is globally nondegenerate
(`IsNondegenerate M`). In particular, the outside-neuron inequality
`∀ i ∉ σ, ∑ j ∈ σ, M i j * xσ j ≠ 1` follows automatically by passing to `τ = insert i σ`. -/
theorem isNondegenerate_of_det_and_colRep_ne_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ)
    (hdet : ∀ σ : Finset (Fin n), σ.Nonempty →
      (M.submatrix (Subtype.val : σ → Fin n) Subtype.val).det ≠ 0)
    (hcol : ∀ σ : Finset (Fin n), σ.Nonempty → ∀ i : σ,
      (Matrix.updateCol (M.submatrix (Subtype.val : σ → Fin n) Subtype.val)
        i (fun _ => 1)).det ≠ 0) :
    IsNondegenerate M := by
  -- Helper: for any nonempty `ρ`, construct `xρ` solving `M_{ρ,ρ} *ᵥ xρ = 1` with `∀ i, xρ i ≠ 0`.
  have hexist : ∀ ρ : Finset (Fin n), ρ.Nonempty →
      ∃ xρ : ρ → ℚ,
        (M.submatrix (Subtype.val : ρ → Fin n) Subtype.val).mulVec xρ = (fun _ => 1) ∧
        (∀ i : ρ, xρ i ≠ 0) := by
    intro ρ hρ
    set A : Matrix ρ ρ ℚ := M.submatrix (Subtype.val : ρ → Fin n) Subtype.val
    have hAdet : A.det ≠ 0 := hdet ρ hρ
    refine ⟨(A.det)⁻¹ • A.cramer (fun _ => 1), ?_, ?_⟩
    · rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ hAdet, one_smul]
    · intro i
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply]
      exact mul_ne_zero (inv_ne_zero hAdet) (hcol ρ hρ i)
  intro σ hσ
  refine ⟨hdet σ hσ, ?_⟩
  obtain ⟨xσ, hxσ_eq, hxσ_ne⟩ := hexist σ hσ
  refine ⟨xσ, hxσ_eq, hxσ_ne, ?_⟩
  intro i hi_not_mem hsum
  set τ : Finset (Fin n) := insert i σ
  have hτ : τ.Nonempty := ⟨i, Finset.mem_insert_self i σ⟩
  set Aτ : Matrix τ τ ℚ := M.submatrix (Subtype.val : τ → Fin n) Subtype.val
  have hAτ_det : Aτ.det ≠ 0 := hdet τ hτ
  obtain ⟨xτ, hxτ_eq, hxτ_ne⟩ := hexist τ hτ
  -- Extend `xσ` by `0` at `i` to a vector `z : τ → ℚ`.
  let z : τ → ℚ := fun k => if hk : k.val ∈ σ then xσ ⟨k.val, hk⟩ else 0
  have hz_eq : Aτ.mulVec z = (fun _ => 1) := by
    ext r
    have hmul_eq : (Aτ.mulVec z) r = ∑ j : σ, M r.val j.val * xσ j := by
      simp only [Matrix.mulVec, dotProduct, Aτ, Matrix.submatrix_apply]
      -- Convert both subtype sums to `Finset.sum` over `τ` and `σ`.
      rw [Finset.sum_coe_sort τ (fun k => M r.val k * (if hk : k ∈ σ then xσ ⟨k, hk⟩ else 0))]
      rw [Finset.sum_insert hi_not_mem]
      simp only [hi_not_mem, ↓reduceDIte, mul_zero, zero_add]
      rw [← Finset.sum_coe_sort σ (fun k => M r.val k * (if hk : k ∈ σ then xσ ⟨k, hk⟩ else 0))]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [j.property]
    rw [hmul_eq]
    by_cases hrσ : r.val ∈ σ
    · have hrow := congr_fun hxσ_eq ⟨r.val, hrσ⟩
      simpa [Matrix.mulVec, dotProduct, Matrix.submatrix_apply] using hrow
    · have hri : r.val = i := by
        have hrτ : r.val ∈ insert i σ := r.property
        rcases Finset.mem_insert.mp hrτ with h | h
        · exact h
        · exact absurd h hrσ
      rw [hri]
      exact hsum
  -- Uniqueness of solutions to `Aτ *ᵥ · = 1` forces `z = xτ`.
  have hz_eq_xτ : z = xτ := by
    have hunit : IsUnit Aτ.det := isUnit_iff_ne_zero.mpr hAτ_det
    calc z = (1 : Matrix τ τ ℚ).mulVec z := (Matrix.one_mulVec z).symm
      _ = (Aτ⁻¹ * Aτ).mulVec z := by rw [Matrix.nonsing_inv_mul Aτ hunit]
      _ = Aτ⁻¹.mulVec (Aτ.mulVec z) := (Matrix.mulVec_mulVec z Aτ⁻¹ Aτ).symm
      _ = Aτ⁻¹.mulVec (Aτ.mulVec xτ) := by rw [hz_eq, hxτ_eq]
      _ = (Aτ⁻¹ * Aτ).mulVec xτ := Matrix.mulVec_mulVec xτ Aτ⁻¹ Aτ
      _ = (1 : Matrix τ τ ℚ).mulVec xτ := by rw [Matrix.nonsing_inv_mul Aτ hunit]
      _ = xτ := Matrix.one_mulVec xτ
  let iτ : τ := ⟨i, Finset.mem_insert_self i σ⟩
  have hzi : z iτ = 0 := by simp [z, iτ, hi_not_mem]
  have hxτi : xτ iτ ≠ 0 := hxτ_ne iτ
  rw [← hz_eq_xτ, hzi] at hxτi
  exact hxτi rfl

/-- The zero set in `ℚ` of any nonzero polynomial `p : Polynomial ℚ` is finite. -/
private lemma finite_eval_eq_zero {p : Polynomial ℚ} (hp : p ≠ 0) :
    Set.Finite {ε : ℚ | Polynomial.eval ε p = 0} := by
  have hsub : {ε : ℚ | Polynomial.eval ε p = 0} ⊆ (p.roots.toFinset : Set ℚ) := by
    intro ε hε
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp,
      Polynomial.IsRoot.def]
    exact hε
  exact (p.roots.toFinset.finite_toSet).subset hsub

/-- **Lemma 2.1 (Fixed-q Nondegeneracy Lemma, Finite Exceptions over ℚ)**:
Fix any `q > 1` and any `n × n` matrix `N` over `ℚ` (no zero-diagonal assumption is even needed
for the algebraic test point `ε_* = 1 + q`). Along the fixed-`q` curve `δ(ε) = q * ε / (1 - ε)`,
the set of rational `ε ∈ (0, 1)` at which `ctlnMatrix N ε (q * ε / (1 - ε))` fails to be
globally nondegenerate (`IsNondegenerate`) is finite. -/
theorem fixed_q_nondegenerate_finite_exceptions {n : ℕ}
    (N : Matrix (Fin n) (Fin n) ℚ) (q : ℚ) (hq : 1 < q) :
    Set.Finite {ε : ℚ | 0 < ε ∧ ε < 1 ∧
      ¬ IsNondegenerate (ctlnMatrix N ε (q * ε / (1 - ε)))} := by
  let S₁ : Set ℚ :=
    ⋃ (σ : Finset (Fin n)) (_ : σ.Nonempty), {ε : ℚ | Polynomial.eval ε (detPoly N q σ) = 0}
  let S₂ : Set ℚ :=
    ⋃ (σ : Finset (Fin n)) (_ : σ.Nonempty) (i : σ),
      {ε : ℚ | Polynomial.eval ε (colRepPoly N q σ i) = 0}
  have hS₁ : S₁.Finite := by
    refine Set.finite_iUnion fun σ => Set.finite_iUnion fun hσ => ?_
    exact finite_eval_eq_zero (detPoly_ne_zero N q hq σ hσ)
  have hS₂ : S₂.Finite := by
    refine Set.finite_iUnion fun σ => Set.finite_iUnion fun _ => Set.finite_iUnion fun i => ?_
    exact finite_eval_eq_zero (colRepPoly_ne_zero N q hq σ i)
  refine (hS₁.union hS₂).subset ?_
  intro ε ⟨_, hε_lt, hnot⟩
  have hε_ne : ε ≠ 1 := ne_of_lt hε_lt
  have h1ε_ne : 1 - ε ≠ 0 := sub_ne_zero.mpr hε_ne.symm
  by_contra hnot_mem
  simp only [Set.mem_union, S₁, S₂, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists] at hnot_mem
  obtain ⟨hdet_poly, hcol_poly⟩ := hnot_mem
  apply hnot
  apply isNondegenerate_of_det_and_colRep_ne_zero
  · intro σ hσ hzero
    apply hdet_poly σ hσ
    rw [eval_detPoly N q ε hε_ne σ, hzero, mul_zero]
  · intro σ hσ i hzero
    apply hcol_poly σ hσ i
    rw [eval_colRepPoly N q ε hε_ne σ i, hzero, mul_zero]

/-- **Corollary (Density on Open Intervals)**:
Every nonempty open interval `(a, b) ⊆ (0, 1)` contains a rational `ε` at which
`ctlnMatrix N ε (q * ε / (1 - ε))` is globally nondegenerate at the exact ratio `q`. -/
theorem exists_eps_nondegenerate_in_Ioo {n : ℕ}
    (N : Matrix (Fin n) (Fin n) ℚ) (q a b : ℚ)
    (hq : 1 < q) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ ε : ℚ, a < ε ∧ ε < b ∧ IsNondegenerate (ctlnMatrix N ε (q * ε / (1 - ε))) := by
  let S : Set ℚ := {ε : ℚ | 0 < ε ∧ ε < 1 ∧
    ¬ IsNondegenerate (ctlnMatrix N ε (q * ε / (1 - ε)))}
  have hS : S.Finite := fixed_q_nondegenerate_finite_exceptions N q hq
  let f : ℕ → ℚ := fun k => a + (b - a) / ((k : ℚ) + 2)
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ h
    have hba : b - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt hab)
    have h1 : (b - a) / ((k₁ : ℚ) + 2) = (b - a) / ((k₂ : ℚ) + 2) := by
      dsimp [f] at h
      linarith
    have hd1 : (k₁ : ℚ) + 2 ≠ 0 := by positivity
    have hd2 : (k₂ : ℚ) + 2 ≠ 0 := by positivity
    have h2 : (k₁ : ℚ) + 2 = (k₂ : ℚ) + 2 := by
      rw [div_eq_div_iff hd1 hd2] at h1
      exact (mul_left_cancel₀ hba h1).symm
    have h3 : (k₁ : ℚ) = (k₂ : ℚ) := by linarith
    exact Nat.cast_injective h3
  have hinf : (Set.range f).Infinite := Set.infinite_range_of_injective hf_inj
  obtain ⟨ε, ⟨k, rfl⟩, hε_not_S⟩ := (hinf.sdiff hS).nonempty
  have hden_pos : (0 : ℚ) < (k : ℚ) + 2 := by positivity
  have hden_gt1 : (1 : ℚ) < (k : ℚ) + 2 := by
    have hk : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
    linarith
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have ha_lt : a < f k := by
    dsimp [f]
    have : 0 < (b - a) / ((k : ℚ) + 2) := div_pos hba_pos hden_pos
    linarith
  have hlt_b : f k < b := by
    dsimp [f]
    have hdiv : (b - a) / ((k : ℚ) + 2) < b - a := by
      rw [div_lt_iff₀ hden_pos]
      nlinarith
    linarith
  refine ⟨f k, ha_lt, hlt_b, ?_⟩
  by_contra hnot
  apply hε_not_S
  exact ⟨lt_of_le_of_lt ha ha_lt, lt_of_lt_of_le hlt_b hb, hnot⟩

end CTLN
