import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Paper 3 Tier 1 General Lemma: 5-Line Real-Part Spectral Identity & Vertical-Line `1/6` Lower Bound

This module formalizes **Lemma 2.4** from `PAPER3_SUPERLOG_PROOF_SPEC.md` in Lean 4.33.1 + Mathlib
using purely elementary `Complex`/`Real` algebra and finite telescoping sums (zero complex analysis,
zero Basel series, fully verified, standard axioms only).

Given any positive frequency spectrum `ω : Fin k → ℝ` with uniform spacing `Δ > 0`:
- `evenSpecPoly ω := ∏ j : Fin k, (X ^ 2 + C ((ω j : ℂ) ^ 2))`
- `cascadeFactorPoly ω := evenSpecPoly ω + C (1 / (2 * k)) * derivative (evenSpecPoly ω)`

We prove:
1. **`real_part_sum_le`**: For every `u > 0` and every `v : ℝ`,
   `∑ j : Fin k, (u / (u^2 + (v - ω j)^2) + u / (u^2 + (v + ω j)^2)) ≤ 1 / u + 12 * u / Δ^2`.
2. **`cascadeFactorPoly_hurwitz`**: Every complex root `z` of `cascadeFactorPoly ω` satisfies `z.re < 0`.
3. **`cascadeFactorPoly_root_real_part_bound`**: For every `k ≥ 3` and `Δ ≥ 2`, every complex root `z`
   of `cascadeFactorPoly ω` satisfies `-(1 / (2 * k - 1)) < z.re`.
4. **`cascadeFactorPoly_vertical_line_lower_bound`**: For every `k ≥ 3`, `Δ ≥ 2`, and `y : ℝ`, on the
   vertical line `λ = -1 / (k + 1) + y * I`,
   `(1 / 6) * ‖eval λ (evenSpecPoly ω)‖ ≤ ‖eval λ (cascadeFactorPoly ω)‖`.
-/

namespace CTLN

open BigOperators Polynomial Complex

/-! ### Part 1: Elementary Finite Telescoping Bounds (No Basel Series Needed) -/

/-- Elementary telescoping bound: `∑ r ∈ Finset.range n, 1 / ((r + 1 : ℝ) ^ 2) ≤ 2`. -/
private lemma sum_inv_sq_le_two (n : ℕ) :
    ∑ r ∈ Finset.range n, (1 : ℝ) / ((r : ℝ) + 1) ^ 2 ≤ 2 := by
  have hstrong : ∀ m : ℕ,
      ∑ r ∈ Finset.range m, (1 : ℝ) / ((r : ℝ) + 1) ^ 2 ≤
        if m = 0 then 0 else 2 - 1 / (m : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      cases m with
      | zero => norm_num
      | succ m' =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at ih ⊢
        have hm_pos : (0 : ℝ) < (m' : ℝ) + 1 := by positivity
        have hm1_pos : (0 : ℝ) < (m' : ℝ) + 2 := by positivity
        have hstep :
            (1 : ℝ) / ((m' : ℝ) + 2) ^ 2 ≤
              1 / ((m' : ℝ) + 1) - 1 / ((m' : ℝ) + 2) := by
          have hdiff :
              1 / ((m' : ℝ) + 1) - 1 / ((m' : ℝ) + 2) =
                1 / (((m' : ℝ) + 1) * ((m' : ℝ) + 2)) := by
            field_simp
            ring
          rw [hdiff]
          apply one_div_le_one_div_of_le (mul_pos hm_pos hm1_pos)
          nlinarith
        have hcast1 : ((m' + 1 : ℕ) : ℝ) = (m' : ℝ) + 1 := by push_cast; ring
        have hcast2 : ((m' + 1 + 1 : ℕ) : ℝ) = (m' : ℝ) + 2 := by push_cast; ring
        rw [hcast1] at ih ⊢
        rw [hcast2]
        have : ((m' : ℝ) + 1 + 1) = (m' : ℝ) + 2 := by ring
        rw [this]
        linarith
  have h := hstrong n
  by_cases hn : n = 0
  · subst hn; simp
  · simp only [hn, ↓reduceIte] at h
    have hnn : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    linarith

/-- Elementary telescoping bound: `∑ r ∈ Finset.range n, 1 / ((r : ℝ) + 1 / 2) ^ 2 ≤ 5`. -/
private lemma sum_inv_half_sq_le_five (n : ℕ) :
    ∑ r ∈ Finset.range n, (1 : ℝ) / ((r : ℝ) + 1 / 2) ^ 2 ≤ 5 := by
  cases n with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ']
    have h0 : (1 : ℝ) / (((0 : ℕ) : ℝ) + 1 / 2) ^ 2 = 4 := by norm_num
    rw [h0]
    have htail :
        ∑ r ∈ Finset.range m, (1 : ℝ) / (((r + 1 : ℕ) : ℝ) + 1 / 2) ^ 2 ≤
          if m = 0 then 0 else 1 - 1 / ((m : ℝ) + 1) := by
      induction m with
      | zero => simp
      | succ m' ih =>
        rw [Finset.sum_range_succ]
        cases m' with
        | zero => norm_num
        | succ m'' =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at ih ⊢
          have ha : (0 : ℝ) < (m'' : ℝ) + 2 := by positivity
          have hb : (0 : ℝ) < (m'' : ℝ) + 3 := by positivity
          have hstep :
              (1 : ℝ) / ((((m'' + 1) + 1 : ℕ) : ℝ) + 1 / 2) ^ 2 ≤
                1 / ((m'' : ℝ) + 2) - 1 / ((m'' : ℝ) + 3) := by
            have hdiff :
                1 / ((m'' : ℝ) + 2) - 1 / ((m'' : ℝ) + 3) =
                  1 / (((m'' : ℝ) + 2) * ((m'' : ℝ) + 3)) := by
              field_simp
              ring
            rw [hdiff]
            apply one_div_le_one_div_of_le (mul_pos ha hb)
            push_cast
            nlinarith
          have hcast : ((m'' + 1 : ℕ) : ℝ) + 1 = (m'' : ℝ) + 2 := by push_cast; ring
          have hcast2 : ((m'' + 1 + 1 : ℕ) : ℝ) + 1 = (m'' : ℝ) + 3 := by push_cast; ring
          rw [hcast] at ih
          rw [hcast2]
          linarith
    by_cases hm : m = 0
    · subst hm; norm_num
    · simp only [hm, ↓reduceIte] at htail
      have hnn : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
      linarith

/-! ### Part 2: Uniform Spacing & Real-Part Sum Bound -/

/-- A frequency spectrum `ω : Fin k → ℝ` has uniform spacing `Δ > 0` if `ω j ≥ Δ * (j + 1)` and
`ω j - ω i ≥ Δ * (j - i)` for all `i < j`. -/
structure HasUniformSpacing {k : ℕ} (ω : Fin k → ℝ) (Δ : ℝ) : Prop where
  Δ_pos : 0 < Δ
  lower : ∀ j : Fin k, Δ * ((j.val : ℝ) + 1) ≤ ω j
  sep : ∀ i j : Fin k, i < j → Δ * ((j.val - i.val : ℕ) : ℝ) ≤ ω j - ω i

/-- Adjacent spacing `ω 0 ≥ Δ` and `ω (j+1) - ω j ≥ Δ` implies `HasUniformSpacing ω Δ`. -/
lemma hasUniformSpacing_of_adj {k : ℕ} {ω : Fin k → ℝ} {Δ : ℝ} (hΔ : 0 < Δ)
    (h0 : ∀ h : 0 < k, Δ ≤ ω ⟨0, h⟩)
    (hadj : ∀ (j : ℕ) (hj : j + 1 < k), Δ ≤ ω ⟨j + 1, hj⟩ - ω ⟨j, Nat.lt_of_succ_lt hj⟩) :
    HasUniformSpacing ω Δ := by
  have hsep_nat : ∀ (a b : ℕ) (hb : b < k) (hab : a ≤ b),
      Δ * ((b - a : ℕ) : ℝ) ≤ ω ⟨b, hb⟩ - ω ⟨a, Nat.lt_of_le_of_lt hab hb⟩ := by
    intro a b hb hab
    induction b with
    | zero =>
      have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
      subst ha0; simp
    | succ b ih =>
      rcases Nat.eq_or_lt_of_le hab with rfl | hlt
      · simp
      · have hab' : a ≤ b := Nat.lt_succ_iff.mp hlt
        have hb' : b < k := Nat.lt_of_succ_lt hb
        have h1 := ih hb' hab'
        have h2 := hadj b hb
        have hsub : ((b + 1 - a : ℕ) : ℝ) = ((b - a : ℕ) : ℝ) + 1 := by
          have : b + 1 - a = (b - a) + 1 := by omega
          rw [this]; push_cast; ring
        rw [hsub]
        linarith
  refine ⟨hΔ, ?_, ?_⟩
  · intro j
    have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
    have h1 := hsep_nat 0 j.val j.isLt (Nat.zero_le _)
    have h2 := h0 hk
    simp only [Nat.sub_zero] at h1
    linarith
  · intro i j hij
    exact hsep_nat i.val j.val j.isLt (le_of_lt hij)

/-- **Core Real-Part Sum Estimate (No Basel Series Needed)**:
For any uniformly `Δ`-spaced spectrum `ω : Fin k → ℝ`, any `u > 0`, and any `v : ℝ`,
`∑ j : Fin k, (u / (u^2 + (v - ω j)^2) + u / (u^2 + (v + ω j)^2)) ≤ 1 / u + 12 * u / Δ^2`. -/
theorem real_part_sum_le {k : ℕ} {ω : Fin k → ℝ} {Δ : ℝ}
    (hω : HasUniformSpacing ω Δ) {u : ℝ} (hu : 0 < u) (v : ℝ) :
    ∑ j : Fin k, (u / (u ^ 2 + (v - ω j) ^ 2) + u / (u ^ 2 + (v + ω j) ^ 2)) ≤
      1 / u + 12 * u / Δ ^ 2 := by
  suffices hnonneg : ∀ w : ℝ, 0 ≤ w →
      ∑ j : Fin k, (u / (u ^ 2 + (w - ω j) ^ 2) + u / (u ^ 2 + (w + ω j) ^ 2)) ≤
        1 / u + 12 * u / Δ ^ 2 by
    rcases le_total 0 v with hv | hv
    · exact hnonneg v hv
    · have hsymm :
          ∑ j : Fin k, (u / (u ^ 2 + (v - ω j) ^ 2) + u / (u ^ 2 + (v + ω j) ^ 2)) =
            ∑ j : Fin k, (u / (u ^ 2 + ((-v) - ω j) ^ 2) + u / (u ^ 2 + ((-v) + ω j) ^ 2)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have h1 : (v - ω j) ^ 2 = ((-v) + ω j) ^ 2 := by ring
        have h2 : (v + ω j) ^ 2 = ((-v) - ω j) ^ 2 := by ring
        rw [h1, h2, add_comm]
      rw [hsymm]
      exact hnonneg (-v) (neg_nonneg.mpr hv)
  intro w hw
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    have h1 : (0 : ℝ) ≤ 1 / u := by positivity
    have h2 : (0 : ℝ) ≤ 12 * u / Δ ^ 2 := by have := hω.Δ_pos; positivity
    linarith
  have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0, Nat.pos_of_ne_zero hk0⟩, Finset.mem_univ _⟩
  obtain ⟨m, _, hm_min⟩ := Finset.exists_min_image Finset.univ (fun j => |w - ω j|) hne
  rw [Finset.sum_add_distrib]
  -- 1. Bound the `+` sum: `w + ω j ≥ ω j ≥ Δ * (j + 1)`.
  have hplus :
      ∑ j : Fin k, u / (u ^ 2 + (w + ω j) ^ 2) ≤ 2 * u / Δ ^ 2 := by
    have hterm : ∀ j : Fin k,
        u / (u ^ 2 + (w + ω j) ^ 2) ≤ (u / Δ ^ 2) * (1 / ((j.val : ℝ) + 1) ^ 2) := by
      intro j
      have hlb : Δ * ((j.val : ℝ) + 1) ≤ w + ω j := by linarith [hω.lower j]
      have hpos_d : 0 < Δ * ((j.val : ℝ) + 1) := mul_pos hω.Δ_pos (by positivity)
      have hsq : (Δ * ((j.val : ℝ) + 1)) ^ 2 ≤ u ^ 2 + (w + ω j) ^ 2 := by
        have hsq1 : (Δ * ((j.val : ℝ) + 1)) ^ 2 ≤ (w + ω j) ^ 2 := by nlinarith
        nlinarith [sq_nonneg u]
      calc u / (u ^ 2 + (w + ω j) ^ 2)
          ≤ u / (Δ * ((j.val : ℝ) + 1)) ^ 2 :=
            div_le_div_of_nonneg_left (le_of_lt hu) (sq_pos_of_pos hpos_d) hsq
        _ = (u / Δ ^ 2) * (1 / ((j.val : ℝ) + 1) ^ 2) := by
            rw [mul_pow, div_mul_div_comm, mul_one]
    have hsum_le :
        ∑ j : Fin k, u / (u ^ 2 + (w + ω j) ^ 2) ≤
          (u / Δ ^ 2) * ∑ j : Fin k, (1 : ℝ) / ((j.val : ℝ) + 1) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => hterm j
    have hfin_eq :
        ∑ j : Fin k, (1 : ℝ) / ((j.val : ℝ) + 1) ^ 2 =
          ∑ r ∈ Finset.range k, (1 : ℝ) / ((r : ℝ) + 1) ^ 2 :=
      Fin.sum_univ_eq_sum_range (fun r => (1 : ℝ) / ((r : ℝ) + 1) ^ 2) k
    have hbound := sum_inv_sq_le_two k
    rw [← hfin_eq] at hbound
    have hcoef_nn : 0 ≤ u / Δ ^ 2 := div_nonneg (le_of_lt hu) (sq_nonneg Δ)
    calc ∑ j : Fin k, u / (u ^ 2 + (w + ω j) ^ 2)
        ≤ (u / Δ ^ 2) * ∑ j : Fin k, (1 : ℝ) / ((j.val : ℝ) + 1) ^ 2 := hsum_le
      _ ≤ (u / Δ ^ 2) * 2 := mul_le_mul_of_nonneg_left hbound hcoef_nn
      _ = 2 * u / Δ ^ 2 := by ring
  -- 2. Split the `-` sum into `j = m`, `j > m`, and `j < m`.
  have hminus_split :
      ∑ j : Fin k, u / (u ^ 2 + (w - ω j) ^ 2) =
        u / (u ^ 2 + (w - ω m) ^ 2) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin k => m < j), u / (u ^ 2 + (w - ω j) ^ 2)) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin k => j < m), u / (u ^ 2 + (w - ω j) ^ 2)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
    have hpart : Finset.univ.erase m =
        (Finset.univ.filter (fun j : Fin k => m < j)) ∪
        (Finset.univ.filter (fun j : Fin k => j < m)) := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_filter, true_and]
      exact ne_iff_lt_or_gt.trans or_comm
    have hdisj : Disjoint
        (Finset.univ.filter (fun j : Fin k => m < j))
        (Finset.univ.filter (fun j : Fin k => j < m)) := by
      rw [Finset.disjoint_filter]
      intro j _ h1 h2
      exact lt_asymm h1 h2
    rw [hpart, Finset.sum_union hdisj, add_assoc]
  -- 2a. Closest term `j = m` is `≤ 1 / u`.
  have hclosest : u / (u ^ 2 + (w - ω m) ^ 2) ≤ 1 / u := by
    have hden : u ^ 2 ≤ u ^ 2 + (w - ω m) ^ 2 := by nlinarith [sq_nonneg (w - ω m)]
    calc u / (u ^ 2 + (w - ω m) ^ 2)
        ≤ u / u ^ 2 := div_le_div_of_nonneg_left (le_of_lt hu) (sq_pos_of_pos hu) hden
      _ = 1 / u := by field_simp [ne_of_gt hu]
  -- 2b. Upper tail `j > m`: `|w - ω j| ≥ ((j - m - 1) + 1/2) * Δ`.
  have hupper :
      ∑ j ∈ Finset.univ.filter (fun j : Fin k => m < j), u / (u ^ 2 + (w - ω j) ^ 2) ≤
        5 * u / Δ ^ 2 := by
    have hdist : ∀ j : Fin k, m < j →
        Δ * (((j.val - m.val - 1 : ℕ) : ℝ) + 1 / 2) ≤ |w - ω j| := by
      intro j hmj
      have hm1_lt : m.val + 1 < k := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hmj) j.isLt
      let m1 : Fin k := ⟨m.val + 1, hm1_lt⟩
      have hmin1 : |w - ω m| ≤ |w - ω m1| := hm_min m1 (Finset.mem_univ m1)
      have hsep1 : Δ ≤ ω m1 - ω m := by
        have h := hω.sep m m1 (Nat.lt_succ_self m.val)
        simpa [m1] using h
      have hw_le : w ≤ (ω m + ω m1) / 2 := by
        have hlt_om : ω m < ω m1 := by linarith [hω.Δ_pos]
        have hsq_min : (w - ω m) ^ 2 ≤ (w - ω m1) ^ 2 := sq_le_sq.mpr hmin1
        nlinarith
      have hsep_j : Δ * ((j.val - m.val - 1 : ℕ) : ℝ) ≤ ω j - ω m1 := by
        rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hmj) with heq | hlt
        · have hj_eq : j = m1 := Fin.ext heq.symm
          rw [hj_eq]
          have : m1.val - m.val - 1 = 0 := by dsimp [m1]; omega
          rw [this]; simp
        · have h := hω.sep m1 j hlt
          have : j.val - m1.val = j.val - m.val - 1 := by dsimp [m1]; omega
          rwa [this] at h
      have hdiff_ge : Δ * (((j.val - m.val - 1 : ℕ) : ℝ) + 1 / 2) ≤ ω j - w := by
        linarith
      calc Δ * (((j.val - m.val - 1 : ℕ) : ℝ) + 1 / 2)
          ≤ ω j - w := hdiff_ge
        _ ≤ |ω j - w| := le_abs_self _
        _ = |w - ω j| := abs_sub_comm _ _
    have hterm : ∀ j ∈ Finset.univ.filter (fun j : Fin k => m < j),
        u / (u ^ 2 + (w - ω j) ^ 2) ≤
          (u / Δ ^ 2) * (1 / (((j.val - m.val - 1 : ℕ) : ℝ) + 1 / 2) ^ 2) := by
      intro j hj
      have hmj : m < j := (Finset.mem_filter.mp hj).2
      have hd := hdist j hmj
      have hpos_d : 0 < Δ * (((j.val - m.val - 1 : ℕ) : ℝ) + 1 / 2) :=
        mul_pos hω.Δ_pos (by positivity)
      have hsq : (Δ * (((j.val - m.val - 1 : ℕ) : ℝ) + 1 / 2)) ^ 2 ≤ u ^ 2 + (w - ω j) ^ 2 := by
        have h1 : (Δ * (((j.val - m.val - 1 : ℕ) : ℝ) + 1 / 2)) ^ 2 ≤ |w - ω j| ^ 2 := by
          nlinarith
        rw [sq_abs] at h1
        nlinarith [sq_nonneg u]
      calc u / (u ^ 2 + (w - ω j) ^ 2)
          ≤ u / (Δ * (((j.val - m.val - 1 : ℕ) : ℝ) + 1 / 2)) ^ 2 :=
            div_le_div_of_nonneg_left (le_of_lt hu) (sq_pos_of_pos hpos_d) hsq
        _ = (u / Δ ^ 2) * (1 / (((j.val - m.val - 1 : ℕ) : ℝ) + 1 / 2) ^ 2) := by
            rw [mul_pow, div_mul_div_comm, mul_one]
    have hsum1 := Finset.sum_le_sum hterm
    rw [← Finset.mul_sum] at hsum1
    have himg :
        ∑ j ∈ Finset.univ.filter (fun j : Fin k => m < j),
          (1 : ℝ) / (((j.val - m.val - 1 : ℕ) : ℝ) + 1 / 2) ^ 2 ≤
          ∑ r ∈ Finset.range k, (1 : ℝ) / ((r : ℝ) + 1 / 2) ^ 2 := by
      have hinj : Set.InjOn (fun j : Fin k => j.val - m.val - 1)
          (Finset.univ.filter (fun j : Fin k => m < j) : Set (Fin k)) := by
        intro j₁ hj₁ j₂ hj₂ heq
        dsimp only at heq
        have h1 : m.val < j₁.val := (Finset.mem_filter.mp hj₁).2
        have h2 : m.val < j₂.val := (Finset.mem_filter.mp hj₂).2
        exact Fin.ext (by omega)
      have hrew := (Finset.sum_image (f := fun r : ℕ => (1 : ℝ) / ((r : ℝ) + 1 / 2) ^ 2) hinj).symm
      rw [hrew]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨j, hj, rfl⟩
      have hj_lt : j.val < k := j.isLt
      exact Finset.mem_range.mpr (by omega)
    have hcoef_nn : 0 ≤ u / Δ ^ 2 := div_nonneg (le_of_lt hu) (sq_nonneg Δ)
    calc ∑ j ∈ Finset.univ.filter (fun j : Fin k => m < j), u / (u ^ 2 + (w - ω j) ^ 2)
        ≤ (u / Δ ^ 2) * ∑ j ∈ Finset.univ.filter (fun j : Fin k => m < j),
            (1 : ℝ) / (((j.val - m.val - 1 : ℕ) : ℝ) + 1 / 2) ^ 2 := hsum1
      _ ≤ (u / Δ ^ 2) * ∑ r ∈ Finset.range k, (1 : ℝ) / ((r : ℝ) + 1 / 2) ^ 2 :=
          mul_le_mul_of_nonneg_left himg hcoef_nn
      _ ≤ (u / Δ ^ 2) * 5 := mul_le_mul_of_nonneg_left (sum_inv_half_sq_le_five k) hcoef_nn
      _ = 5 * u / Δ ^ 2 := by ring
  -- 2c. Lower tail `j < m`: `|w - ω j| ≥ ((m - j - 1) + 1/2) * Δ`.
  have hlower :
      ∑ j ∈ Finset.univ.filter (fun j : Fin k => j < m), u / (u ^ 2 + (w - ω j) ^ 2) ≤
        5 * u / Δ ^ 2 := by
    have hdist : ∀ j : Fin k, j < m →
        Δ * (((m.val - j.val - 1 : ℕ) : ℝ) + 1 / 2) ≤ |w - ω j| := by
      intro j hjm
      have hjm_val : j.val < m.val := hjm
      let m1 : Fin k := ⟨m.val - 1, by omega⟩
      have hmin1 : |w - ω m| ≤ |w - ω m1| := hm_min m1 (Finset.mem_univ m1)
      have hm1_lt_m : m1 < m := Fin.mk_lt_mk.mpr (by omega)
      have hsep1 : Δ ≤ ω m - ω m1 := by
        have h := hω.sep m1 m hm1_lt_m
        have : m.val - m1.val = 1 := by dsimp [m1]; omega
        rw [this] at h
        simpa using h
      have hw_ge : (ω m1 + ω m) / 2 ≤ w := by
        have hlt_om : ω m1 < ω m := by linarith [hω.Δ_pos]
        have hsq_min : (w - ω m) ^ 2 ≤ (w - ω m1) ^ 2 := sq_le_sq.mpr hmin1
        nlinarith
      have hsep_j : Δ * ((m.val - j.val - 1 : ℕ) : ℝ) ≤ ω m1 - ω j := by
        rcases Nat.eq_or_lt_of_le (Nat.le_sub_one_of_lt hjm_val) with heq | hlt
        · have hj_eq : j = m1 := Fin.ext heq
          rw [hj_eq]
          have : m.val - m1.val - 1 = 0 := by dsimp [m1]; omega
          rw [this]; simp
        · have h := hω.sep j m1 (Fin.mk_lt_mk.mpr hlt)
          have : m1.val - j.val = m.val - j.val - 1 := by dsimp [m1]; omega
          rwa [this] at h
      have hdiff_ge : Δ * (((m.val - j.val - 1 : ℕ) : ℝ) + 1 / 2) ≤ w - ω j := by
        linarith
      exact le_trans hdiff_ge (le_abs_self _)
    have hterm : ∀ j ∈ Finset.univ.filter (fun j : Fin k => j < m),
        u / (u ^ 2 + (w - ω j) ^ 2) ≤
          (u / Δ ^ 2) * (1 / (((m.val - j.val - 1 : ℕ) : ℝ) + 1 / 2) ^ 2) := by
      intro j hj
      have hjm : j < m := (Finset.mem_filter.mp hj).2
      have hd := hdist j hjm
      have hpos_d : 0 < Δ * (((m.val - j.val - 1 : ℕ) : ℝ) + 1 / 2) :=
        mul_pos hω.Δ_pos (by positivity)
      have hsq : (Δ * (((m.val - j.val - 1 : ℕ) : ℝ) + 1 / 2)) ^ 2 ≤ u ^ 2 + (w - ω j) ^ 2 := by
        have h1 : (Δ * (((m.val - j.val - 1 : ℕ) : ℝ) + 1 / 2)) ^ 2 ≤ |w - ω j| ^ 2 := by
          nlinarith
        rw [sq_abs] at h1
        nlinarith [sq_nonneg u]
      calc u / (u ^ 2 + (w - ω j) ^ 2)
          ≤ u / (Δ * (((m.val - j.val - 1 : ℕ) : ℝ) + 1 / 2)) ^ 2 :=
            div_le_div_of_nonneg_left (le_of_lt hu) (sq_pos_of_pos hpos_d) hsq
        _ = (u / Δ ^ 2) * (1 / (((m.val - j.val - 1 : ℕ) : ℝ) + 1 / 2) ^ 2) := by
            rw [mul_pow, div_mul_div_comm, mul_one]
    have hsum1 := Finset.sum_le_sum hterm
    rw [← Finset.mul_sum] at hsum1
    have himg :
        ∑ j ∈ Finset.univ.filter (fun j : Fin k => j < m),
          (1 : ℝ) / (((m.val - j.val - 1 : ℕ) : ℝ) + 1 / 2) ^ 2 ≤
          ∑ r ∈ Finset.range k, (1 : ℝ) / ((r : ℝ) + 1 / 2) ^ 2 := by
      have hinj : Set.InjOn (fun j : Fin k => m.val - j.val - 1)
          (Finset.univ.filter (fun j : Fin k => j < m) : Set (Fin k)) := by
        intro j₁ hj₁ j₂ hj₂ heq
        dsimp only at heq
        have h1 : j₁.val < m.val := (Finset.mem_filter.mp hj₁).2
        have h2 : j₂.val < m.val := (Finset.mem_filter.mp hj₂).2
        exact Fin.ext (by omega)
      have hrew := (Finset.sum_image (f := fun r : ℕ => (1 : ℝ) / ((r : ℝ) + 1 / 2) ^ 2) hinj).symm
      rw [hrew]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨j, _, rfl⟩
      have hm_lt : m.val < k := m.isLt
      exact Finset.mem_range.mpr (by omega)
    have hcoef_nn : 0 ≤ u / Δ ^ 2 := div_nonneg (le_of_lt hu) (sq_nonneg Δ)
    calc ∑ j ∈ Finset.univ.filter (fun j : Fin k => j < m), u / (u ^ 2 + (w - ω j) ^ 2)
        ≤ (u / Δ ^ 2) * ∑ j ∈ Finset.univ.filter (fun j : Fin k => j < m),
            (1 : ℝ) / (((m.val - j.val - 1 : ℕ) : ℝ) + 1 / 2) ^ 2 := hsum1
      _ ≤ (u / Δ ^ 2) * ∑ r ∈ Finset.range k, (1 : ℝ) / ((r : ℝ) + 1 / 2) ^ 2 :=
          mul_le_mul_of_nonneg_left himg hcoef_nn
      _ ≤ (u / Δ ^ 2) * 5 := mul_le_mul_of_nonneg_left (sum_inv_half_sq_le_five k) hcoef_nn
      _ = 5 * u / Δ ^ 2 := by ring
  have h12 : 2 * u / Δ ^ 2 + 5 * u / Δ ^ 2 + 5 * u / Δ ^ 2 = 12 * u / Δ ^ 2 := by ring
  rw [hminus_split]
  linarith

/-! ### Part 3: Polynomial Definitions & Logarithmic Derivative Real-Part Identity -/

/-- Product rule for `Polynomial.derivative` over a `Finset`. -/
private lemma derivative_finset_prod' {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → Polynomial ℂ) :
    Polynomial.derivative (∏ j ∈ s, f j) =
      ∑ j ∈ s, (∏ i ∈ s.erase j, f i) * Polynomial.derivative (f j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.derivative_mul, ih, Finset.sum_insert ha,
        Finset.erase_insert ha, Finset.mul_sum]
    have h1 : Polynomial.derivative (f a) * ∏ j ∈ s, f j =
        (∏ j ∈ s, f j) * Polynomial.derivative (f a) := mul_comm _ _
    rw [h1]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hja : j ≠ a := fun h => ha (h ▸ hj)
    have herase : (insert a s).erase j = insert a (s.erase j) :=
      Finset.erase_insert_of_ne (Ne.symm hja)
    have ha_not : a ∉ s.erase j := fun h => ha (Finset.mem_of_mem_erase h)
    rw [herase, Finset.prod_insert ha_not, mul_assoc]

/-- The even polynomial `E_k(z) = ∏ j : Fin k, (z^2 + ω_j^2)` over `ℂ`. -/
noncomputable def evenSpecPoly {k : ℕ} (ω : Fin k → ℝ) : Polynomial ℂ :=
  ∏ j : Fin k, (Polynomial.X ^ 2 + Polynomial.C ((ω j : ℂ) ^ 2))

/-- The cascade characteristic factor `P_k(z) = E_k(z) + (1 / (2 * k)) * E_k'(z)` over `ℂ`. -/
noncomputable def cascadeFactorPoly {k : ℕ} (ω : Fin k → ℝ) : Polynomial ℂ :=
  evenSpecPoly ω + Polynomial.C ((1 : ℂ) / (2 * (k : ℂ))) * Polynomial.derivative (evenSpecPoly ω)

/-- Evaluation of `evenSpecPoly ω` at `z : ℂ`. -/
lemma eval_evenSpecPoly {k : ℕ} (ω : Fin k → ℝ) (z : ℂ) :
    Polynomial.eval z (evenSpecPoly ω) = ∏ j : Fin k, (z ^ 2 + (ω j : ℂ) ^ 2) := by
  unfold evenSpecPoly
  rw [Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp

/-- Derivative of `X^2 + C c` evaluated at `z` is `2 * z`. -/
private lemma eval_derivative_X_sq_add_C (c z : ℂ) :
    Polynomial.eval z (Polynomial.derivative (Polynomial.X ^ 2 + Polynomial.C c)) = 2 * z := by
  rw [Polynomial.derivative_add, Polynomial.derivative_C, add_zero, Polynomial.derivative_X_pow]
  simp

/-- Any complex number `z` with `z.re ≠ 0` is not a root of `evenSpecPoly ω`. -/
lemma eval_evenSpecPoly_ne_zero_of_re_ne_zero {k : ℕ} (ω : Fin k → ℝ) {z : ℂ} (hre : z.re ≠ 0) :
    Polynomial.eval z (evenSpecPoly ω) ≠ 0 := by
  rw [eval_evenSpecPoly, Finset.prod_ne_zero_iff]
  intro j _ hzero
  have hfac : (z - Complex.I * (ω j : ℂ)) * (z + Complex.I * (ω j : ℂ)) = 0 := by
    have : (z - Complex.I * (ω j : ℂ)) * (z + Complex.I * (ω j : ℂ)) = z ^ 2 + (ω j : ℂ) ^ 2 := by
      ring_nf; simp [Complex.I_sq]
    rw [this]; exact hzero
  rcases mul_eq_zero.mp hfac with h1 | h2
  · have := congrArg Complex.re (sub_eq_zero.mp h1)
    simp at this
    exact hre this
  · have := congrArg Complex.re (eq_neg_of_add_eq_zero_left h2)
    simp at this
    exact hre this

/-- Exact logarithmic derivative identity for `cascadeFactorPoly ω / evenSpecPoly ω`. -/
lemma eval_cascadeFactorPoly_div {k : ℕ} (hk : 1 ≤ k) (ω : Fin k → ℝ) {z : ℂ}
    (hE : Polynomial.eval z (evenSpecPoly ω) ≠ 0) :
    Polynomial.eval z (cascadeFactorPoly ω) / Polynomial.eval z (evenSpecPoly ω) =
      1 + (1 / (2 * (k : ℂ))) *
        ∑ j : Fin k, (1 / (z - Complex.I * (ω j : ℂ)) + 1 / (z + Complex.I * (ω j : ℂ))) := by
  have hfac_ne : ∀ j : Fin k, z ^ 2 + (ω j : ℂ) ^ 2 ≠ 0 := by
    rw [eval_evenSpecPoly, Finset.prod_ne_zero_iff] at hE
    exact fun j => hE j (Finset.mem_univ j)
  have hlin_ne : ∀ j : Fin k, z - Complex.I * (ω j : ℂ) ≠ 0 ∧ z + Complex.I * (ω j : ℂ) ≠ 0 := by
    intro j
    have hmul : (z - Complex.I * (ω j : ℂ)) * (z + Complex.I * (ω j : ℂ)) =
        z ^ 2 + (ω j : ℂ) ^ 2 := by
      ring_nf; simp [Complex.I_sq]
    have hne := hfac_ne j
    rw [← hmul] at hne
    exact ⟨left_ne_zero_of_mul hne, right_ne_zero_of_mul hne⟩
  have hderiv :
      Polynomial.eval z (Polynomial.derivative (evenSpecPoly ω)) =
        Polynomial.eval z (evenSpecPoly ω) *
          ∑ j : Fin k, (2 * z) / (z ^ 2 + (ω j : ℂ) ^ 2) := by
    rw [eval_evenSpecPoly, Finset.mul_sum]
    unfold evenSpecPoly
    rw [derivative_finset_prod', Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_prod, eval_derivative_X_sq_add_C]
    have hsplit := (Finset.mul_prod_erase Finset.univ
      (fun i : Fin k => z ^ 2 + (ω i : ℂ) ^ 2) (Finset.mem_univ j)).symm
    have hprod_eq :
        ∏ i ∈ Finset.univ.erase j, Polynomial.eval z (Polynomial.X ^ 2 + Polynomial.C ((ω i : ℂ) ^ 2)) =
          ∏ i ∈ Finset.univ.erase j, (z ^ 2 + (ω i : ℂ) ^ 2) :=
      Finset.prod_congr rfl fun i _ => by simp
    rw [hprod_eq, hsplit]
    have hne := hfac_ne j
    field_simp [hne]
  have hpair : ∀ j : Fin k,
      (2 * z) / (z ^ 2 + (ω j : ℂ) ^ 2) =
        1 / (z - Complex.I * (ω j : ℂ)) + 1 / (z + Complex.I * (ω j : ℂ)) := by
    intro j
    have h1 := (hlin_ne j).1
    have h2 := (hlin_ne j).2
    have hmul : (z - Complex.I * (ω j : ℂ)) * (z + Complex.I * (ω j : ℂ)) =
        z ^ 2 + (ω j : ℂ) ^ 2 := by
      ring_nf; simp [Complex.I_sq]
    have hnum : (z + Complex.I * (ω j : ℂ)) + (z - Complex.I * (ω j : ℂ)) = 2 * z := by ring
    rw [div_add_div _ _ h1 h2, one_mul, mul_one, hnum, hmul]
  unfold cascadeFactorPoly
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hderiv]
  simp_rw [hpair]
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hE, hk_ne]

/-- Real part of `1 / (z - I * w) + 1 / (z + I * w)` in terms of `u = -z.re` and `v = z.im`. -/
private lemma re_inv_pair (z : ℂ) (w : ℝ) :
    (1 / (z - Complex.I * (w : ℂ)) + 1 / (z + Complex.I * (w : ℂ))).re =
      -((-z.re) / ((-z.re) ^ 2 + (z.im - w) ^ 2) + (-z.re) / ((-z.re) ^ 2 + (z.im + w) ^ 2)) := by
  have h1 : (1 / (z - Complex.I * (w : ℂ))).re = z.re / ((-z.re) ^ 2 + (z.im - w) ^ 2) := by
    rw [one_div, Complex.inv_re]
    have hre : (z - Complex.I * (w : ℂ)).re = z.re := by simp
    have him : (z - Complex.I * (w : ℂ)).im = z.im - w := by simp
    rw [Complex.normSq_apply, hre, him]
    ring
  have h2 : (1 / (z + Complex.I * (w : ℂ))).re = z.re / ((-z.re) ^ 2 + (z.im + w) ^ 2) := by
    rw [one_div, Complex.inv_re]
    have hre : (z + Complex.I * (w : ℂ)).re = z.re := by simp
    have him : (z + Complex.I * (w : ℂ)).im = z.im + w := by simp
    rw [Complex.normSq_apply, hre, him]
    ring
  rw [Complex.add_re, h1, h2]
  ring

/-- Exact real part of `P_k(z) / E_k(z)` whenever `E_k(z) ≠ 0`. -/
lemma re_cascadeFactorPoly_div {k : ℕ} (hk : 1 ≤ k) (ω : Fin k → ℝ) {z : ℂ}
    (hE : Polynomial.eval z (evenSpecPoly ω) ≠ 0) :
    (Polynomial.eval z (cascadeFactorPoly ω) / Polynomial.eval z (evenSpecPoly ω)).re =
      1 - (1 / (2 * (k : ℝ))) *
        ∑ j : Fin k, ((-z.re) / ((-z.re) ^ 2 + (z.im - ω j) ^ 2) +
          (-z.re) / ((-z.re) ^ 2 + (z.im + ω j) ^ 2)) := by
  rw [eval_cascadeFactorPoly_div hk ω hE]
  have hcoef : ((1 : ℂ) / (2 * (k : ℂ))) = (((1 : ℝ) / (2 * (k : ℝ)) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcoef, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
  simp_rw [re_inv_pair, Finset.sum_neg_distrib]
  ring

/-! ### Part 4: Hurwitz Stability, Real-Part Root Bound, and Vertical-Line `1/6` Lower Bound -/

/-- Every root of `cascadeFactorPoly ω` has strictly negative real part (`z.re < 0`). -/
theorem cascadeFactorPoly_hurwitz {k : ℕ} (hk : 1 ≤ k) {ω : Fin k → ℝ} {Δ : ℝ}
    (hω : HasUniformSpacing ω Δ) {z : ℂ} (hroot : (cascadeFactorPoly ω).IsRoot z) :
    z.re < 0 := by
  by_contra hge
  push Not at hge
  by_cases hE : Polynomial.eval z (evenSpecPoly ω) = 0
  · rw [eval_evenSpecPoly, Finset.prod_eq_zero_iff] at hE
    obtain ⟨m, _, hm0⟩ := hE
    have hP0 : Polynomial.eval z (cascadeFactorPoly ω) = 0 := hroot
    unfold cascadeFactorPoly at hP0
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        eval_evenSpecPoly, Finset.prod_eq_zero (Finset.mem_univ m) hm0, zero_add] at hP0
    have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcoef_ne : (1 : ℂ) / (2 * (k : ℂ)) ≠ 0 :=
      div_ne_zero one_ne_zero (mul_ne_zero (by norm_num) hk_ne)
    have hD0 : Polynomial.eval z (Polynomial.derivative (evenSpecPoly ω)) = 0 :=
      (mul_eq_zero.mp hP0).resolve_left hcoef_ne
    unfold evenSpecPoly at hD0
    rw [derivative_finset_prod', Polynomial.eval_finsetSum] at hD0
    have hsingle :
        ∑ j : Fin k, Polynomial.eval z
          ((∏ i ∈ Finset.univ.erase j, (Polynomial.X ^ 2 + Polynomial.C ((ω i : ℂ) ^ 2))) *
            Polynomial.derivative (Polynomial.X ^ 2 + Polynomial.C ((ω j : ℂ) ^ 2))) =
        (∏ i ∈ Finset.univ.erase m, (z ^ 2 + (ω i : ℂ) ^ 2)) * (2 * z) := by
      rw [Finset.sum_eq_single m]
      · rw [Polynomial.eval_mul, Polynomial.eval_prod, eval_derivative_X_sq_add_C]
        congr 1
        exact Finset.prod_congr rfl fun i _ => by simp
      · intro j _ hjm
        rw [Polynomial.eval_mul, Polynomial.eval_prod]
        have hm_in : m ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hjm.symm, Finset.mem_univ m⟩
        have hzero : ∏ i ∈ Finset.univ.erase j,
            Polynomial.eval z (Polynomial.X ^ 2 + Polynomial.C ((ω i : ℂ) ^ 2)) = 0 := by
          apply Finset.prod_eq_zero hm_in
          simpa using hm0
        rw [hzero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ m) h
    rw [hsingle] at hD0
    have hz_sq : z ^ 2 = -((ω m : ℂ) ^ 2) := eq_neg_of_add_eq_zero_left hm0
    have hωm_pos : 0 < ω m := lt_of_lt_of_le (mul_pos hω.Δ_pos (by positivity)) (hω.lower m)
    have hz_ne : z ≠ 0 := by
      intro hz0; rw [hz0] at hm0
      have : (ω m : ℂ) = 0 := by simpa using hm0
      have : ω m = 0 := by exact_mod_cast this
      linarith
    have hprod_ne : ∏ i ∈ Finset.univ.erase m, (z ^ 2 + (ω i : ℂ) ^ 2) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro i hi hzi
      have him : i ≠ m := Finset.ne_of_mem_erase hi
      rw [hz_sq] at hzi
      have hsq_eq : (ω i : ℂ) ^ 2 = (ω m : ℂ) ^ 2 := by
        linear_combination hzi
      have hsq_r : (ω i) ^ 2 = (ω m) ^ 2 := by exact_mod_cast hsq_eq
      have hωi_pos : 0 < ω i := lt_of_lt_of_le (mul_pos hω.Δ_pos (by positivity)) (hω.lower i)
      have hω_eq : ω i = ω m := by nlinarith
      rcases lt_or_gt_of_ne him with hlt | hgt
      · have hsep := hω.sep i m hlt
        have hpos : 0 < Δ * ((m.val - i.val : ℕ) : ℝ) :=
          mul_pos hω.Δ_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hlt))
        linarith
      · have hsep := hω.sep m i hgt
        have hpos : 0 < Δ * ((i.val - m.val : ℕ) : ℝ) :=
          mul_pos hω.Δ_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hgt))
        linarith
    have h2z_ne : (2 : ℂ) * z ≠ 0 := mul_ne_zero (by norm_num) hz_ne
    exact mul_ne_zero hprod_ne h2z_ne hD0
  · have hdiv0 : (Polynomial.eval z (cascadeFactorPoly ω) / Polynomial.eval z (evenSpecPoly ω)).re = 0 := by
      have hP0 : Polynomial.eval z (cascadeFactorPoly ω) = 0 := hroot
      rw [hP0, zero_div, Complex.zero_re]
    rw [re_cascadeFactorPoly_div hk ω hE] at hdiv0
    have hsum_le :
        ∑ j : Fin k, ((-z.re) / ((-z.re) ^ 2 + (z.im - ω j) ^ 2) +
          (-z.re) / ((-z.re) ^ 2 + (z.im + ω j) ^ 2)) ≤ 0 := by
      refine Finset.sum_nonpos fun j _ => add_nonpos ?_ ?_
      · exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      · exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    have hcoef_pos : (0 : ℝ) < 1 / (2 * (k : ℝ)) := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    nlinarith

/-- If `Δ > 1/2`, `cascadeFactorPoly ω` has no real roots (`z.im ≠ 0` for every root). -/
lemma cascadeFactorPoly_no_real_root {k : ℕ} (hk : 1 ≤ k) {ω : Fin k → ℝ} {Δ : ℝ}
    (hω : HasUniformSpacing ω Δ) (hΔ : 1 / 2 < Δ) {z : ℂ}
    (hroot : (cascadeFactorPoly ω).IsRoot z) :
    z.im ≠ 0 := by
  intro him
  have hre_neg : z.re < 0 := cascadeFactorPoly_hurwitz hk hω hroot
  have hE : Polynomial.eval z (evenSpecPoly ω) ≠ 0 :=
    eval_evenSpecPoly_ne_zero_of_re_ne_zero ω (ne_of_lt hre_neg)
  have hdiv0 : (Polynomial.eval z (cascadeFactorPoly ω) / Polynomial.eval z (evenSpecPoly ω)).re = 0 := by
    have hP0 : Polynomial.eval z (cascadeFactorPoly ω) = 0 := hroot
    rw [hP0, zero_div, Complex.zero_re]
  rw [re_cascadeFactorPoly_div hk ω hE, him] at hdiv0
  set u : ℝ := -z.re
  have hu : 0 < u := neg_pos.mpr hre_neg
  have hterm_lt : ∀ j : Fin k,
      u / (u ^ 2 + (0 - ω j) ^ 2) + u / (u ^ 2 + (0 + ω j) ^ 2) < 2 := by
    intro j
    have hωj : 1 / 2 < ω j := by
      have h1 : Δ ≤ Δ * ((j.val : ℝ) + 1) := by
        have : (1 : ℝ) ≤ (j.val : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j.val]
        nlinarith [hω.Δ_pos]
      linarith [hω.lower j]
    have hhalf : u / (u ^ 2 + (ω j) ^ 2) < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith [sq_nonneg (u - ω j)]
    have h1 : (0 - ω j) ^ 2 = (ω j) ^ 2 := by ring
    have h2 : (0 + ω j) ^ 2 = (ω j) ^ 2 := by ring
    rw [h1, h2]
    linarith
  have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hsum_lt :
      ∑ j : Fin k, (u / (u ^ 2 + (0 - ω j) ^ 2) + u / (u ^ 2 + (0 + ω j) ^ 2)) <
        ∑ _j : Fin k, (2 : ℝ) :=
    Finset.sum_lt_sum_of_nonempty hne fun j _ => hterm_lt j
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_lt
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmul_lt : (1 / (2 * (k : ℝ))) *
      ∑ j : Fin k, (u / (u ^ 2 + (0 - ω j) ^ 2) + u / (u ^ 2 + (0 + ω j) ^ 2)) < 1 := by
    have := mul_lt_mul_of_pos_left hsum_lt (show (0 : ℝ) < 1 / (2 * (k : ℝ)) by positivity)
    have h1 : (1 / (2 * (k : ℝ))) * ((k : ℝ) * 2) = 1 := by field_simp [ne_of_gt hk_pos]
    linarith
  linarith

/-- Degree and leading coefficients of `evenSpecPoly ω` via single induction on `s : Finset (Fin k)`. -/
private lemma evenSpecPoly_monic_deg_nextCoeff {k : ℕ} (hk : 1 ≤ k) (ω : Fin k → ℝ) :
    (evenSpecPoly ω).Monic ∧
    (evenSpecPoly ω).natDegree = 2 * k ∧
    (evenSpecPoly ω).coeff (2 * k - 1) = 0 := by
  have hgen : ∀ s : Finset (Fin k),
      (∏ j ∈ s, (Polynomial.X ^ 2 + Polynomial.C ((ω j : ℂ) ^ 2))).Monic ∧
      (∏ j ∈ s, (Polynomial.X ^ 2 + Polynomial.C ((ω j : ℂ) ^ 2))).natDegree = 2 * s.card ∧
      (s.Nonempty → (∏ j ∈ s, (Polynomial.X ^ 2 + Polynomial.C ((ω j : ℂ) ^ 2))).coeff (2 * s.card - 1) = 0) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨Polynomial.monic_one, by simp, fun hne => absurd hne Finset.not_nonempty_empty⟩
    | insert a s ha ih =>
      obtain ⟨hqm, hqd, hqn⟩ := ih
      set q := ∏ j ∈ s, (Polynomial.X ^ 2 + Polynomial.C ((ω j : ℂ) ^ 2))
      have hfac_degC : (Polynomial.C ((ω a : ℂ) ^ 2)).natDegree < (Polynomial.X ^ 2 : Polynomial ℂ).natDegree := by
        simp
      have hfac_m : (Polynomial.X ^ 2 + Polynomial.C ((ω a : ℂ) ^ 2)).Monic :=
        (Polynomial.monic_X_pow 2).add_of_left (Polynomial.degree_lt_degree hfac_degC)
      have hfac_d : (Polynomial.X ^ 2 + Polynomial.C ((ω a : ℂ) ^ 2)).natDegree = 2 := by
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hfac_degC, Polynomial.natDegree_X_pow]
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      refine ⟨hfac_m.mul hqm, ?_, ?_⟩
      · rw [Polynomial.natDegree_mul hfac_m.ne_zero hqm.ne_zero, hfac_d, hqd]
        ring
      · intro _
        rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul]
        have hidx1 : 2 * (s.card + 1) - 1 = 2 * s.card + 1 := by omega
        rw [hidx1]
        have h1 : (Polynomial.X ^ 2 * q).coeff (2 * s.card + 1) = 0 := by
          cases hs : s.card with
          | zero =>
            have hs0 : s = ∅ := Finset.card_eq_zero.mp hs
            subst hs0
            simp [q, Polynomial.coeff_X_pow]
          | succ m =>
            have hidx2 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
            rw [hidx2, mul_comm, Polynomial.coeff_mul_X_pow]
            have hne_s : s.Nonempty := Finset.card_pos.mp (by omega)
            have : 2 * m + 1 = 2 * s.card - 1 := by omega
            rw [this]
            exact hqn hne_s
        have h2 : q.coeff (2 * s.card + 1) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [h1, h2, mul_zero, add_zero]
  obtain ⟨hm, hd, hn⟩ := hgen Finset.univ
  have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  refine ⟨by simpa [evenSpecPoly] using hm, by simpa [evenSpecPoly] using hd, ?_⟩
  simpa [evenSpecPoly] using hn hne

/-- `cascadeFactorPoly ω` is monic of degree `2 * k` with `X^(2k - 1)` coefficient equal to `1`. -/
private lemma cascadeFactorPoly_monic_deg_nextCoeff {k : ℕ} (hk : 1 ≤ k) (ω : Fin k → ℝ) :
    (cascadeFactorPoly ω).Monic ∧
    (cascadeFactorPoly ω).natDegree = 2 * k ∧
    (cascadeFactorPoly ω).nextCoeff = 1 := by
  obtain ⟨hEm, hEd, hEn⟩ := evenSpecPoly_monic_deg_nextCoeff hk ω
  have hD_deg_lt :
      (Polynomial.C ((1 : ℂ) / (2 * (k : ℂ))) * Polynomial.derivative (evenSpecPoly ω)).natDegree <
        (evenSpecPoly ω).natDegree := by
    have h1 : (Polynomial.C ((1 : ℂ) / (2 * (k : ℂ))) * Polynomial.derivative (evenSpecPoly ω)).natDegree ≤
        (Polynomial.derivative (evenSpecPoly ω)).natDegree :=
      Polynomial.natDegree_C_mul_le _ _
    have h2 : (Polynomial.derivative (evenSpecPoly ω)).natDegree ≤ (evenSpecPoly ω).natDegree - 1 :=
      Polynomial.natDegree_derivative_le _
    omega
  have hmonic : (cascadeFactorPoly ω).Monic :=
    hEm.add_of_left (Polynomial.degree_lt_degree hD_deg_lt)
  have hdeg : (cascadeFactorPoly ω).natDegree = 2 * k := by
    unfold cascadeFactorPoly
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hD_deg_lt, hEd]
  have hnext : (cascadeFactorPoly ω).nextCoeff = 1 := by
    rw [Polynomial.nextCoeff, if_neg (by omega), hdeg]
    unfold cascadeFactorPoly
    rw [Polynomial.coeff_add, hEn, zero_add, Polynomial.coeff_C_mul, Polynomial.coeff_derivative]
    have hidx : 2 * k - 1 + 1 = 2 * k := by omega
    rw [hidx, ← hEd, hEm.coeff_natDegree, one_mul, hEd]
    have hcast : ((2 * k - 1 : ℕ) : ℂ) + 1 = 2 * (k : ℂ) := by
      calc ((2 * k - 1 : ℕ) : ℂ) + 1
          = ((2 * k - 1 + 1 : ℕ) : ℂ) := by push_cast; rfl
        _ = ((2 * k : ℕ) : ℂ) := by rw [hidx]
        _ = 2 * (k : ℂ) := by push_cast; rfl
    have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hcast]
    field_simp [hk_ne]
  exact ⟨hmonic, hdeg, hnext⟩

/-- Conjugating a root of `cascadeFactorPoly ω` produces another root (since its coefficients are real). -/
private lemma cascadeFactorPoly_isRoot_conj {k : ℕ} (ω : Fin k → ℝ) {z : ℂ}
    (hroot : (cascadeFactorPoly ω).IsRoot z) :
    (cascadeFactorPoly ω).IsRoot (star z) := by
  have hE_conj : ∀ w : ℂ, Polynomial.eval (star w) (evenSpecPoly ω) =
      star (Polynomial.eval w (evenSpecPoly ω)) := by
    intro w
    rw [eval_evenSpecPoly, eval_evenSpecPoly, star_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [star_pow]
  have hD_conj : ∀ w : ℂ, Polynomial.eval (star w) (Polynomial.derivative (evenSpecPoly ω)) =
      star (Polynomial.eval w (Polynomial.derivative (evenSpecPoly ω))) := by
    intro w
    unfold evenSpecPoly
    rw [derivative_finset_prod', Polynomial.eval_finsetSum, Polynomial.eval_finsetSum,
        star_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_prod,
        star_mul', star_prod, eval_derivative_X_sq_add_C, eval_derivative_X_sq_add_C]
    have hprod :
        ∏ i ∈ Finset.univ.erase j,
          Polynomial.eval (star w) (Polynomial.X ^ 2 + Polynomial.C ((ω i : ℂ) ^ 2)) =
        ∏ i ∈ Finset.univ.erase j,
          star (Polynomial.eval w (Polynomial.X ^ 2 + Polynomial.C ((ω i : ℂ) ^ 2))) :=
      Finset.prod_congr rfl fun i _ => by simp [star_pow]
    rw [hprod]
    simp [mul_comm]
  rw [Polynomial.IsRoot.def] at hroot ⊢
  unfold cascadeFactorPoly at hroot ⊢
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hE_conj, hD_conj]
  have hcoef : (1 : ℂ) / (2 * (k : ℂ)) = star ((1 : ℂ) / (2 * (k : ℂ))) := by simp
  rw [hcoef, ← star_mul', ← star_add]
  have : Polynomial.eval z (evenSpecPoly ω) +
      (1 : ℂ) / (2 * (k : ℂ)) * Polynomial.eval z (Polynomial.derivative (evenSpecPoly ω)) = 0 := by
    simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] using hroot
  rw [this, star_zero]

/-- Elementary helper: a multiset of nonpositive reals has nonpositive sum. -/
private lemma multiset_sum_nonpos (s : Multiset ℝ) (hs : ∀ x ∈ s, x ≤ 0) : s.sum ≤ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.sum_cons]
    have ha : a ≤ 0 := hs a (Multiset.mem_cons_self a t)
    have ht : t.sum ≤ 0 := ih fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    linarith

/-- By Vieta's formula (`sum of roots = -1`), Hurwitz stability, and conjugate pairing, every root
of `cascadeFactorPoly ω` (when `Δ > 1/2`) satisfies `-1 / 2 ≤ z.re`. -/
lemma cascadeFactorPoly_root_re_ge_neg_half {k : ℕ} (hk : 1 ≤ k) {ω : Fin k → ℝ} {Δ : ℝ}
    (hω : HasUniformSpacing ω Δ) (hΔ : 1 / 2 < Δ) {z : ℂ}
    (hroot : (cascadeFactorPoly ω).IsRoot z) :
    -(1 / 2 : ℝ) ≤ z.re := by
  obtain ⟨hPm, _, hPn⟩ := cascadeFactorPoly_monic_deg_nextCoeff hk ω
  have hP_ne : cascadeFactorPoly ω ≠ 0 := hPm.ne_zero
  have hsplits : (cascadeFactorPoly ω).Splits := IsAlgClosed.splits (cascadeFactorPoly ω)
  have hsum : (cascadeFactorPoly ω).roots.sum = -1 := by
    have hvieta := hsplits.nextCoeff_eq_neg_sum_roots_of_monic hPm
    rw [hPn] at hvieta
    exact (neg_eq_iff_eq_neg.mp hvieta.symm)
  have hsum_re : ((cascadeFactorPoly ω).roots.map Complex.re).sum = -1 := by
    have h1 : ((cascadeFactorPoly ω).roots.map Complex.re).sum =
        ((cascadeFactorPoly ω).roots.sum).re := by
      induction (cascadeFactorPoly ω).roots using Multiset.induction_on with
      | empty => simp
      | cons a s ih => simp [ih]
    rw [h1, hsum]
    simp
  have hz_mem : z ∈ (cascadeFactorPoly ω).roots :=
    (Polynomial.mem_roots hP_ne).mpr hroot
  have hconj_root : (cascadeFactorPoly ω).IsRoot (star z) :=
    cascadeFactorPoly_isRoot_conj ω hroot
  have hconj_mem : star z ∈ (cascadeFactorPoly ω).roots :=
    (Polynomial.mem_roots hP_ne).mpr hconj_root
  have hz_ne_conj : z ≠ star z := by
    intro heq
    have him := congrArg Complex.im heq
    simp only [Complex.star_def, Complex.conj_im] at him
    have : z.im = 0 := by linarith
    exact cascadeFactorPoly_no_real_root hk hω hΔ hroot this
  have h1 : (cascadeFactorPoly ω).roots = z ::ₘ (cascadeFactorPoly ω).roots.erase z :=
    (Multiset.cons_erase hz_mem).symm
  have hconj_mem' : star z ∈ (cascadeFactorPoly ω).roots.erase z :=
    (Multiset.mem_erase_of_ne (Ne.symm hz_ne_conj)).mpr hconj_mem
  set rest := ((cascadeFactorPoly ω).roots.erase z).erase (star z)
  have hrest : (cascadeFactorPoly ω).roots = z ::ₘ star z ::ₘ rest := by
    rw [h1, ← Multiset.cons_erase hconj_mem']
  have hrest_nonpos : (rest.map Complex.re).sum ≤ 0 := by
    apply multiset_sum_nonpos
    intro x hx
    rcases Multiset.mem_map.mp hx with ⟨r, hr, rfl⟩
    have hr_mem : r ∈ (cascadeFactorPoly ω).roots := by
      rw [hrest]
      exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hr)
    have hr_root : (cascadeFactorPoly ω).IsRoot r := (Polynomial.mem_roots hP_ne).mp hr_mem
    exact le_of_lt (cascadeFactorPoly_hurwitz hk hω hr_root)
  have hsplit_re : ((cascadeFactorPoly ω).roots.map Complex.re).sum =
      2 * z.re + (rest.map Complex.re).sum := by
    rw [hrest]
    simp only [Multiset.map_cons, Multiset.sum_cons, Complex.star_def, Complex.conj_re]
    ring
  linarith

/-- **Lemma 2.4 (Part 1 — 5-Line Real-Part Spectral Root Bound)**:
For every `k ≥ 3` and uniformly `Δ`-spaced spectrum `ω` with `Δ ≥ 2`, every complex root `z` of
`cascadeFactorPoly ω` satisfies `-(1 / (2 * k - 1)) < z.re`. -/
theorem cascadeFactorPoly_root_real_part_bound {k : ℕ} (hk : 3 ≤ k) {ω : Fin k → ℝ} {Δ : ℝ}
    (hω : HasUniformSpacing ω Δ) (hΔ : 2 ≤ Δ) {z : ℂ}
    (hroot : (cascadeFactorPoly ω).IsRoot z) :
    -(1 / (2 * (k : ℝ) - 1)) < z.re := by
  have hk1 : 1 ≤ k := by omega
  have hre_neg : z.re < 0 := cascadeFactorPoly_hurwitz hk1 hω hroot
  have hre_lb : -(1 / 2 : ℝ) ≤ z.re :=
    cascadeFactorPoly_root_re_ge_neg_half hk1 hω (by linarith) hroot
  set u : ℝ := -z.re
  have hu_pos : 0 < u := neg_pos.mpr hre_neg
  have hu_le_half : u ≤ 1 / 2 := by dsimp [u]; linarith
  have hE : Polynomial.eval z (evenSpecPoly ω) ≠ 0 :=
    eval_evenSpecPoly_ne_zero_of_re_ne_zero ω (ne_of_lt hre_neg)
  have hdiv0 : (Polynomial.eval z (cascadeFactorPoly ω) / Polynomial.eval z (evenSpecPoly ω)).re = 0 := by
    have hP0 : Polynomial.eval z (cascadeFactorPoly ω) = 0 := hroot
    rw [hP0, zero_div, Complex.zero_re]
  rw [re_cascadeFactorPoly_div hk1 ω hE] at hdiv0
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_eq :
      ∑ j : Fin k, (u / (u ^ 2 + (z.im - ω j) ^ 2) + u / (u ^ 2 + (z.im + ω j) ^ 2)) =
        2 * (k : ℝ) := by
    have : (1 / (2 * (k : ℝ))) *
        ∑ j : Fin k, (u / (u ^ 2 + (z.im - ω j) ^ 2) + u / (u ^ 2 + (z.im + ω j) ^ 2)) = 1 := by
      dsimp [u]
      linarith
    have h2k_ne : 2 * (k : ℝ) ≠ 0 := by positivity
    calc ∑ j : Fin k, (u / (u ^ 2 + (z.im - ω j) ^ 2) + u / (u ^ 2 + (z.im + ω j) ^ 2))
        = (2 * (k : ℝ)) * ((1 / (2 * (k : ℝ))) *
            ∑ j : Fin k, (u / (u ^ 2 + (z.im - ω j) ^ 2) + u / (u ^ 2 + (z.im + ω j) ^ 2))) := by
          field_simp [h2k_ne]
      _ = 2 * (k : ℝ) := by rw [this, mul_one]
  have hsum_le := real_part_sum_le hω hu_pos z.im
  rw [hsum_eq] at hsum_le
  have hΔ2 : (4 : ℝ) ≤ Δ ^ 2 := by nlinarith
  have h12 : 12 * u / Δ ^ 2 ≤ 3 * u := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hsum_le' : 2 * (k : ℝ) ≤ 1 / u + 3 * u := by linarith
  have hquad : 0 ≤ 3 * u ^ 2 - 2 * (k : ℝ) * u + 1 := by
    have hmul := mul_le_mul_of_nonneg_left hsum_le' (le_of_lt hu_pos)
    have hu1 : u * (1 / u) = 1 := by field_simp [ne_of_gt hu_pos]
    nlinarith
  have hk_r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h2k1_pos : (0 : ℝ) < 2 * (k : ℝ) - 1 := by linarith
  by_contra hnot
  set a : ℝ := 1 / (2 * (k : ℝ) - 1)
  set b : ℝ := 1 / 2
  have hu_ge : a ≤ u := by dsimp [a, u]; linarith
  have hfact : (u - a) * (u - b) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have hq_left : 3 * a ^ 2 - 2 * (k : ℝ) * a + 1 < 0 := by
    have h1 : 3 * a ^ 2 - 2 * (k : ℝ) * a + 1 =
        (4 - 2 * (k : ℝ)) / (2 * (k : ℝ) - 1) ^ 2 := by
      dsimp [a]
      field_simp [ne_of_gt h2k1_pos]
      ring
    rw [h1]
    exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos h2k1_pos)
  have hq_right : 3 * b ^ 2 - 2 * (k : ℝ) * b + 1 < 0 := by dsimp [b]; linarith
  have hab : a < b := by
    dsimp [a, b]
    rw [div_lt_div_iff₀ h2k1_pos (by norm_num)]
    linarith
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hconv :
      3 * u ^ 2 - 2 * (k : ℝ) * u + 1 =
        ((b - u) / (b - a)) * (3 * a ^ 2 - 2 * (k : ℝ) * a + 1) +
        ((u - a) / (b - a)) * (3 * b ^ 2 - 2 * (k : ℝ) * b + 1) +
        3 * (u - a) * (u - b) := by
    have hba : b - a ≠ 0 := ne_of_gt hba_pos
    field_simp [hba]
    ring
  have hterm1 : ((b - u) / (b - a)) * (3 * a ^ 2 - 2 * (k : ℝ) * a + 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by linarith) (le_of_lt hba_pos)) (le_of_lt hq_left)
  have hterm2 : ((u - a) / (b - a)) * (3 * b ^ 2 - 2 * (k : ℝ) * b + 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by linarith) (le_of_lt hba_pos)) (le_of_lt hq_right)
  have hstrict :
      ((b - u) / (b - a)) * (3 * a ^ 2 - 2 * (k : ℝ) * a + 1) +
      ((u - a) / (b - a)) * (3 * b ^ 2 - 2 * (k : ℝ) * b + 1) < 0 := by
    rcases lt_or_eq_of_le hu_ge with hlt | heq
    · have h2 : ((u - a) / (b - a)) * (3 * b ^ 2 - 2 * (k : ℝ) * b + 1) < 0 :=
        mul_neg_of_pos_of_neg (div_pos (by linarith) hba_pos) hq_right
      linarith
    · have h1 : ((b - u) / (b - a)) * (3 * a ^ 2 - 2 * (k : ℝ) * a + 1) < 0 :=
        mul_neg_of_pos_of_neg (div_pos (by linarith) hba_pos) hq_left
      linarith
  have hterm3 : 3 * (u - a) * (u - b) ≤ 0 := by
    have : 3 * (u - a) * (u - b) = 3 * ((u - a) * (u - b)) := by ring
    rw [this]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) hfact
  rw [hconv] at hquad
  have hneg :
      ((b - u) / (b - a)) * (3 * a ^ 2 - 2 * (k : ℝ) * a + 1) +
      ((u - a) / (b - a)) * (3 * b ^ 2 - 2 * (k : ℝ) * b + 1) +
      3 * (u - a) * (u - b) < 0 :=
    add_lt_of_lt_of_nonpos hstrict hterm3
  exact absurd hquad (not_le.mpr hneg)

/-- **Lemma 2.4 (Part 2 — Vertical-Line `1/6` Lower Bound)**:
For every `k ≥ 3`, every uniformly `Δ`-spaced spectrum `ω` with `Δ ≥ 2`, and every `y : ℝ`,
setting `λ = -1 / (k + 1) + y * I`, we have
`(1 / 6) * ‖eval λ (evenSpecPoly ω)‖ ≤ ‖eval λ (cascadeFactorPoly ω)‖`. -/
theorem cascadeFactorPoly_vertical_line_lower_bound {k : ℕ} (hk : 3 ≤ k)
    {ω : Fin k → ℝ} {Δ : ℝ} (hω : HasUniformSpacing ω Δ) (hΔ : 2 ≤ Δ) (y : ℝ) :
    let lam : ℂ := ((-(1 / ((k : ℝ) + 1)) : ℝ) : ℂ) + (y : ℂ) * Complex.I
    (1 / 6 : ℝ) * ‖Polynomial.eval lam (evenSpecPoly ω)‖ ≤
      ‖Polynomial.eval lam (cascadeFactorPoly ω)‖ := by
  intro lam
  have hk1 : 1 ≤ k := by omega
  have hk_r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hlam_re : lam.re = -(1 / ((k : ℝ) + 1)) := by
    simp only [lam, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hlam_im : lam.im = y := by
    simp only [lam, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im]
    ring
  have hre_neg : lam.re < 0 := by rw [hlam_re]; exact neg_lt_zero.mpr (one_div_pos.mpr hk1_pos)
  have hE : Polynomial.eval lam (evenSpecPoly ω) ≠ 0 :=
    eval_evenSpecPoly_ne_zero_of_re_ne_zero ω (ne_of_lt hre_neg)
  have hre_div := re_cascadeFactorPoly_div hk1 ω hE
  set u : ℝ := 1 / ((k : ℝ) + 1)
  have hu_eq : -lam.re = u := by rw [hlam_re]; simp [u]
  have hu_pos : 0 < u := one_div_pos.mpr hk1_pos
  rw [hu_eq, hlam_im] at hre_div
  have hsum_le := real_part_sum_le hω hu_pos y
  have hinv_u : 1 / u = (k : ℝ) + 1 := by dsimp [u]; field_simp [ne_of_gt hk1_pos]
  have htail_le : 12 * u / Δ ^ 2 ≤ 1 := by
    have hΔ2 : (4 : ℝ) ≤ Δ ^ 2 := by nlinarith
    have hden : (16 : ℝ) ≤ ((k : ℝ) + 1) * Δ ^ 2 := by nlinarith
    have hrew : 12 * u / Δ ^ 2 = 12 / (((k : ℝ) + 1) * Δ ^ 2) := by
      dsimp [u]; field_simp [ne_of_gt hk1_pos, ne_of_gt hω.Δ_pos]
    rw [hrew, div_le_one (by linarith)]
    linarith
  have hre_ge : (1 / 6 : ℝ) ≤
      (Polynomial.eval lam (cascadeFactorPoly ω) / Polynomial.eval lam (evenSpecPoly ω)).re := by
    rw [hre_div]
    have hsum_ub :
        ∑ j : Fin k, (u / (u ^ 2 + (y - ω j) ^ 2) + u / (u ^ 2 + (y + ω j) ^ 2)) ≤
          (k : ℝ) + 2 := by
      linarith
    have hmul_ub :
        (1 / (2 * (k : ℝ))) *
          ∑ j : Fin k, (u / (u ^ 2 + (y - ω j) ^ 2) + u / (u ^ 2 + (y + ω j) ^ 2)) ≤
          ((k : ℝ) + 2) / (2 * (k : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hsum_ub (show (0 : ℝ) ≤ 1 / (2 * (k : ℝ)) by positivity)
      simpa [div_eq_mul_inv, mul_comm] using h1
    have hgap : ((k : ℝ) + 2) / (2 * (k : ℝ)) ≤ 5 / 6 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have hnorm_ge : (1 / 6 : ℝ) ≤
      ‖Polynomial.eval lam (cascadeFactorPoly ω) / Polynomial.eval lam (evenSpecPoly ω)‖ :=
    le_trans hre_ge (Complex.re_le_norm _)
  rw [norm_div] at hnorm_ge
  have hEnorm_pos : 0 < ‖Polynomial.eval lam (evenSpecPoly ω)‖ := norm_pos_iff.mpr hE
  rwa [le_div_iff₀ hEnorm_pos] at hnorm_ge

end CTLN
