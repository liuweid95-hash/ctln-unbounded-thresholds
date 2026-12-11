import CTLN.RealPartSpectral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Paper 3 Tier 2 General Lemma: Real IVT Tight Root Bracketing & Wilkinson Bound

This module formalizes **Lemma 2.3** of `PAPER3_SUPERLOG_PROOF_SPEC.md` in Lean 4.33.1 + Mathlib
using purely elementary real calculus (`exists_hasDerivAt_eq_slope`, `intermediate_value_Icc`,
`Real.sum_le_exp_of_nonneg`) — zero MeasureTheory/Lebesgue integration, zero Basel series,
standard axioms only.

Key results:
1. **`logCothHalf_riemann_sum_le`**: Elementary piecewise MVT + finite telescoping bound
   `∑ r ∈ range N, logCothHalf (a₀ + (r + 1) * h) ≤ 5 / (2 * h)` (using the exact rational
   majorant `20/9 + 2*(15/109) + (15/109)^3 / 3 = 29118575/11655261 < 5/2`, avoiding `π^2 / 4`).
2. **`wilkinsonCond_le_of_logSpacing`** & **`wilkinsonCond_le_subexp`**:
   For any `k`-tuple of positive target roots `u` with log-spacing `≥ h`, at all `2k` bracket
   endpoints `x_m^± = u m * exp (± h / 4)`:
   `∏ j, (x + u j) / |x - u j| ≤ (1 + 8 / h)^2 * exp (5 / h)`
   (and at `h = 2 / √k`, `≤ (1 + 4 * √k)^2 * exp ((5 / 2) * √k)`).
3. **`ivt_tight_root_bracketing`**:
   If `Q_act : Polynomial ℝ` has `natDegree ≤ k`, relative coefficient error `≤ ε_rel` against
   `targetRootPoly u = ∏ j, (X - C (u j))`, and `ε_rel * ((1 + 8 / h)^2 * exp (5 / h)) < 1 / 2`,
   then `Q_act` has `k` strictly increasing positive real roots `u_tilde` with
   `u m * exp (-h / 4) < u_tilde m < u m * exp (h / 4)` and `HasLogSpacing u_tilde (h / 2)`.
4. **`perturbed_poly_eq_prod_roots`**, **`perturbed_freq_hasUniformSpacing`**, and
   **`perturbed_evenSpecPoly_purely_imaginary_roots`**:
   When `Q_act` is monic of degree `k`, all `k` roots `u_tilde` are simple, the square-root
   frequencies `ω_tilde j := √(u_tilde j)` satisfy `HasUniformSpacing` (plugging directly into
   `CTLN/RealPartSpectral.lean`), and `evenSpecPoly ω_tilde` has `2k` distinct purely imaginary
   roots `± I * ω_tilde j`.
-/

namespace CTLN

noncomputable section

open BigOperators Polynomial

/-! ### Part 1: Elementary Properties of `logCothHalf(y) = log((exp y + 1) / (exp y - 1))` -/

/-- `logCothHalf y = log ((exp y + 1) / (exp y - 1)) = log coth (y / 2)` for `y > 0`. -/
def logCothHalf (y : ℝ) : ℝ :=
  Real.log ((Real.exp y + 1) / (Real.exp y - 1))

lemma exp_sub_one_pos {y : ℝ} (hy : 0 < y) : 0 < Real.exp y - 1 := by
  have := Real.one_lt_exp_iff.mpr hy
  linarith

lemma logCothHalf_pos {y : ℝ} (hy : 0 < y) : 0 < logCothHalf y := by
  unfold logCothHalf
  apply Real.log_pos
  rw [one_lt_div (exp_sub_one_pos hy)]
  linarith

lemma logCothHalf_anti {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    logCothHalf b ≤ logCothHalf a := by
  unfold logCothHalf
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hda : 0 < Real.exp a - 1 := exp_sub_one_pos ha
  have hdb : 0 < Real.exp b - 1 := exp_sub_one_pos hb
  have hexp_le : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr hab
  apply Real.log_le_log (div_pos (by positivity) hdb)
  rw [div_le_div_iff₀ hdb hda]
  nlinarith

lemma logCothHalf_le_log_one_add_two_div {y : ℝ} (hy : 0 < y) :
    logCothHalf y ≤ Real.log (1 + 2 / y) := by
  unfold logCothHalf
  have hd : 0 < Real.exp y - 1 := exp_sub_one_pos hy
  have h1 : y ≤ Real.exp y - 1 := by linarith [Real.add_one_le_exp y]
  apply Real.log_le_log (div_pos (by positivity) hd)
  have hrew : (Real.exp y + 1) / (Real.exp y - 1) = 1 + 2 / (Real.exp y - 1) := by
    field_simp [ne_of_gt hd]; ring
  rw [hrew]
  gcongr

lemma log_ratio_eq_logCothHalf {x u : ℝ} (hx : 0 < x) (hu : 0 < u) (hne : x ≠ u) :
    Real.log ((x + u) / |x - u|) = logCothHalf |Real.log (x / u)| := by
  unfold logCothHalf
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : |x - u| = u - x := by
      rw [abs_of_neg (by linarith)]; ring
    have hlog_neg : Real.log (x / u) < 0 :=
      Real.log_neg (div_pos hx hu) ((div_lt_one hu).mpr hlt)
    have habs : |Real.log (x / u)| = Real.log (u / x) := by
      rw [abs_of_neg hlog_neg, ← Real.log_inv, inv_div]
    rw [hsub, habs, Real.exp_log (div_pos hu hx)]
    congr 1
    field_simp [ne_of_gt hx, ne_of_gt hu]
    ring
  · have hsub : |x - u| = x - u := abs_of_pos (by linarith)
    have hlog_pos : 0 < Real.log (x / u) :=
      Real.log_pos ((one_lt_div hu).mpr hgt)
    have habs : |Real.log (x / u)| = Real.log (x / u) := abs_of_pos hlog_pos
    rw [hsub, habs, Real.exp_log (div_pos hx hu)]
    congr 1
    field_simp [ne_of_gt hx, ne_of_gt hu]

/-! ### Part 2: Elementary Upper Bounds on `logCothHalf` (Zero Infinite Series) -/

/-- Monotonicity from a nonnegative derivative via Lagrange's MVT. -/
private lemma nonneg_of_deriv_nonneg {f f' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hnn : ∀ x ∈ Set.Ioo a b, 0 ≤ f' x) :
    f a ≤ f b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont hderiv
    have hpos : 0 < b - a := sub_pos.mpr hlt
    have h0 : 0 ≤ (f b - f a) / (b - a) := hslope ▸ hnn c hc
    have h1 : 0 ≤ f b - f a := (div_nonneg_iff.mp h0).resolve_right
      (by push Not; intro _; linarith) |>.1
    linarith

/-- Exact rational lower bound `109 / 15 ≤ exp 2` from the 6-term Taylor sum. -/
lemma exp_two_ge : (109 / 15 : ℝ) ≤ Real.exp 2 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 6
  have hsum : (∑ i ∈ Finset.range 6, (2 : ℝ) ^ i / (i.factorial : ℝ)) = 109 / 15 := by
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  linarith

/-- Elementary inequality `coth(y/2) = (exp y + 1)/(exp y - 1) ≤ 2/y + y/6` for all `y > 0`,
proved via three elementary MVT steps on `h(y) = (y^2 - 6y + 12) exp y - (y^2 + 6y + 12)`. -/
lemma coth_le_two_div_add_div_six {y : ℝ} (hy : 0 < y) :
    (Real.exp y + 1) / (Real.exp y - 1) ≤ 2 / y + y / 6 := by
  let h2 : ℝ → ℝ := fun t => (t ^ 2 - 2 * t + 2) * Real.exp t - 2
  let h1 : ℝ → ℝ := fun t => (t ^ 2 - 4 * t + 6) * Real.exp t - (2 * t + 6)
  let h0 : ℝ → ℝ := fun t => (t ^ 2 - 6 * t + 12) * Real.exp t - (t ^ 2 + 6 * t + 12)
  have hh2_deriv : ∀ t : ℝ, HasDerivAt h2 (t ^ 2 * Real.exp t) t := by
    intro t
    have hd1 : HasDerivAt (fun x : ℝ => x ^ 2 - 2 * x + 2) (2 * t - 2) t :=
      (((hasDerivAt_pow 2 t).sub ((hasDerivAt_id t).const_mul 2)).add_const (2 : ℝ)).congr_deriv
        (by ring)
    exact ((hd1.mul (Real.hasDerivAt_exp t)).sub_const (2 : ℝ)).congr_deriv (by ring)
  have hh2_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ h2 t := by
    intro t ht
    have hle := nonneg_of_deriv_nonneg ht
      (fun x _ => (hh2_deriv x).continuousAt.continuousWithinAt)
      (fun x _ => hh2_deriv x)
      (fun x _ => by positivity)
    have h20 : h2 0 = 0 := by simp [h2]
    linarith
  have hh1_deriv : ∀ t : ℝ, HasDerivAt h1 (h2 t) t := by
    intro t
    have hd1 : HasDerivAt (fun x : ℝ => x ^ 2 - 4 * x + 6) (2 * t - 4) t :=
      (((hasDerivAt_pow 2 t).sub ((hasDerivAt_id t).const_mul 4)).add_const (6 : ℝ)).congr_deriv
        (by ring)
    have hd2 : HasDerivAt (fun x : ℝ => 2 * x + 6) 2 t :=
      (((hasDerivAt_id t).const_mul 2).add_const (6 : ℝ)).congr_deriv (by ring)
    exact ((hd1.mul (Real.hasDerivAt_exp t)).sub hd2).congr_deriv (by dsimp [h2]; ring)
  have hh1_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ h1 t := by
    intro t ht
    have hle := nonneg_of_deriv_nonneg ht
      (fun x _ => (hh1_deriv x).continuousAt.continuousWithinAt)
      (fun x _ => hh1_deriv x)
      (fun x hx => hh2_nn x (le_of_lt hx.1))
    have h10 : h1 0 = 0 := by simp [h1]
    linarith
  have hh0_deriv : ∀ t : ℝ, HasDerivAt h0 (h1 t) t := by
    intro t
    have hd1 : HasDerivAt (fun x : ℝ => x ^ 2 - 6 * x + 12) (2 * t - 6) t :=
      (((hasDerivAt_pow 2 t).sub ((hasDerivAt_id t).const_mul 6)).add_const (12 : ℝ)).congr_deriv
        (by ring)
    have hd2 : HasDerivAt (fun x : ℝ => x ^ 2 + 6 * x + 12) (2 * t + 6) t :=
      (((hasDerivAt_pow 2 t).add ((hasDerivAt_id t).const_mul 6)).add_const (12 : ℝ)).congr_deriv
        (by ring)
    exact ((hd1.mul (Real.hasDerivAt_exp t)).sub hd2).congr_deriv (by dsimp [h1]; ring)
  have hh0_nn : 0 ≤ h0 y := by
    have hle := nonneg_of_deriv_nonneg (le_of_lt hy)
      (fun x _ => (hh0_deriv x).continuousAt.continuousWithinAt)
      (fun x _ => hh0_deriv x)
      (fun x hx => hh1_nn x (le_of_lt hx.1))
    have h00 : h0 0 = 0 := by simp [h0]
    linarith
  have hd : 0 < Real.exp y - 1 := exp_sub_one_pos hy
  have hrew : 2 / y + y / 6 = (12 + y ^ 2) / (6 * y) := by
    field_simp [ne_of_gt hy]; ring
  rw [hrew, div_le_div_iff₀ hd (by positivity)]
  dsimp [h0] at hh0_nn
  linarith

/-- Near-origin upper bound: `logCothHalf y ≤ log (2 / y) + y^2 / 12` for all `y > 0`. -/
lemma logCothHalf_le_near {y : ℝ} (hy : 0 < y) :
    logCothHalf y ≤ Real.log (2 / y) + y ^ 2 / 12 := by
  unfold logCothHalf
  have hd : 0 < Real.exp y - 1 := exp_sub_one_pos hy
  have hcoth := coth_le_two_div_add_div_six hy
  have hfac : 2 / y + y / 6 = (2 / y) * (1 + y ^ 2 / 12) := by
    field_simp [ne_of_gt hy]; ring
  have h1 : Real.log ((Real.exp y + 1) / (Real.exp y - 1)) ≤
      Real.log ((2 / y) * (1 + y ^ 2 / 12)) := by
    rw [← hfac]
    exact Real.log_le_log (div_pos (by positivity) hd) hcoth
  rw [Real.log_mul (ne_of_gt (div_pos (by norm_num) hy)) (by positivity)] at h1
  have h2 : Real.log (1 + y ^ 2 / 12) ≤ y ^ 2 / 12 := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + y ^ 2 / 12 by positivity)
    linarith
  linarith

/-- Elementary cubic bound `log ((1 + t) / (1 - t)) ≤ 2 * t + t^3` on `[0, 1 / 2]`. -/
lemma log_one_add_div_one_sub_le_cubic {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.log ((1 + t) / (1 - t)) ≤ 2 * t + t ^ 3 := by
  let g : ℝ → ℝ := fun x => 2 * x + x ^ 3 - (Real.log (1 + x) - Real.log (1 - x))
  have hg_deriv : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt g (x ^ 2 * (1 - 3 * x ^ 2) / (1 - x ^ 2)) x := by
    intro x hx
    have h1p : (1 : ℝ) + x ≠ 0 := by linarith [hx.1]
    have h1m : (1 : ℝ) - x ≠ 0 := by linarith [hx.2]
    have hd_poly : HasDerivAt (fun z : ℝ => 2 * z + z ^ 3) (2 + 3 * x ^ 2) x :=
      (((hasDerivAt_id x).const_mul 2).add (hasDerivAt_pow 3 x)).congr_deriv (by ring)
    have hd_log1 : HasDerivAt (fun z : ℝ => Real.log (1 + z)) (1 / (1 + x)) x := by
      have hinner : HasDerivAt (fun z : ℝ => 1 + z) 1 x :=
        ((hasDerivAt_id x).const_add (1 : ℝ)).congr_deriv (by ring)
      exact ((Real.hasDerivAt_log h1p).comp x hinner).congr_deriv (by ring)
    have hd_log2 : HasDerivAt (fun z : ℝ => Real.log (1 - z)) (-1 / (1 - x)) x := by
      have hinner : HasDerivAt (fun z : ℝ => 1 - z) (-1) x :=
        ((hasDerivAt_id x).const_sub (1 : ℝ)).congr_deriv (by ring)
      exact ((Real.hasDerivAt_log h1m).comp x hinner).congr_deriv (by ring)
    refine (hd_poly.sub (hd_log1.sub hd_log2)).congr_deriv ?_
    have h1m2 : (1 : ℝ) - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
    field_simp [h1p, h1m, h1m2]
    ring
  have hle := nonneg_of_deriv_nonneg ht0
    (fun x hx => (hg_deriv x ⟨hx.1, le_trans hx.2 ht1⟩).continuousAt.continuousWithinAt)
    (fun x hx => hg_deriv x ⟨le_of_lt hx.1, le_trans (le_of_lt hx.2) ht1⟩)
    (fun x hx => by
      have hx2 : x ≤ 1 / 2 := le_trans (le_of_lt hx.2) ht1
      have hnum : 0 ≤ x ^ 2 * (1 - 3 * x ^ 2) := mul_nonneg (sq_nonneg x) (by nlinarith [hx.1])
      have hden : 0 < 1 - x ^ 2 := by nlinarith [hx.1]
      exact div_nonneg hnum (le_of_lt hden))
  have hg0 : g 0 = 0 := by simp [g]
  have hlog_div : Real.log ((1 + t) / (1 - t)) = Real.log (1 + t) - Real.log (1 - t) :=
    Real.log_div (by linarith) (by linarith)
  rw [hlog_div]
  dsimp [g] at hle
  linarith

/-- Tail upper bound: `logCothHalf y ≤ 2 * exp (-y) + exp (-3 * y)` for all `y ≥ 2`. -/
lemma logCothHalf_le_far {y : ℝ} (hy : 2 ≤ y) :
    logCothHalf y ≤ 2 * Real.exp (-y) + Real.exp (-3 * y) := by
  set t : ℝ := Real.exp (-y)
  have ht_pos : 0 < t := Real.exp_pos (-y)
  have ht_le : t ≤ 1 / 2 := by
    have h1 : Real.exp 2 ≤ Real.exp y := Real.exp_le_exp.mpr hy
    have h2 : (2 : ℝ) ≤ Real.exp y := by linarith [exp_two_ge]
    have h3 : t = (Real.exp y)⁻¹ := Real.exp_neg y
    rw [h3, one_div]
    exact inv_anti₀ (by norm_num) h2
  have hrew : (Real.exp y + 1) / (Real.exp y - 1) = (1 + t) / (1 - t) := by
    have hexp_pos : 0 < Real.exp y := Real.exp_pos y
    have hprod : Real.exp y * t = 1 := by
      dsimp [t]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hd1 : Real.exp y - 1 ≠ 0 := ne_of_gt (exp_sub_one_pos (by linarith))
    have hd2 : 1 - t ≠ 0 := by linarith
    rw [div_eq_div_iff hd1 hd2]
    linear_combination -2 * hprod
  have ht3 : t ^ 3 = Real.exp (-3 * y) := by
    dsimp [t]
    rw [← Real.exp_nat_mul]
    congr 1; ring
  unfold logCothHalf
  rw [hrew, ← ht3]
  exact log_one_add_div_one_sub_le_cubic (le_of_lt ht_pos) ht_le

/-! ### Part 3: Piecewise Antiderivative Majorant & Elementary `< 5 / 2` Riemann Sum Bound -/

/-- Near-origin antiderivative `F₁(y) = y * (log (2 / y) + 1) + y^3 / 36` on `(0, 2]`. -/
def cothMajorant₁ (y : ℝ) : ℝ :=
  y * (Real.log (2 / y) + 1) + y ^ 3 / 36

/-- Tail antiderivative `F₂(y)` on `[2, ∞)`, continuously matching `F₁(2) = 20 / 9`. -/
def cothMajorant₂ (y : ℝ) : ℝ :=
  20 / 9 + (2 * Real.exp (-2) + Real.exp (-6) / 3) -
    (2 * Real.exp (-y) + Real.exp (-3 * y) / 3)

/-- Continuous piecewise antiderivative majorant `F` of `logCothHalf` on `(0, ∞)`. -/
def cothMajorant (y : ℝ) : ℝ :=
  if y ≤ 2 then cothMajorant₁ y else cothMajorant₂ y

lemma cothMajorant₁_two : cothMajorant₁ 2 = 20 / 9 := by
  unfold cothMajorant₁
  norm_num

lemma cothMajorant₂_two : cothMajorant₂ 2 = 20 / 9 := by
  unfold cothMajorant₂
  norm_num

lemma hasDerivAt_cothMajorant₁ {y : ℝ} (hy : 0 < y) :
    HasDerivAt cothMajorant₁ (Real.log (2 / y) + y ^ 2 / 12) y := by
  have hy_ne : y ≠ 0 := ne_of_gt hy
  have h2y_ne : (2 : ℝ) / y ≠ 0 := div_ne_zero (by norm_num) hy_ne
  have hd_div : HasDerivAt (fun x : ℝ => (2 : ℝ) / x) (-(2 : ℝ) / y ^ 2) y := by
    have h1 : HasDerivAt (fun x : ℝ => (2 : ℝ) * x⁻¹) ((2 : ℝ) * -(y ^ 2)⁻¹) y :=
      (hasDerivAt_inv hy_ne).const_mul (2 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ => (2 : ℝ) / x) ((2 : ℝ) * -(y ^ 2)⁻¹) y :=
      h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => div_eq_mul_inv 2 x)
    exact h2.congr_deriv (by field_simp [hy_ne])
  have hd_log : HasDerivAt (fun x : ℝ => Real.log (2 / x) + 1) (-1 / y) y :=
    (((Real.hasDerivAt_log h2y_ne).comp y hd_div).add_const (1 : ℝ)).congr_deriv
      (by field_simp [hy_ne])
  have hd_mul := (hasDerivAt_id y).mul hd_log
  have hd_cub : HasDerivAt (fun x : ℝ => x ^ 3 / 36) (y ^ 2 / 12) y :=
    ((hasDerivAt_pow 3 y).div_const (36 : ℝ)).congr_deriv (by ring)
  exact (hd_mul.add hd_cub).congr_deriv (by simp only [id_eq]; field_simp [hy_ne]; ring)

lemma hasDerivAt_cothMajorant₂ (y : ℝ) :
    HasDerivAt cothMajorant₂ (2 * Real.exp (-y) + Real.exp (-3 * y)) y := by
  have hd1 : HasDerivAt (fun x : ℝ => 2 * Real.exp (-x)) (-2 * Real.exp (-y)) y :=
    (((Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y)).const_mul (2 : ℝ)).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun x : ℝ => Real.exp (-3 * x) / 3) (-Real.exp (-3 * y)) y := by
    have hinner : HasDerivAt (fun x : ℝ => -3 * x) (-3) y :=
      ((hasDerivAt_id y).const_mul (-3 : ℝ)).congr_deriv (by ring)
    exact (((Real.hasDerivAt_exp (-3 * y)).comp y hinner).div_const (3 : ℝ)).congr_deriv (by ring)
  exact ((hd1.add hd2).const_sub (20 / 9 + (2 * Real.exp (-2) + Real.exp (-6) / 3))).congr_deriv
    (by ring)

/-- Key MVT step on `(0, 2]`: `(b - a) * logCothHalf b ≤ F₁ b - F₁ a`. -/
lemma step_le_cothMajorant₁ {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (b - a) * logCothHalf b ≤ cothMajorant₁ b - cothMajorant₁ a := by
  have hcont : ContinuousOn cothMajorant₁ (Set.Icc a b) := fun x hx =>
    (hasDerivAt_cothMajorant₁ (lt_of_lt_of_le ha hx.1)).continuousAt.continuousWithinAt
  have hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt cothMajorant₁ (Real.log (2 / x) + x ^ 2 / 12) x :=
    fun x hx => hasDerivAt_cothMajorant₁ (lt_trans ha hx.1)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope _ _ hab hcont hderiv
  have hc_pos : 0 < c := lt_trans ha hc.1
  have hge : logCothHalf b ≤ Real.log (2 / c) + c ^ 2 / 12 :=
    le_trans (logCothHalf_anti hc_pos (le_of_lt hc.2)) (logCothHalf_le_near hc_pos)
  rw [hslope] at hge
  have hba : 0 < b - a := sub_pos.mpr hab
  exact (le_div_iff₀' hba).mp hge

/-- Key MVT step on `[2, ∞)`: `(b - a) * logCothHalf b ≤ F₂ b - F₂ a`. -/
lemma step_le_cothMajorant₂ {a b : ℝ} (ha : 2 ≤ a) (hab : a < b) :
    (b - a) * logCothHalf b ≤ cothMajorant₂ b - cothMajorant₂ a := by
  have hcont : ContinuousOn cothMajorant₂ (Set.Icc a b) := fun x _ =>
    (hasDerivAt_cothMajorant₂ x).continuousAt.continuousWithinAt
  have hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt cothMajorant₂ (2 * Real.exp (-x) + Real.exp (-3 * x)) x :=
    fun x _ => hasDerivAt_cothMajorant₂ x
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope _ _ hab hcont hderiv
  have hc_ge2 : 2 ≤ c := le_trans ha (le_of_lt hc.1)
  have hge : logCothHalf b ≤ 2 * Real.exp (-c) + Real.exp (-3 * c) :=
    le_trans (logCothHalf_anti (by linarith) (le_of_lt hc.2)) (logCothHalf_le_far hc_ge2)
  rw [hslope] at hge
  have hba : 0 < b - a := sub_pos.mpr hab
  exact (le_div_iff₀' hba).mp hge

/-- Unified MVT step on all of `(0, ∞)` (splitting at `2` if `a < 2 < b`). -/
lemma step_le_cothMajorant_sub {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (b - a) * logCothHalf b ≤ cothMajorant b - cothMajorant a := by
  unfold cothMajorant
  by_cases hb2 : b ≤ 2
  · have ha2 : a ≤ 2 := le_trans (le_of_lt hab) hb2
    rw [if_pos hb2, if_pos ha2]
    exact step_le_cothMajorant₁ ha hab
  · by_cases ha2 : a ≤ 2
    · rw [if_neg hb2, if_pos ha2]
      rcases eq_or_lt_of_le ha2 with rfl | ha_lt2
      · rw [cothMajorant₁_two, ← cothMajorant₂_two]
        exact step_le_cothMajorant₂ le_rfl hab
      · have h1 := step_le_cothMajorant₁ ha ha_lt2
        have h2 := step_le_cothMajorant₂ le_rfl (lt_of_not_ge hb2)
        have hanti : logCothHalf b ≤ logCothHalf 2 :=
          logCothHalf_anti (by norm_num) (le_of_lt (lt_of_not_ge hb2))
        have hmul : (2 - a) * logCothHalf b ≤ (2 - a) * logCothHalf 2 :=
          mul_le_mul_of_nonneg_left hanti (by linarith)
        rw [cothMajorant₁_two] at h1
        rw [cothMajorant₂_two] at h2
        linarith
    · rw [if_neg hb2, if_neg ha2]
      exact step_le_cothMajorant₂ (le_of_lt (lt_of_not_ge ha2)) hab

lemma cothMajorant_pos {y : ℝ} (hy : 0 < y) : 0 < cothMajorant y := by
  unfold cothMajorant
  split_ifs with h2
  · unfold cothMajorant₁
    have hlog : 0 ≤ Real.log (2 / y) := Real.log_nonneg ((one_le_div hy).mpr h2)
    have h1 : 0 < y * (Real.log (2 / y) + 1) := mul_pos hy (by linarith)
    have h2' : 0 < y ^ 3 / 36 := by positivity
    linarith
  · have hlt : 2 < y := lt_of_not_ge h2
    have hstep := step_le_cothMajorant₂ le_rfl hlt
    have hpos_step : 0 < (y - 2) * logCothHalf y :=
      mul_pos (by linarith) (logCothHalf_pos (by linarith))
    rw [cothMajorant₂_two] at hstep
    linarith

lemma cothMajorant_lt_five_halves {y : ℝ} (hy : 0 < y) : cothMajorant y < 5 / 2 := by
  unfold cothMajorant
  split_ifs with h2
  · rcases eq_or_lt_of_le h2 with rfl | hlt
    · rw [cothMajorant₁_two]; norm_num
    · have hstep := step_le_cothMajorant₁ hy hlt
      have hpos : 0 < (2 - y) * logCothHalf 2 :=
        mul_pos (by linarith) (logCothHalf_pos (by norm_num))
      rw [cothMajorant₁_two] at hstep
      linarith
  · unfold cothMajorant₂
    have he2 : Real.exp (-2) ≤ 15 / 109 := by
      rw [Real.exp_neg]
      have h := inv_anti₀ (by norm_num : (0 : ℝ) < 109 / 15) exp_two_ge
      norm_num at h ⊢
      exact h
    have he6 : Real.exp (-6) ≤ (15 / 109 : ℝ) ^ 3 := by
      have hpow : Real.exp (-6) = (Real.exp (-2)) ^ 3 := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      rw [hpow]
      exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) he2 3
    have htail : 0 < 2 * Real.exp (-y) + Real.exp (-3 * y) / 3 := by positivity
    have hnum : (20 / 9 : ℝ) + (2 * (15 / 109) + (15 / 109) ^ 3 / 3) < 5 / 2 := by norm_num
    linarith

/-- **Elementary Riemann Sum Bound (Zero MeasureTheory / Zero Basel Series)**:
For any `a₀ > 0`, `h > 0`, and `N : ℕ`,
`∑ r ∈ Finset.range N, logCothHalf (a₀ + (r + 1) * h) ≤ 5 / (2 * h)`. -/
theorem logCothHalf_riemann_sum_le {a₀ h : ℝ} (ha₀ : 0 < a₀) (hh : 0 < h) (N : ℕ) :
    ∑ r ∈ Finset.range N, logCothHalf (a₀ + ((r : ℝ) + 1) * h) ≤ 5 / (2 * h) := by
  let g : ℕ → ℝ := fun r => cothMajorant (a₀ + (r : ℝ) * h)
  have hterm : ∀ r ∈ Finset.range N,
      h * logCothHalf (a₀ + ((r : ℝ) + 1) * h) ≤ g (r + 1) - g r := by
    intro r _
    have hpos_r : 0 < a₀ + (r : ℝ) * h := by positivity
    have hlt_r : a₀ + (r : ℝ) * h < a₀ + ((r : ℝ) + 1) * h := by linarith
    have hstep := step_le_cothMajorant_sub hpos_r hlt_r
    have hsub : (a₀ + ((r : ℝ) + 1) * h) - (a₀ + (r : ℝ) * h) = h := by ring
    rw [hsub] at hstep
    simpa [g, Nat.cast_add, Nat.cast_one] using hstep
  have hsum :
      h * ∑ r ∈ Finset.range N, logCothHalf (a₀ + ((r : ℝ) + 1) * h) ≤ g N - g 0 := by
    rw [Finset.mul_sum]
    calc ∑ r ∈ Finset.range N, h * logCothHalf (a₀ + ((r : ℝ) + 1) * h)
        ≤ ∑ r ∈ Finset.range N, (g (r + 1) - g r) := Finset.sum_le_sum hterm
      _ = g N - g 0 := Finset.sum_range_sub g N
  have hgN : g N < 5 / 2 := cothMajorant_lt_five_halves (by positivity)
  have hg0 : 0 < g 0 := by simpa [g] using cothMajorant_pos ha₀
  have hbound : h * ∑ r ∈ Finset.range N, logCothHalf (a₀ + ((r : ℝ) + 1) * h) ≤ 5 / 2 := by
    linarith
  have hrew : 5 / (2 * h) = (5 / 2) / h := by field_simp [ne_of_gt hh]
  rw [hrew, le_div_iff₀' hh]
  exact hbound

/-! ### Part 4: Wilkinson Condition Number Bound for Log-Spaced Spectra -/

/-- Positive target roots `u : Fin k → ℝ` with uniform logarithmic spacing at least `h > 0`. -/
structure HasLogSpacing {k : ℕ} (u : Fin k → ℝ) (h : ℝ) : Prop where
  h_pos : 0 < h
  u_pos : ∀ j : Fin k, 0 < u j
  log_gap : ∀ (i j : Fin k), i < j →
    u i * Real.exp (((j.val - i.val : ℕ) : ℝ) * h) ≤ u j

/-- The Wilkinson condition factor `Φ_k(x) = ∏ j, (x + u j) / |x - u j|`. -/
def wilkinsonCond {k : ℕ} (u : Fin k → ℝ) (x : ℝ) : ℝ :=
  ∏ j : Fin k, (x + u j) / |x - u j|

/-- Bracket endpoints `x_m^± = u m * exp (± h / 4)` are distinct from all target roots `u j`. -/
lemma bracket_endpoint_ne_root {k : ℕ} {u : Fin k → ℝ} {h : ℝ} (hu : HasLogSpacing u h)
    (m j : Fin k) (sgn : Bool) :
    u m * Real.exp (if sgn then h / 4 else -(h / 4)) ≠ u j := by
  set x : ℝ := u m * Real.exp (if sgn then h / 4 else -(h / 4))
  rcases lt_trichotomy j m with hjm | rfl | hmj
  · have hgap := hu.log_gap j m hjm
    have hdiff : (1 : ℝ) ≤ ((m.val - j.val : ℕ) : ℝ) := by
      have : 1 ≤ m.val - j.val := by omega
      exact_mod_cast this
    have hexp : Real.exp (-(h / 4)) ≤ Real.exp (if sgn then h / 4 else -(h / 4)) := by
      cases sgn <;> simp [Real.exp_le_exp]
      linarith [hu.h_pos]
    have hmul1 : u j * Real.exp h ≤ u m := by
      have h1 : Real.exp h ≤ Real.exp (((m.val - j.val : ℕ) : ℝ) * h) :=
        Real.exp_le_exp.mpr (by nlinarith [hu.h_pos])
      exact le_trans (mul_le_mul_of_nonneg_left h1 (le_of_lt (hu.u_pos j))) hgap
    have hlt : u j < x := by
      have h1 : (1 : ℝ) < Real.exp (3 * h / 4) := Real.one_lt_exp_iff.mpr (by linarith [hu.h_pos])
      calc u j < u j * Real.exp (3 * h / 4) := lt_mul_of_one_lt_right (hu.u_pos j) h1
        _ = (u j * Real.exp h) * Real.exp (-(h / 4)) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ u m * Real.exp (-(h / 4)) :=
            mul_le_mul_of_nonneg_right hmul1 (le_of_lt (Real.exp_pos _))
        _ ≤ x := mul_le_mul_of_nonneg_left hexp (le_of_lt (hu.u_pos m))
    exact ne_of_gt hlt
  · intro heq
    have h1 : Real.exp (if sgn then h / 4 else -(h / 4)) = 1 :=
      mul_left_cancel₀ (ne_of_gt (hu.u_pos j)) (by simpa [x] using heq)
    cases sgn <;> simp at h1 <;> linarith [hu.h_pos]
  · have hgap := hu.log_gap m j hmj
    have hdiff : (1 : ℝ) ≤ ((j.val - m.val : ℕ) : ℝ) := by
      have : 1 ≤ j.val - m.val := by omega
      exact_mod_cast this
    have hexp : Real.exp (if sgn then h / 4 else -(h / 4)) ≤ Real.exp (h / 4) := by
      cases sgn <;> simp [Real.exp_le_exp]
      linarith [hu.h_pos]
    have hlt : x < u j := by
      have h1 : Real.exp (h / 4) < Real.exp (((j.val - m.val : ℕ) : ℝ) * h) :=
        Real.exp_lt_exp.mpr (by nlinarith [hu.h_pos])
      calc x ≤ u m * Real.exp (h / 4) := mul_le_mul_of_nonneg_left hexp (le_of_lt (hu.u_pos m))
        _ < u m * Real.exp (((j.val - m.val : ℕ) : ℝ) * h) :=
            mul_lt_mul_of_pos_left h1 (hu.u_pos m)
        _ ≤ u j := hgap
    exact ne_of_lt hlt

/-- **Lemma 2.3 (Part 1 — Explicit Elementary Wilkinson Condition Bound)**:
For any `HasLogSpacing u h`, any `m : Fin k`, and either bracket endpoint
`x = u m * exp (± h / 4)`,
`wilkinsonCond u x ≤ (1 + 8 / h)^2 * exp (5 / h)`. -/
theorem wilkinsonCond_le_of_logSpacing {k : ℕ} {u : Fin k → ℝ} {h : ℝ}
    (hu : HasLogSpacing u h) (m : Fin k) (sgn : Bool) :
    let x : ℝ := u m * Real.exp (if sgn then h / 4 else -(h / 4))
    wilkinsonCond u x ≤ (1 + 8 / h) ^ 2 * Real.exp (5 / h) := by
  intro x
  have hh : 0 < h := hu.h_pos
  have hx_pos : 0 < x := mul_pos (hu.u_pos m) (Real.exp_pos _)
  have hne : ∀ j : Fin k, x ≠ u j := fun j => bracket_endpoint_ne_root hu m j sgn
  have hfac_pos : ∀ j : Fin k, 0 < (x + u j) / |x - u j| := fun j =>
    div_pos (add_pos hx_pos (hu.u_pos j)) (abs_pos.mpr (sub_ne_zero.mpr (hne j)))
  have hphi_pos : 0 < wilkinsonCond u x := Finset.prod_pos fun j _ => hfac_pos j
  have hlog_eq : Real.log (wilkinsonCond u x) = ∑ j : Fin k, logCothHalf |Real.log (x / u j)| := by
    unfold wilkinsonCond
    rw [Real.log_prod fun j _ => ne_of_gt (hfac_pos j)]
    exact Finset.sum_congr rfl fun j _ => log_ratio_eq_logCothHalf hx_pos (hu.u_pos j) (hne j)
  have hsplit :
      ∑ j : Fin k, logCothHalf |Real.log (x / u j)| =
        logCothHalf |Real.log (x / u m)| +
        (∑ j ∈ Finset.univ.filter (fun j : Fin k => m < j), logCothHalf |Real.log (x / u j)|) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin k => j < m), logCothHalf |Real.log (x / u j)|) := by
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
      intro j _ h1 h2; exact lt_asymm h1 h2
    rw [hpart, Finset.sum_union hdisj, add_assoc]
  have hsingle_bound : logCothHalf (h / 4) ≤ Real.log (1 + 8 / h) := by
    have h1 := logCothHalf_le_log_one_add_two_div (show 0 < h / 4 by linarith [hu.h_pos])
    have h2 : (1 : ℝ) + 2 / (h / 4) = 1 + 8 / h := by field_simp [ne_of_gt hu.h_pos]; ring
    rwa [h2] at h1
  have hm_term : logCothHalf |Real.log (x / u m)| ≤ Real.log (1 + 8 / h) := by
    have hdiv : x / u m = Real.exp (if sgn then h / 4 else -(h / 4)) := by
      dsimp [x]; field_simp [ne_of_gt (hu.u_pos m)]
    rw [hdiv, Real.log_exp]
    have habs : |(if sgn then h / 4 else -(h / 4))| = h / 4 := by
      cases sgn <;> simp [abs_of_pos (show 0 < h / 4 by linarith [hu.h_pos])]
    rw [habs]
    exact hsingle_bound
  -- Helper: given an injective map `idx : S → Finset.range k` with `a₀ + (idx j + 1)*h ≤ |log(x / u j)|`,
  -- the sum over `S` is `≤ 5 / (2 * h)`.
  have hsum_via_riemann :
      ∀ (S : Finset (Fin k)) (idx : Fin k → ℕ) (a₀ : ℝ),
        0 < a₀ →
        Set.InjOn idx (S : Set (Fin k)) →
        (∀ j ∈ S, idx j < k) →
        (∀ j ∈ S, a₀ + ((idx j : ℝ) + 1) * h ≤ |Real.log (x / u j)|) →
        ∑ j ∈ S, logCothHalf |Real.log (x / u j)| ≤ 5 / (2 * h) := by
    intro S idx a₀ ha₀ hinj hlt hlb
    calc ∑ j ∈ S, logCothHalf |Real.log (x / u j)|
        ≤ ∑ j ∈ S, logCothHalf (a₀ + ((idx j : ℝ) + 1) * h) :=
          Finset.sum_le_sum fun j hj => logCothHalf_anti (by positivity) (hlb j hj)
      _ = ∑ r ∈ S.image idx, logCothHalf (a₀ + ((r : ℝ) + 1) * h) :=
          (Finset.sum_image (f := fun r : ℕ => logCothHalf (a₀ + ((r : ℝ) + 1) * h)) hinj).symm
      _ ≤ ∑ r ∈ Finset.range k, logCothHalf (a₀ + ((r : ℝ) + 1) * h) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun r _ _ =>
            le_of_lt (logCothHalf_pos (by positivity)))
          intro r hr
          rcases Finset.mem_image.mp hr with ⟨j, hj, rfl⟩
          exact Finset.mem_range.mpr (hlt j hj)
      _ ≤ 5 / (2 * h) := logCothHalf_riemann_sum_le ha₀ hu.h_pos k
  -- Log-ratio distance bounds for `j > m` and `j < m`.
  have hdist_upper : ∀ j : Fin k, m < j →
      ((j.val - m.val : ℕ) : ℝ) * h - (if sgn then h / 4 else -(h / 4)) ≤ |Real.log (x / u j)| := by
    intro j hmj
    have hgap := hu.log_gap m j hmj
    have h1 : Real.exp (((j.val - m.val : ℕ) : ℝ) * h - (if sgn then h / 4 else -(h / 4))) ≤
        u j / x := by
      rw [le_div_iff₀ hx_pos]
      calc Real.exp (((j.val - m.val : ℕ) : ℝ) * h - (if sgn then h / 4 else -(h / 4))) * x
          = u m * Real.exp (((j.val - m.val : ℕ) : ℝ) * h) := by
            dsimp [x]; rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
        _ ≤ u j := hgap
    have h2 : ((j.val - m.val : ℕ) : ℝ) * h - (if sgn then h / 4 else -(h / 4)) ≤
        Real.log (u j / x) := by
      have hlog := Real.log_le_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at hlog
    have h3 : Real.log (u j / x) = -Real.log (x / u j) := by
      rw [← Real.log_inv, inv_div]
    calc ((j.val - m.val : ℕ) : ℝ) * h - (if sgn then h / 4 else -(h / 4))
        ≤ -Real.log (x / u j) := by linarith
      _ ≤ |Real.log (x / u j)| := neg_le_abs _
  have hdist_lower : ∀ j : Fin k, j < m →
      ((m.val - j.val : ℕ) : ℝ) * h + (if sgn then h / 4 else -(h / 4)) ≤ |Real.log (x / u j)| := by
    intro j hjm
    have hgap := hu.log_gap j m hjm
    have h1 : Real.exp (((m.val - j.val : ℕ) : ℝ) * h + (if sgn then h / 4 else -(h / 4))) ≤
        x / u j := by
      rw [le_div_iff₀ (hu.u_pos j)]
      calc Real.exp (((m.val - j.val : ℕ) : ℝ) * h + (if sgn then h / 4 else -(h / 4))) * u j
          = (u j * Real.exp (((m.val - j.val : ℕ) : ℝ) * h)) *
              Real.exp (if sgn then h / 4 else -(h / 4)) := by
            rw [Real.exp_add]; ring
        _ ≤ u m * Real.exp (if sgn then h / 4 else -(h / 4)) :=
            mul_le_mul_of_nonneg_right hgap (le_of_lt (Real.exp_pos _))
    have h2 : ((m.val - j.val : ℕ) : ℝ) * h + (if sgn then h / 4 else -(h / 4)) ≤
        Real.log (x / u j) := by
      have hlog := Real.log_le_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at hlog
    exact le_trans h2 (le_abs_self _)
  -- Combine upper and lower sums depending on `sgn`.
  have hlog_ub : Real.log (wilkinsonCond u x) ≤ 2 * Real.log (1 + 8 / h) + 5 / h := by
    rw [hlog_eq, hsplit]
    cases sgn
    · -- `sgn = false`: `x = u m * exp (-h / 4)`.
      -- Upper side `j > m` has `a₀ = h / 4`, zero extra boundary term.
      have hupper :
          ∑ j ∈ Finset.univ.filter (fun j : Fin k => m < j), logCothHalf |Real.log (x / u j)| ≤
            5 / (2 * h) := by
        apply hsum_via_riemann _ (fun j => j.val - m.val - 1) (h / 4) (by linarith [hu.h_pos])
        · intro j₁ hj₁ j₂ hj₂ heq
          dsimp only at heq
          have h1 : m.val < j₁.val := (Finset.mem_filter.mp hj₁).2
          have h2 : m.val < j₂.val := (Finset.mem_filter.mp hj₂).2
          exact Fin.ext (by omega)
        · intro j _; exact Nat.lt_of_le_of_lt (by omega) j.isLt
        · intro j hj
          have hmj : m < j := (Finset.mem_filter.mp hj).2
          have hd := hdist_upper j hmj
          simp only [Bool.false_eq_true, ↓reduceIte, sub_neg_eq_add] at hd
          have hcast : ((j.val - m.val - 1 : ℕ) : ℝ) + 1 = ((j.val - m.val : ℕ) : ℝ) := by
            have : j.val - m.val - 1 + 1 = j.val - m.val := by omega
            exact_mod_cast this
          rw [hcast]; linarith
      -- Lower side `j < m`: pull out at most one neighbor `j.val + 1 = m.val` (≤ log(1 + 8/h)),
      -- remaining `j.val + 1 < m.val` use `a₀ = 3 * h / 4`.
      have hlower :
          ∑ j ∈ Finset.univ.filter (fun j : Fin k => j < m), logCothHalf |Real.log (x / u j)| ≤
            Real.log (1 + 8 / h) + 5 / (2 * h) := by
        let S_near := Finset.univ.filter (fun j : Fin k => j < m ∧ m.val - j.val = 1)
        let S_far := Finset.univ.filter (fun j : Fin k => j < m ∧ 2 ≤ m.val - j.val)
        have hpart : Finset.univ.filter (fun j : Fin k => j < m) = S_near ∪ S_far := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S_near, S_far]
          constructor
          · intro hjm
            have hval : j.val < m.val := hjm
            by_cases h1 : m.val - j.val = 1
            · exact Or.inl ⟨hjm, h1⟩
            · exact Or.inr ⟨hjm, by omega⟩
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        have hdisj : Disjoint S_near S_far := by
          rw [Finset.disjoint_filter]
          intro j _ h1 h2; omega
        rw [hpart, Finset.sum_union hdisj]
        have hnear : ∑ j ∈ S_near, logCothHalf |Real.log (x / u j)| ≤ Real.log (1 + 8 / h) := by
          have hcard : S_near.card ≤ 1 := by
            rw [Finset.card_le_one]
            intro j₁ hj₁ j₂ hj₂
            have h1 := (Finset.mem_filter.mp hj₁).2
            have h2 := (Finset.mem_filter.mp hj₂).2
            exact Fin.ext (by omega)
          rcases Nat.eq_zero_or_pos S_near.card with hc0 | hc1
          · rw [Finset.card_eq_zero.mp hc0, Finset.sum_empty]
            exact Real.log_nonneg (by have : 0 < 8 / h := div_pos (by norm_num) hh; linarith)
          · obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp (by omega : S_near.card = 1)
            rw [hj₀, Finset.sum_singleton]
            have hmem : j₀ ∈ S_near := by rw [hj₀]; exact Finset.mem_singleton_self j₀
            have hjm : j₀ < m := (Finset.mem_filter.mp hmem).2.1
            have hdiff1 : m.val - j₀.val = 1 := (Finset.mem_filter.mp hmem).2.2
            have hd := hdist_lower j₀ hjm
            simp only [Bool.false_eq_true, ↓reduceIte, hdiff1, Nat.cast_one, one_mul] at hd
            exact le_trans (logCothHalf_anti (by linarith [hu.h_pos]) (by linarith [hu.h_pos]))
              hsingle_bound
        have hfar : ∑ j ∈ S_far, logCothHalf |Real.log (x / u j)| ≤ 5 / (2 * h) := by
          apply hsum_via_riemann _ (fun j => m.val - j.val - 2) (3 * h / 4) (by linarith [hu.h_pos])
          · intro j₁ hj₁ j₂ hj₂ heq
            dsimp only at heq
            have h1 := (Finset.mem_filter.mp hj₁).2
            have h2 := (Finset.mem_filter.mp hj₂).2
            exact Fin.ext (by omega)
          · intro j _; exact Nat.lt_of_le_of_lt (by omega) m.isLt
          · intro j hj
            have hjm : j < m := (Finset.mem_filter.mp hj).2.1
            have hge2 : 2 ≤ m.val - j.val := (Finset.mem_filter.mp hj).2.2
            have hd := hdist_lower j hjm
            simp only [Bool.false_eq_true, ↓reduceIte] at hd
            have hcast : ((m.val - j.val - 2 : ℕ) : ℝ) + 2 = ((m.val - j.val : ℕ) : ℝ) := by
              have : m.val - j.val - 2 + 2 = m.val - j.val := by omega
              exact_mod_cast this
            rw [← hcast] at hd
            linarith
        linarith
      have h5 : 5 / (2 * h) + 5 / (2 * h) = 5 / h := by ring
      linarith
    · -- `sgn = true`: `x = u m * exp (h / 4)` (exact mirror image).
      have hlower :
          ∑ j ∈ Finset.univ.filter (fun j : Fin k => j < m), logCothHalf |Real.log (x / u j)| ≤
            5 / (2 * h) := by
        apply hsum_via_riemann _ (fun j => m.val - j.val - 1) (h / 4) (by linarith [hu.h_pos])
        · intro j₁ hj₁ j₂ hj₂ heq
          dsimp only at heq
          have h1 : j₁.val < m.val := (Finset.mem_filter.mp hj₁).2
          have h2 : j₂.val < m.val := (Finset.mem_filter.mp hj₂).2
          exact Fin.ext (by omega)
        · intro j _; exact Nat.lt_of_le_of_lt (by omega) m.isLt
        · intro j hj
          have hjm : j < m := (Finset.mem_filter.mp hj).2
          have hd := hdist_lower j hjm
          simp only [↓reduceIte] at hd
          have hcast : ((m.val - j.val - 1 : ℕ) : ℝ) + 1 = ((m.val - j.val : ℕ) : ℝ) := by
            have : m.val - j.val - 1 + 1 = m.val - j.val := by omega
            exact_mod_cast this
          rw [hcast]; linarith
      have hupper :
          ∑ j ∈ Finset.univ.filter (fun j : Fin k => m < j), logCothHalf |Real.log (x / u j)| ≤
            Real.log (1 + 8 / h) + 5 / (2 * h) := by
        let S_near := Finset.univ.filter (fun j : Fin k => m < j ∧ j.val - m.val = 1)
        let S_far := Finset.univ.filter (fun j : Fin k => m < j ∧ 2 ≤ j.val - m.val)
        have hpart : Finset.univ.filter (fun j : Fin k => m < j) = S_near ∪ S_far := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S_near, S_far]
          constructor
          · intro hmj
            have hval : m.val < j.val := hmj
            by_cases h1 : j.val - m.val = 1
            · exact Or.inl ⟨hmj, h1⟩
            · exact Or.inr ⟨hmj, by omega⟩
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        have hdisj : Disjoint S_near S_far := by
          rw [Finset.disjoint_filter]
          intro j _ h1 h2; omega
        rw [hpart, Finset.sum_union hdisj]
        have hnear : ∑ j ∈ S_near, logCothHalf |Real.log (x / u j)| ≤ Real.log (1 + 8 / h) := by
          have hcard : S_near.card ≤ 1 := by
            rw [Finset.card_le_one]
            intro j₁ hj₁ j₂ hj₂
            have h1 := (Finset.mem_filter.mp hj₁).2
            have h2 := (Finset.mem_filter.mp hj₂).2
            exact Fin.ext (by omega)
          rcases Nat.eq_zero_or_pos S_near.card with hc0 | hc1
          · rw [Finset.card_eq_zero.mp hc0, Finset.sum_empty]
            exact Real.log_nonneg (by have : 0 < 8 / h := div_pos (by norm_num) hh; linarith)
          · obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp (by omega : S_near.card = 1)
            rw [hj₀, Finset.sum_singleton]
            have hmem : j₀ ∈ S_near := by rw [hj₀]; exact Finset.mem_singleton_self j₀
            have hmj : m < j₀ := (Finset.mem_filter.mp hmem).2.1
            have hdiff1 : j₀.val - m.val = 1 := (Finset.mem_filter.mp hmem).2.2
            have hd := hdist_upper j₀ hmj
            simp only [↓reduceIte, hdiff1, Nat.cast_one, one_mul] at hd
            exact le_trans (logCothHalf_anti (by linarith [hu.h_pos]) (by linarith [hu.h_pos]))
              hsingle_bound
        have hfar : ∑ j ∈ S_far, logCothHalf |Real.log (x / u j)| ≤ 5 / (2 * h) := by
          apply hsum_via_riemann _ (fun j => j.val - m.val - 2) (3 * h / 4) (by linarith [hu.h_pos])
          · intro j₁ hj₁ j₂ hj₂ heq
            dsimp only at heq
            have h1 := (Finset.mem_filter.mp hj₁).2
            have h2 := (Finset.mem_filter.mp hj₂).2
            exact Fin.ext (by omega)
          · intro j _; exact Nat.lt_of_le_of_lt (by omega) j.isLt
          · intro j hj
            have hmj : m < j := (Finset.mem_filter.mp hj).2.1
            have hge2 : 2 ≤ j.val - m.val := (Finset.mem_filter.mp hj).2.2
            have hd := hdist_upper j hmj
            simp only [↓reduceIte] at hd
            have hcast : ((j.val - m.val - 2 : ℕ) : ℝ) + 2 = ((j.val - m.val : ℕ) : ℝ) := by
              have : j.val - m.val - 2 + 2 = j.val - m.val := by omega
              exact_mod_cast this
            rw [← hcast] at hd
            linarith
        linarith
      have h5 : 5 / (2 * h) + 5 / (2 * h) = 5 / h := by ring
      linarith
  have h18_pos : 0 < 1 + 8 / h := by
    have : 0 < 8 / h := div_pos (by norm_num) hh
    linarith
  have hexp_le := Real.exp_le_exp.mpr hlog_ub
  rw [Real.exp_log hphi_pos, Real.exp_add] at hexp_le
  have hsq : Real.exp (2 * Real.log (1 + 8 / h)) = (1 + 8 / h) ^ 2 := by
    rw [show (2 : ℝ) * Real.log (1 + 8 / h) = Real.log ((1 + 8 / h) ^ 2) by
      rw [Real.log_pow]; norm_num]
    exact Real.exp_log (sq_pos_of_pos h18_pos)
  rwa [hsq] at hexp_le

/-- Specialization of `wilkinsonCond_le_of_logSpacing` to `h = 2 / √k` (`k ≥ 1`), matching
Paper 3 Lemma 2.3 with rational constant `5 / 2 = 2.5` (closing `6 - 2.5 = 3.5 > 0`). -/
theorem wilkinsonCond_le_subexp {k : ℕ} (hk : 1 ≤ k) {u : Fin k → ℝ}
    (hu : HasLogSpacing u (2 / Real.sqrt (k : ℝ))) (m : Fin k) (sgn : Bool) :
    let h : ℝ := 2 / Real.sqrt (k : ℝ)
    let x : ℝ := u m * Real.exp (if sgn then h / 4 else -(h / 4))
    wilkinsonCond u x ≤ (1 + 4 * Real.sqrt (k : ℝ)) ^ 2 * Real.exp ((5 / 2) * Real.sqrt (k : ℝ)) := by
  intro h x
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hbase := wilkinsonCond_le_of_logSpacing hu m sgn
  have h1 : 1 + 8 / h = 1 + 4 * Real.sqrt (k : ℝ) := by
    dsimp [h]; field_simp [ne_of_gt hsq_pos]; ring
  have h2 : 5 / h = (5 / 2) * Real.sqrt (k : ℝ) := by
    dsimp [h]; field_simp [ne_of_gt hsq_pos]
  simpa [h, x, h1, h2] using hbase

/-! ### Part 5: Real IVT Tight Root-Bracketing Theorem & Purely Imaginary Spectrum Bridge -/

/-- Target real-rooted polynomial `Q_tgt(X) = ∏ j, (X - C (u j))`. -/
def targetRootPoly {k : ℕ} (u : Fin k → ℝ) : Polynomial ℝ :=
  ∏ j : Fin k, (Polynomial.X - Polynomial.C (u j))

/-- Sign-flipped polynomial `Q_abs(X) = ∏ j, (X + C (u j))` whose coefficients equal `|coeff Q_tgt|`. -/
def absRootPoly {k : ℕ} (u : Fin k → ℝ) : Polynomial ℝ :=
  ∏ j : Fin k, (Polynomial.X + Polynomial.C (u j))

/-- Exact alternating-sign relation between `∏ (X - u_j)` and `∏ (X + u_j)`. -/
private lemma coeff_prod_sub_eq_alternating {k : ℕ} {u : Fin k → ℝ} (hu : ∀ j, 0 < u j)
    (s : Finset (Fin k)) :
    ∀ r : ℕ,
      (∏ j ∈ s, (Polynomial.X - Polynomial.C (u j))).coeff r =
        (-1 : ℝ) ^ (s.card - r) * (∏ j ∈ s, (Polynomial.X + Polynomial.C (u j))).coeff r ∧
      0 ≤ (∏ j ∈ s, (Polynomial.X + Polynomial.C (u j))).coeff r ∧
      (s.card < r → (∏ j ∈ s, (Polynomial.X + Polynomial.C (u j))).coeff r = 0) := by
  induction s using Finset.induction_on with
  | empty =>
    intro r
    cases r with
    | zero => simp
    | succ r => simp [Polynomial.coeff_one]
  | insert a s ha ih =>
    intro r
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    set Psub := ∏ j ∈ s, (Polynomial.X - Polynomial.C (u j))
    set Padd := ∏ j ∈ s, (Polynomial.X + Polynomial.C (u j))
    have hcoeff_sub : ((Polynomial.X - Polynomial.C (u a)) * Psub).coeff r =
        (if r = 0 then 0 else Psub.coeff (r - 1)) - u a * Psub.coeff r := by
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      cases r with
      | zero => simp
      | succ r => simp [Polynomial.coeff_X_mul]
    have hcoeff_add : ((Polynomial.X + Polynomial.C (u a)) * Padd).coeff r =
        (if r = 0 then 0 else Padd.coeff (r - 1)) + u a * Padd.coeff r := by
      rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul]
      cases r with
      | zero => simp
      | succ r => simp [Polynomial.coeff_X_mul]
    rw [hcoeff_sub, hcoeff_add]
    obtain ⟨heq_r, hnn_r, hzero_r⟩ := ih r
    have hua : 0 < u a := hu a
    cases r with
    | zero =>
      simp only [↓reduceIte, zero_sub, zero_add, Nat.sub_zero]
      refine ⟨?_, mul_nonneg (le_of_lt hua) hnn_r, by omega⟩
      rw [heq_r, Nat.sub_zero, pow_succ]; ring
    | succ r =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      obtain ⟨heq_p, hnn_p, hzero_p⟩ := ih r
      refine ⟨?_, add_nonneg hnn_p (mul_nonneg (le_of_lt hua) hnn_r), ?_⟩
      · by_cases hr : r ≤ s.card
        · have hsub1 : s.card + 1 - (r + 1) = s.card - r := by omega
          rw [hsub1, heq_p, heq_r]
          by_cases hlt : r + 1 ≤ s.card
          · have hsub2 : s.card - r = (s.card - (r + 1)) + 1 := by omega
            rw [hsub2, pow_succ]; ring
          · have h0 : Padd.coeff (r + 1) = 0 := hzero_r (by omega)
            rw [h0]; ring
        · have h0p : Padd.coeff r = 0 := hzero_p (by omega)
          have h0r : Padd.coeff (r + 1) = 0 := hzero_r (by omega)
          rw [heq_p, heq_r, h0p, h0r]; ring
      · intro hgt
        have h0p : Padd.coeff r = 0 := hzero_p (by omega)
        have h0r : Padd.coeff (r + 1) = 0 := hzero_r (by omega)
        rw [h0p, h0r]; ring

/-- Entrywise coefficient magnitude identity: `|(targetRootPoly u).coeff r| = (absRootPoly u).coeff r`. -/
lemma abs_coeff_targetRootPoly_eq {k : ℕ} {u : Fin k → ℝ} (hu : ∀ j, 0 < u j) (r : ℕ) :
    |(targetRootPoly u).coeff r| = (absRootPoly u).coeff r := by
  obtain ⟨heq, hnn, _⟩ := coeff_prod_sub_eq_alternating hu Finset.univ r
  unfold targetRootPoly absRootPoly
  rw [heq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hnn]

/-- Exact perturbation inequality: for any `Q_act` of degree `≤ k` with coefficientwise relative
error `≤ ε_rel`, at every `x ≥ 0` with `x ≠ u j`,
`|Q_act(x) - Q_tgt(x)| ≤ ε_rel * wilkinsonCond u x * |Q_tgt(x)|`. -/
lemma eval_sub_targetRootPoly_le {k : ℕ} {u : Fin k → ℝ} (hu : ∀ j, 0 < u j)
    {Q_act : Polynomial ℝ} (hdeg : Q_act.natDegree ≤ k) {ε_rel : ℝ} (_hε : 0 ≤ ε_rel)
    (herr : ∀ r : ℕ, r ≤ k →
      |Q_act.coeff r - (targetRootPoly u).coeff r| ≤ ε_rel * |(targetRootPoly u).coeff r|)
    {x : ℝ} (hx : 0 ≤ x) (hne : ∀ j : Fin k, x ≠ u j) :
    |Q_act.eval x - (targetRootPoly u).eval x| ≤
      ε_rel * wilkinsonCond u x * |(targetRootPoly u).eval x| := by
  have hdeg_tgt : (targetRootPoly u).natDegree ≤ k := by
    have h1 : (targetRootPoly u).natDegree ≤ ∑ _j : Fin k, (Polynomial.X - Polynomial.C (u _j)).natDegree :=
      Polynomial.natDegree_prod_le Finset.univ _
    have h2 : ∀ j : Fin k, (Polynomial.X - Polynomial.C (u j)).natDegree = 1 :=
      fun j => Polynomial.natDegree_X_sub_C (u j)
    simpa [h2] using h1
  have hdeg_abs : (absRootPoly u).natDegree ≤ k := by
    have h1 : (absRootPoly u).natDegree ≤ ∑ _j : Fin k, (Polynomial.X + Polynomial.C (u _j)).natDegree :=
      Polynomial.natDegree_prod_le Finset.univ _
    have h2 : ∀ j : Fin k, (Polynomial.X + Polynomial.C (u j)).natDegree = 1 :=
      fun j => Polynomial.natDegree_X_add_C (u j)
    simpa [h2] using h1
  have hdeg_sub : (Q_act - targetRootPoly u).natDegree ≤ k :=
    le_trans (Polynomial.natDegree_sub_le Q_act (targetRootPoly u)) (max_le hdeg hdeg_tgt)
  have heval_sub : Q_act.eval x - (targetRootPoly u).eval x =
      ∑ r ∈ Finset.range (k + 1), (Q_act.coeff r - (targetRootPoly u).coeff r) * x ^ r := by
    rw [← Polynomial.eval_sub, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_sub)]
    exact Finset.sum_congr rfl fun r _ => by rw [Polynomial.coeff_sub]
  have heval_abs : (absRootPoly u).eval x =
      ∑ r ∈ Finset.range (k + 1), (absRootPoly u).coeff r * x ^ r :=
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_abs) x
  have hbound1 : |Q_act.eval x - (targetRootPoly u).eval x| ≤ ε_rel * (absRootPoly u).eval x := by
    rw [heval_sub, heval_abs, Finset.mul_sum]
    calc |∑ r ∈ Finset.range (k + 1), (Q_act.coeff r - (targetRootPoly u).coeff r) * x ^ r|
        ≤ ∑ r ∈ Finset.range (k + 1), |(Q_act.coeff r - (targetRootPoly u).coeff r) * x ^ r| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ Finset.range (k + 1), ε_rel * ((absRootPoly u).coeff r * x ^ r) := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          rw [abs_mul, abs_of_nonneg (pow_nonneg hx r), ← abs_coeff_targetRootPoly_eq hu r]
          have h := mul_le_mul_of_nonneg_right (herr r hrk) (pow_nonneg hx r)
          linarith
  have hprod_eq : (absRootPoly u).eval x = wilkinsonCond u x * |(targetRootPoly u).eval x| := by
    unfold absRootPoly targetRootPoly wilkinsonCond
    rw [Polynomial.eval_prod, Polynomial.eval_prod, Finset.abs_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hne_j : |x - u j| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr (hne j))
    exact (div_mul_cancel₀ _ hne_j).symm
  rw [hprod_eq] at hbound1
  linarith

/-- Strict sign flip of `targetRootPoly u` across every bracket interval `[x_m^-, x_m^+]`. -/
lemma targetRootPoly_bracket_sign_flip {k : ℕ} {u : Fin k → ℝ} {h : ℝ}
    (hu : HasLogSpacing u h) (m : Fin k) :
    (targetRootPoly u).eval (u m * Real.exp (-(h / 4))) *
      (targetRootPoly u).eval (u m * Real.exp (h / 4)) < 0 := by
  set xm_lo : ℝ := u m * Real.exp (-(h / 4))
  set xm_hi : ℝ := u m * Real.exp (h / 4)
  unfold targetRootPoly
  rw [Polynomial.eval_prod, Polynomial.eval_prod, ← Finset.prod_mul_distrib,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ m)]
  have hm_neg :
      (Polynomial.eval xm_lo (Polynomial.X - Polynomial.C (u m))) *
      (Polynomial.eval xm_hi (Polynomial.X - Polynomial.C (u m))) < 0 := by
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have h1 : xm_lo < u m := by
      have : Real.exp (-(h / 4)) < 1 := Real.exp_lt_one_iff.mpr (by linarith [hu.h_pos])
      exact mul_lt_of_lt_one_right (hu.u_pos m) this
    have h2 : u m < xm_hi := by
      have : (1 : ℝ) < Real.exp (h / 4) := Real.one_lt_exp_iff.mpr (by linarith [hu.h_pos])
      exact lt_mul_of_one_lt_right (hu.u_pos m) this
    exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
  have hrest_pos :
      0 < ∏ j ∈ Finset.univ.erase m,
        (Polynomial.eval xm_lo (Polynomial.X - Polynomial.C (u j))) *
        (Polynomial.eval xm_hi (Polynomial.X - Polynomial.C (u j))) := by
    apply Finset.prod_pos
    intro j hj
    have hjm_ne : j ≠ m := (Finset.mem_erase.mp hj).1
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rcases lt_or_gt_of_ne hjm_ne with hlt | hgt
    · have hgap := hu.log_gap j m hlt
      have hdiff : (1 : ℝ) ≤ ((m.val - j.val : ℕ) : ℝ) := by
        have : 1 ≤ m.val - j.val := by omega
        exact_mod_cast this
      have hlo : u j < xm_lo := by
        have h1 : (1 : ℝ) < Real.exp (3 * h / 4) := Real.one_lt_exp_iff.mpr (by linarith [hu.h_pos])
        have h2 : Real.exp h ≤ Real.exp (((m.val - j.val : ℕ) : ℝ) * h) :=
          Real.exp_le_exp.mpr (by nlinarith [hu.h_pos])
        calc u j < u j * Real.exp (3 * h / 4) := lt_mul_of_one_lt_right (hu.u_pos j) h1
          _ = (u j * Real.exp h) * Real.exp (-(h / 4)) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          _ ≤ (u j * Real.exp (((m.val - j.val : ℕ) : ℝ) * h)) * Real.exp (-(h / 4)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h2 (le_of_lt (hu.u_pos j))) (le_of_lt (Real.exp_pos _))
          _ ≤ xm_lo := mul_le_mul_of_nonneg_right hgap (le_of_lt (Real.exp_pos _))
      have hhi : xm_lo < xm_hi :=
        mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith [hu.h_pos])) (hu.u_pos m)
      exact mul_pos (by linarith) (by linarith)
    · have hgap := hu.log_gap m j hgt
      have hdiff : (1 : ℝ) ≤ ((j.val - m.val : ℕ) : ℝ) := by
        have : 1 ≤ j.val - m.val := by omega
        exact_mod_cast this
      have hhi : xm_hi < u j := by
        have h1 : Real.exp (h / 4) < Real.exp (((j.val - m.val : ℕ) : ℝ) * h) :=
          Real.exp_lt_exp.mpr (by nlinarith [hu.h_pos])
        exact lt_of_lt_of_le (mul_lt_mul_of_pos_left h1 (hu.u_pos m)) hgap
      have hlo : xm_lo < xm_hi :=
        mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith [hu.h_pos])) (hu.u_pos m)
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  exact mul_neg_of_neg_of_pos hm_neg hrest_pos

/-- **Lemma 2.3 (Part 2 — Main Real IVT Tight Root-Bracketing Theorem)**:
Given target roots `u` with `HasLogSpacing u h`, a perturbed polynomial `Q_act : Polynomial ℝ`
of degree `≤ k` with relative coefficient error `≤ ε_rel`, and
`ε_rel * ((1 + 8 / h)^2 * exp (5 / h)) < 1 / 2`:
there exists a strictly increasing positive root tuple `u_tilde : Fin k → ℝ` such that
1. `u m * exp (-h / 4) < u_tilde m < u m * exp (h / 4)` for all `m`,
2. `HasLogSpacing u_tilde (h / 2)`, and
3. `Q_act.IsRoot (u_tilde m)` for all `m`. -/
theorem ivt_tight_root_bracketing {k : ℕ} {u : Fin k → ℝ} {h : ℝ}
    (hu : HasLogSpacing u h) {Q_act : Polynomial ℝ} (hdeg : Q_act.natDegree ≤ k)
    {ε_rel : ℝ} (hε : 0 ≤ ε_rel)
    (herr : ∀ r : ℕ, r ≤ k →
      |Q_act.coeff r - (targetRootPoly u).coeff r| ≤ ε_rel * |(targetRootPoly u).coeff r|)
    (hmargin : ε_rel * ((1 + 8 / h) ^ 2 * Real.exp (5 / h)) < 1 / 2) :
    ∃ u_tilde : Fin k → ℝ,
      (∀ m : Fin k, u m * Real.exp (-(h / 4)) < u_tilde m ∧ u_tilde m < u m * Real.exp (h / 4)) ∧
      StrictMono u_tilde ∧
      HasLogSpacing u_tilde (h / 2) ∧
      (∀ m : Fin k, Q_act.IsRoot (u_tilde m)) := by
  have hroot_each : ∀ m : Fin k,
      ∃ r : ℝ, u m * Real.exp (-(h / 4)) < r ∧ r < u m * Real.exp (h / 4) ∧ Q_act.IsRoot r := by
    intro m
    set a : ℝ := u m * Real.exp (-(h / 4))
    set b : ℝ := u m * Real.exp (h / 4)
    have ha_pos : 0 < a := mul_pos (hu.u_pos m) (Real.exp_pos _)
    have hb_pos : 0 < b := mul_pos (hu.u_pos m) (Real.exp_pos _)
    have hab : a < b :=
      mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith [hu.h_pos])) (hu.u_pos m)
    have hsign_agree : ∀ (sgn : Bool),
        let x := u m * Real.exp (if sgn then h / 4 else -(h / 4))
        |Q_act.eval x - (targetRootPoly u).eval x| < |(targetRootPoly u).eval x| := by
      intro sgn
      dsimp only
      set x : ℝ := u m * Real.exp (if sgn then h / 4 else -(h / 4))
      have hx_pos : 0 < x := mul_pos (hu.u_pos m) (Real.exp_pos _)
      have hne : ∀ j : Fin k, x ≠ u j := fun j => bracket_endpoint_ne_root hu m j sgn
      have hQtgt_ne : (targetRootPoly u).eval x ≠ 0 := by
        unfold targetRootPoly
        rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
        intro j _
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        exact sub_ne_zero.mpr (hne j)
      have hQtgt_abs_pos : 0 < |(targetRootPoly u).eval x| := abs_pos.mpr hQtgt_ne
      have h1 := eval_sub_targetRootPoly_le hu.u_pos hdeg hε herr (le_of_lt hx_pos) hne
      have h2 := wilkinsonCond_le_of_logSpacing hu m sgn
      have h3 : ε_rel * wilkinsonCond u x < 1 := by
        have hmul := mul_le_mul_of_nonneg_left h2 hε
        linarith
      calc |Q_act.eval x - (targetRootPoly u).eval x|
          ≤ ε_rel * wilkinsonCond u x * |(targetRootPoly u).eval x| := h1
        _ < 1 * |(targetRootPoly u).eval x| := mul_lt_mul_of_pos_right h3 hQtgt_abs_pos
        _ = |(targetRootPoly u).eval x| := one_mul _
    have hdiff_a : |Q_act.eval a - (targetRootPoly u).eval a| < |(targetRootPoly u).eval a| := by
      simpa [a] using hsign_agree false
    have hdiff_b : |Q_act.eval b - (targetRootPoly u).eval b| < |(targetRootPoly u).eval b| := by
      simpa [b] using hsign_agree true
    have hflip := targetRootPoly_bracket_sign_flip hu m
    have hcont : ContinuousOn (fun x => Q_act.eval x) (Set.Icc a b) :=
      Q_act.continuous.continuousOn
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul (ne_of_lt hflip)) with hQa_neg | hQa_pos
    · have hQb_pos : 0 < (targetRootPoly u).eval b := by nlinarith
      have hact_a : Q_act.eval a < 0 := by
        rw [abs_of_neg hQa_neg] at hdiff_a
        have := (abs_lt.mp hdiff_a).2; linarith
      have hact_b : 0 < Q_act.eval b := by
        rw [abs_of_pos hQb_pos] at hdiff_b
        have := (abs_lt.mp hdiff_b).1; linarith
      have h0_mem : (0 : ℝ) ∈ Set.Icc (Q_act.eval a) (Q_act.eval b) :=
        ⟨le_of_lt hact_a, le_of_lt hact_b⟩
      obtain ⟨r, hr_mem, hr0⟩ := intermediate_value_Icc (le_of_lt hab) hcont h0_mem
      have hra : a < r := lt_of_le_of_ne hr_mem.1 (by intro heq; subst heq; linarith)
      have hrb : r < b := lt_of_le_of_ne hr_mem.2 (by intro heq; subst heq; linarith)
      exact ⟨r, hra, hrb, hr0⟩
    · have hQb_neg : (targetRootPoly u).eval b < 0 := by nlinarith
      have hact_a : 0 < Q_act.eval a := by
        rw [abs_of_pos hQa_pos] at hdiff_a
        have := (abs_lt.mp hdiff_a).1; linarith
      have hact_b : Q_act.eval b < 0 := by
        rw [abs_of_neg hQb_neg] at hdiff_b
        have := (abs_lt.mp hdiff_b).2; linarith
      have h0_mem : (0 : ℝ) ∈ Set.Icc (Q_act.eval b) (Q_act.eval a) :=
        ⟨le_of_lt hact_b, le_of_lt hact_a⟩
      obtain ⟨r, hr_mem, hr0⟩ := intermediate_value_Icc' (le_of_lt hab) hcont h0_mem
      have hra : a < r := lt_of_le_of_ne hr_mem.1 (by intro heq; subst heq; linarith)
      have hrb : r < b := lt_of_le_of_ne hr_mem.2 (by intro heq; subst heq; linarith)
      exact ⟨r, hra, hrb, hr0⟩
  choose u_tilde hlo hhi hroot using hroot_each
  have hbrack : ∀ m : Fin k, u m * Real.exp (-(h / 4)) < u_tilde m ∧ u_tilde m < u m * Real.exp (h / 4) :=
    fun m => ⟨hlo m, hhi m⟩
  have hu_pos : ∀ m : Fin k, 0 < u_tilde m := fun m =>
    lt_trans (mul_pos (hu.u_pos m) (Real.exp_pos _)) (hbrack m).1
  have hlog_half : HasLogSpacing u_tilde (h / 2) := by
    refine ⟨by linarith [hu.h_pos], hu_pos, ?_⟩
    intro i j hij
    have hgap := hu.log_gap i j hij
    have hdiff_ge1 : (1 : ℝ) ≤ ((j.val - i.val : ℕ) : ℝ) := by
      have : 1 ≤ j.val - i.val := by omega
      exact_mod_cast this
    have hexp_le :
        Real.exp (h / 4 + ((j.val - i.val : ℕ) : ℝ) * (h / 2)) ≤
          Real.exp (((j.val - i.val : ℕ) : ℝ) * h - h / 4) :=
      Real.exp_le_exp.mpr (by nlinarith [hu.h_pos])
    calc u_tilde i * Real.exp (((j.val - i.val : ℕ) : ℝ) * (h / 2))
        ≤ (u i * Real.exp (h / 4)) * Real.exp (((j.val - i.val : ℕ) : ℝ) * (h / 2)) :=
          mul_le_mul_of_nonneg_right (le_of_lt (hbrack i).2) (le_of_lt (Real.exp_pos _))
      _ = u i * Real.exp (h / 4 + ((j.val - i.val : ℕ) : ℝ) * (h / 2)) := by
          rw [mul_assoc, ← Real.exp_add]
      _ ≤ u i * Real.exp (((j.val - i.val : ℕ) : ℝ) * h - h / 4) :=
          mul_le_mul_of_nonneg_left hexp_le (le_of_lt (hu.u_pos i))
      _ = (u i * Real.exp (((j.val - i.val : ℕ) : ℝ) * h)) * Real.exp (-(h / 4)) := by
          rw [mul_assoc, ← Real.exp_add, sub_eq_add_neg]
      _ ≤ u j * Real.exp (-(h / 4)) :=
          mul_le_mul_of_nonneg_right hgap (le_of_lt (Real.exp_pos _))
      _ ≤ u_tilde j := le_of_lt (hbrack j).1
  have hmono : StrictMono u_tilde := by
    intro i j hij
    have h1 := hlog_half.log_gap i j hij
    have hdiff_pos : (0 : ℝ) < ((j.val - i.val : ℕ) : ℝ) := by
      have : 0 < j.val - i.val := by omega
      exact_mod_cast this
    have hexp_gt1 : (1 : ℝ) < Real.exp (((j.val - i.val : ℕ) : ℝ) * (h / 2)) :=
      Real.one_lt_exp_iff.mpr (mul_pos hdiff_pos (by linarith [hu.h_pos]))
    exact lt_of_lt_of_le (lt_mul_of_one_lt_right (hu_pos i) hexp_gt1) h1
  exact ⟨u_tilde, hbrack, hmono, hlog_half, hroot⟩

/-- If `Q_act` is monic of degree `k` and has `k` strictly increasing roots `u_tilde`, then
`Q_act` factors identically as `∏ j, (X - C (u_tilde j))` (all `k` roots are simple). -/
theorem perturbed_poly_eq_prod_roots {k : ℕ} {Q_act : Polynomial ℝ}
    (hmonic : Q_act.Monic) (hdeg : Q_act.natDegree = k)
    {u_tilde : Fin k → ℝ} (hmono : StrictMono u_tilde)
    (hroot : ∀ m : Fin k, Q_act.IsRoot (u_tilde m)) :
    Q_act = ∏ j : Fin k, (Polynomial.X - Polynomial.C (u_tilde j)) := by
  have hdvd : (∏ j : Fin k, (Polynomial.X - Polynomial.C (u_tilde j))) ∣ Q_act := by
    have hcoprime : Set.Pairwise ((Finset.univ : Finset (Fin k)) : Set (Fin k))
        (fun i j => IsCoprime (Polynomial.X - Polynomial.C (u_tilde i))
          (Polynomial.X - Polynomial.C (u_tilde j))) := by
      intro i _ j _ hij
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hmono.injective.ne hij)))
    exact Finset.prod_dvd_of_coprime hcoprime fun j _ => Polynomial.dvd_iff_isRoot.mpr (hroot j)
  rcases hdvd with ⟨q, hq⟩
  have hprod_monic : (∏ j : Fin k, (Polynomial.X - Polynomial.C (u_tilde j))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C (u_tilde j)
  have hprod_deg : (∏ j : Fin k, (Polynomial.X - Polynomial.C (u_tilde j))).natDegree = k := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C (u_tilde j)]
    simp
  have hq_ne : q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hq; exact hmonic.ne_zero hq
  have hq_deg : q.natDegree = 0 := by
    have hd := congrArg Polynomial.natDegree hq
    rw [hdeg, Polynomial.natDegree_mul hprod_monic.ne_zero hq_ne, hprod_deg] at hd
    omega
  have hq_lead : q.leadingCoeff = 1 := by
    have hl := congrArg Polynomial.leadingCoeff hq
    rw [hmonic.leadingCoeff, Polynomial.leadingCoeff_mul, hprod_monic.leadingCoeff, one_mul] at hl
    exact hl.symm
  have hq_one : q = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg]
    have hcoeff0 : q.coeff 0 = 1 := by
      simpa [Polynomial.leadingCoeff, hq_deg] using hq_lead
    rw [hcoeff0, map_one]
  rw [hq, hq_one, mul_one]

/-- **Tier 2 → Tier 1 Bridge**:
Given `HasLogSpacing u_tilde (h / 2)` with `k ≥ 1` and `h ≤ 4`, the square-root frequencies
`ω_tilde j := √(u_tilde j)` satisfy `HasUniformSpacing ω_tilde (ω_tilde 0 * (h / 4))`,
plugging directly into `CTLN/RealPartSpectral.lean` (Lemma 2.4). -/
theorem perturbed_freq_hasUniformSpacing {k : ℕ} (hk : 1 ≤ k) {u_tilde : Fin k → ℝ} {h : ℝ}
    (hh_pos : 0 < h) (hh_le : h ≤ 4) (hu : HasLogSpacing u_tilde (h / 2)) :
    let ω_tilde : Fin k → ℝ := fun j => Real.sqrt (u_tilde j)
    let j0 : Fin k := ⟨0, by omega⟩
    HasUniformSpacing ω_tilde (ω_tilde j0 * (h / 4)) := by
  intro ω_tilde j0
  have hω0_pos : 0 < ω_tilde j0 := Real.sqrt_pos.mpr (hu.u_pos j0)
  have hΔ_pos : 0 < ω_tilde j0 * (h / 4) := by positivity
  have hsqrt_gap : ∀ (i j : Fin k), i < j →
      ω_tilde i * Real.exp (((j.val - i.val : ℕ) : ℝ) * (h / 4)) ≤ ω_tilde j := by
    intro i j hij
    have h1 := hu.log_gap i j hij
    have h2 : Real.sqrt (u_tilde i * Real.exp (((j.val - i.val : ℕ) : ℝ) * (h / 2))) ≤
        Real.sqrt (u_tilde j) := Real.sqrt_le_sqrt h1
    have h3 : Real.sqrt (Real.exp (((j.val - i.val : ℕ) : ℝ) * (h / 2))) =
        Real.exp (((j.val - i.val : ℕ) : ℝ) * (h / 4)) := by
      rw [show ((j.val - i.val : ℕ) : ℝ) * (h / 2) =
            (((j.val - i.val : ℕ) : ℝ) * (h / 4)) + (((j.val - i.val : ℕ) : ℝ) * (h / 4)) by ring,
          Real.exp_add, Real.sqrt_mul_self (le_of_lt (Real.exp_pos _))]
    rw [Real.sqrt_mul (le_of_lt (hu.u_pos i)), h3] at h2
    exact h2
  have hω_mono : ∀ j : Fin k, ω_tilde j0 ≤ ω_tilde j := by
    intro j
    rcases eq_or_lt_of_le (Nat.zero_le j.val) with heq | hlt
    · have : j = j0 := Fin.ext heq.symm
      rw [this]
    · have h1 := hsqrt_gap j0 j (Fin.mk_lt_mk.mpr hlt)
      have h2 : (1 : ℝ) ≤ Real.exp (((j.val - j0.val : ℕ) : ℝ) * (h / 4)) :=
        Real.one_le_exp (by positivity)
      exact le_trans (le_mul_of_one_le_right (le_of_lt hω0_pos) h2) h1
  refine ⟨hΔ_pos, ?_, ?_⟩
  · intro j
    rcases eq_or_lt_of_le (Nat.zero_le j.val) with heq | hlt
    · have hj0 : j = j0 := Fin.ext heq.symm
      rw [hj0]
      simp only [j0, Nat.cast_zero, zero_add, mul_one]
      nlinarith
    · have h1 := hsqrt_gap j0 j (Fin.mk_lt_mk.mpr hlt)
      have hexp := Real.add_one_le_exp (((j.val - j0.val : ℕ) : ℝ) * (h / 4))
      have hsub : j.val - j0.val = j.val := rfl
      rw [hsub] at h1 hexp
      have h2 : ω_tilde j0 * (1 + (j.val : ℝ) * (h / 4)) ≤ ω_tilde j :=
        le_trans (mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hω0_pos)) h1
      have h3 : ω_tilde j0 * (h / 4) * ((j.val : ℝ) + 1) ≤
          ω_tilde j0 * (1 + (j.val : ℝ) * (h / 4)) := by
        nlinarith
      linarith
  · intro i j hij
    have h1 := hsqrt_gap i j hij
    have hexp := Real.add_one_le_exp (((j.val - i.val : ℕ) : ℝ) * (h / 4))
    have h2 : ω_tilde i * (((j.val - i.val : ℕ) : ℝ) * (h / 4)) ≤ ω_tilde j - ω_tilde i := by
      have hmul := mul_le_mul_of_nonneg_left hexp (le_of_lt (Real.sqrt_pos.mpr (hu.u_pos i)))
      linarith
    have h3 : ω_tilde j0 * (h / 4) * ((j.val - i.val : ℕ) : ℝ) ≤
        ω_tilde i * (((j.val - i.val : ℕ) : ℝ) * (h / 4)) := by
      have hi0 := hω_mono i
      have hnn : 0 ≤ ((j.val - i.val : ℕ) : ℝ) * (h / 4) := by positivity
      have hmul := mul_le_mul_of_nonneg_right hi0 hnn
      linarith
    linarith

/-- **Purely Imaginary Simple Roots of `E_k^act(z)`**:
For any strictly increasing positive frequencies `ω_tilde`, every complex root `z` of
`evenSpecPoly ω_tilde` is purely imaginary (`z.re = 0`) and equals `± I * ω_tilde j` for a
unique `j : Fin k`. -/
theorem perturbed_evenSpecPoly_purely_imaginary_roots {k : ℕ} {ω_tilde : Fin k → ℝ}
    (hpos : ∀ j, 0 < ω_tilde j) (hmono : StrictMono ω_tilde) {z : ℂ}
    (hroot : (evenSpecPoly ω_tilde).IsRoot z) :
    z.re = 0 ∧ ∃ j : Fin k, z = Complex.I * (ω_tilde j : ℂ) ∨ z = -(Complex.I * (ω_tilde j : ℂ)) := by
  have hE0 : Polynomial.eval z (evenSpecPoly ω_tilde) = 0 := hroot
  rw [eval_evenSpecPoly, Finset.prod_eq_zero_iff] at hE0
  obtain ⟨j, _, hj0⟩ := hE0
  have hmul : (z - Complex.I * (ω_tilde j : ℂ)) * (z + Complex.I * (ω_tilde j : ℂ)) = 0 := by
    have h1 : (z - Complex.I * (ω_tilde j : ℂ)) * (z + Complex.I * (ω_tilde j : ℂ)) =
        z ^ 2 + (ω_tilde j : ℂ) ^ 2 := by
      ring_nf; simp [Complex.I_sq]
    rw [h1, hj0]
  have _ := hpos j
  have _ := hmono
  rcases mul_eq_zero.mp hmul with h1 | h2
  · have hz : z = Complex.I * (ω_tilde j : ℂ) := sub_eq_zero.mp h1
    refine ⟨by simp [hz], ⟨j, Or.inl hz⟩⟩
  · have hz : z = -(Complex.I * (ω_tilde j : ℂ)) := eq_neg_of_add_eq_zero_left h2
    refine ⟨by simp [hz], ⟨j, Or.inr hz⟩⟩

end

end CTLN
