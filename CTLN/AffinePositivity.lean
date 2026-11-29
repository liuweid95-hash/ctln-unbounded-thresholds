import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Paper 3 Tier 1 General Lemma: Strict Positivity Affine Downward Induction

This module formalizes **Section 3** of `PAPER3_SUPERLOG_PROOF_SPEC.md` in Lean 4.33.1 + Mathlib
using purely elementary real algebra and finite induction (zero complex analysis, zero `exp`/`sqrt`,
standard axioms only).

For every integer `k ≥ 3`, coupling `c := k + 1 ≥ 4`, bottom parameter `M ≥ 1`, and level weights
`W : ℕ → ℝ` (`W 0 ≥ 4`, `1 ≤ W j` for `1 ≤ j ≤ k - 2`, where `W (ℓ - 1)` is the weight of class
`A_ℓ` at level `ℓ ∈ {2, ..., k - 1}`):

1. **`affineA_bounds` / `affineALevel_bounds`**:
   Downward induction proves `(c - 1) / (c^2 * W (ℓ - 1)) < a_ℓ < 1 / (c * W (ℓ - 1)) < 1 / 2`
   for every `2 ≤ ℓ ≤ k - 1`.
2. **`affineB_bounds` / `affineBLevel_bounds`**:
   Downward induction proves `0 < b_ℓ < 2 * k` for every `2 ≤ ℓ ≤ k - 1`.
3. **`bottomX_bounds`**:
   Matching at level `ℓ = 2` yields `0 < x < 1 / (2 * k * c^3 * M^2)`.
4. **`cascadeSolution_solves_core_system`**:
   The explicit `3k`-vector `v = cascadeSolution k M W` satisfies the exact core linear system
   `(I_{3k} + (k + 1) • (cascadeCoreN k * diagonal (cascadeCoreW k M W))) *ᵥ v = 1_{3k}`.
5. **`cascadeSolution_strictly_positive`**:
   Whenever `W j ≤ k * (k + 1) * M^2` for all `1 ≤ j ≤ k - 2`, all `3k` coordinates of
   `cascadeSolution k M W` are strictly positive (`∀ i, 0 < v i`) AND the clone-class positivity
   margin holds (`0 < 1 - (k + 1) * v 0`).
-/

namespace CTLN

noncomputable section

open Matrix BigOperators

/-! ### Part 1: Downward Affine Coefficients `a_ℓ` and `b_ℓ` -/

/-- Step-from-top affine intercept `a_{k - 1 - t}` (`0 ≤ t ≤ k - 3`).
At `t = 0` (`ℓ = k - 1`), `a_{k-1} = (c^2 - c + 1) / (c^3 * W (k - 2))`.
At `t + 1` (`ℓ - 1 = k - 2 - t`), `a_{ℓ-1} = (c - 1 + a_ℓ) / (c^2 * W (k - 3 - t))`. -/
def affineA (k : ℕ) (W : ℕ → ℝ) : ℕ → ℝ
  | 0 =>
    let c : ℝ := (k : ℝ) + 1
    (c ^ 2 - c + 1) / (c ^ 3 * W (k - 2))
  | t + 1 =>
    let c : ℝ := (k : ℝ) + 1
    (c - 1 + affineA k W t) / (c ^ 2 * W (k - 3 - t))

/-- Step-from-top affine slope `b_{k - 1 - t}` (`0 ≤ t ≤ k - 3`).
At `t = 0` (`ℓ = k - 1`), `b_{k-1} = 1 / (k - 1) + 1 / (c^3 * W (k - 2))`.
At `t + 1` (`ℓ - 1 = k - 2 - t`), `b_{ℓ-1} = (t + 2) / (k - 2 - t) + b_ℓ / (c^2 * W (k - 3 - t))`. -/
def affineB (k : ℕ) (W : ℕ → ℝ) : ℕ → ℝ
  | 0 =>
    let c : ℝ := (k : ℝ) + 1
    (1 : ℝ) / ((k : ℝ) - 1) + 1 / (c ^ 3 * W (k - 2))
  | t + 1 =>
    let c : ℝ := (k : ℝ) + 1
    (((t + 2 : ℕ) : ℝ) / ((k - 2 - t : ℕ) : ℝ)) + affineB k W t / (c ^ 2 * W (k - 3 - t))

/-- Level-indexed intercept `a_ℓ` for `2 ≤ ℓ ≤ k - 1`. -/
def affineALevel (k : ℕ) (W : ℕ → ℝ) (ℓ : ℕ) : ℝ :=
  affineA k W (k - 1 - ℓ)

/-- Level-indexed slope `b_ℓ` for `2 ≤ ℓ ≤ k - 1`. -/
def affineBLevel (k : ℕ) (W : ℕ → ℝ) (ℓ : ℕ) : ℝ :=
  affineB k W (k - 1 - ℓ)

lemma affineALevel_top {k : ℕ} (W : ℕ → ℝ) :
    affineALevel k W (k - 1) =
      (((k : ℝ) + 1) ^ 2 - ((k : ℝ) + 1) + 1) / (((k : ℝ) + 1) ^ 3 * W (k - 2)) := by
  unfold affineALevel
  simp [affineA]

lemma affineALevel_step {k ℓ : ℕ} (hℓ_lo : 3 ≤ ℓ) (hℓ_hi : ℓ ≤ k - 1) (W : ℕ → ℝ) :
    affineALevel k W (ℓ - 1) =
      (((k : ℝ) + 1) - 1 + affineALevel k W ℓ) / (((k : ℝ) + 1) ^ 2 * W (ℓ - 2)) := by
  unfold affineALevel
  have hsub : k - 1 - (ℓ - 1) = (k - 1 - ℓ) + 1 := by omega
  have hw : k - 3 - (k - 1 - ℓ) = ℓ - 2 := by omega
  rw [hsub, affineA, hw]

lemma affineBLevel_top {k : ℕ} (W : ℕ → ℝ) :
    affineBLevel k W (k - 1) =
      1 / ((k : ℝ) - 1) + 1 / (((k : ℝ) + 1) ^ 3 * W (k - 2)) := by
  unfold affineBLevel
  simp [affineB]

lemma affineBLevel_step {k ℓ : ℕ} (hℓ_lo : 3 ≤ ℓ) (hℓ_hi : ℓ ≤ k - 1) (W : ℕ → ℝ) :
    affineBLevel k W (ℓ - 1) =
      (((k - (ℓ - 1) : ℕ) : ℝ) / ((ℓ - 1 : ℕ) : ℝ)) +
        affineBLevel k W ℓ / (((k : ℝ) + 1) ^ 2 * W (ℓ - 2)) := by
  unfold affineBLevel
  have hsub : k - 1 - (ℓ - 1) = (k - 1 - ℓ) + 1 := by omega
  have hnum : (k - 1 - ℓ) + 2 = k - (ℓ - 1) := by omega
  have hden : k - 2 - (k - 1 - ℓ) = ℓ - 1 := by omega
  have hw : k - 3 - (k - 1 - ℓ) = ℓ - 2 := by omega
  rw [hsub, affineB, hnum, hden, hw]

/-- **Downward Induction Bound for `a_{k - 1 - t}`**:
For all `k ≥ 3`, `1 ≤ W j` (`1 ≤ j ≤ k - 2`), and `t ≤ k - 3`, setting `c = k + 1`:
`(c - 1) / (c^2 * W (k - 2 - t)) < affineA k W t < 1 / (c * W (k - 2 - t)) < 1 / 2`. -/
theorem affineA_bounds {k : ℕ} (hk : 3 ≤ k) {W : ℕ → ℝ}
    (hW_lb : ∀ j : ℕ, 1 ≤ j → j ≤ k - 2 → 1 ≤ W j) :
    ∀ t : ℕ, t ≤ k - 3 →
      let c : ℝ := (k : ℝ) + 1
      (c - 1) / (c ^ 2 * W (k - 2 - t)) < affineA k W t ∧
        affineA k W t < 1 / (c * W (k - 2 - t)) ∧
        1 / (c * W (k - 2 - t)) < 1 / 2 := by
  have hk_r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  set c : ℝ := (k : ℝ) + 1
  have hc4 : (4 : ℝ) ≤ c := by dsimp [c]; linarith
  have hc_pos : (0 : ℝ) < c := by linarith
  intro t ht
  induction t with
  | zero =>
    have hW1 : 1 ≤ W (k - 2) := hW_lb (k - 2) (by omega) (by omega)
    have hW_pos : 0 < W (k - 2) := by linarith
    have hden3 : 0 < c ^ 3 * W (k - 2) := by positivity
    have hden2 : 0 < c ^ 2 * W (k - 2) := by positivity
    have hden1 : 0 < c * W (k - 2) := by positivity
    simp only [Nat.sub_zero, affineA]
    refine ⟨?_, ?_, ?_⟩
    · rw [div_lt_div_iff₀ hden2 hden3]
      nlinarith
    · rw [div_lt_div_iff₀ hden3 hden1]
      nlinarith
    · rw [div_lt_div_iff₀ hden1 (by norm_num)]
      nlinarith
  | succ t ih =>
    obtain ⟨ha_lo, ha_hi1, ha_hi2⟩ := ih (by omega)
    have hW_prev : 1 ≤ W (k - 2 - t) := hW_lb (k - 2 - t) (by omega) (by omega)
    have ha_pos : 0 < affineA k W t := by
      have h1 : 0 < (c - 1) / (c ^ 2 * W (k - 2 - t)) :=
        div_pos (by linarith) (mul_pos (sq_pos_of_pos hc_pos) (by linarith))
      linarith
    have ha_lt1 : affineA k W t < 1 := by linarith
    have hidx : k - 2 - (t + 1) = k - 3 - t := by omega
    have hW_cur : 1 ≤ W (k - 3 - t) := hW_lb (k - 3 - t) (by omega) (by omega)
    have hW_pos : 0 < W (k - 3 - t) := by linarith
    have hden2 : 0 < c ^ 2 * W (k - 3 - t) := by positivity
    have hden1 : 0 < c * W (k - 3 - t) := by positivity
    rw [hidx]
    simp only [affineA]
    refine ⟨?_, ?_, ?_⟩
    · exact div_lt_div_of_pos_right (by linarith) hden2
    · rw [div_lt_div_iff₀ hden2 hden1]
      nlinarith
    · rw [div_lt_div_iff₀ hden1 (by norm_num)]
      nlinarith

/-- Level-indexed form of `affineA_bounds`: for every `2 ≤ ℓ ≤ k - 1`,
`(c - 1) / (c^2 * W (ℓ - 1)) < a_ℓ < 1 / (c * W (ℓ - 1)) < 1 / 2`. -/
theorem affineALevel_bounds {k ℓ : ℕ} (hk : 3 ≤ k) (hℓ_lo : 2 ≤ ℓ) (hℓ_hi : ℓ ≤ k - 1)
    {W : ℕ → ℝ} (hW_lb : ∀ j : ℕ, 1 ≤ j → j ≤ k - 2 → 1 ≤ W j) :
    let c : ℝ := (k : ℝ) + 1
    (c - 1) / (c ^ 2 * W (ℓ - 1)) < affineALevel k W ℓ ∧
      affineALevel k W ℓ < 1 / (c * W (ℓ - 1)) ∧
      1 / (c * W (ℓ - 1)) < 1 / 2 := by
  have h := affineA_bounds hk hW_lb (k - 1 - ℓ) (by omega)
  have hidx : k - 2 - (k - 1 - ℓ) = ℓ - 1 := by omega
  simpa [affineALevel, hidx] using h

/-- **Downward Induction Bound for `b_{k - 1 - t}`**:
For all `k ≥ 3`, `1 ≤ W j` (`1 ≤ j ≤ k - 2`), and `t ≤ k - 3`:
`0 < affineB k W t < 2 * k`. -/
theorem affineB_bounds {k : ℕ} (hk : 3 ≤ k) {W : ℕ → ℝ}
    (hW_lb : ∀ j : ℕ, 1 ≤ j → j ≤ k - 2 → 1 ≤ W j) :
    ∀ t : ℕ, t ≤ k - 3 →
      0 < affineB k W t ∧ affineB k W t < 2 * (k : ℝ) := by
  have hk_r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  set c : ℝ := (k : ℝ) + 1
  have hc4 : (4 : ℝ) ≤ c := by dsimp [c]; linarith
  intro t ht
  induction t with
  | zero =>
    have hW1 : 1 ≤ W (k - 2) := hW_lb (k - 2) (by omega) (by omega)
    have hden_k : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    have hden_c : (0 : ℝ) < c ^ 3 * W (k - 2) := by positivity
    simp only [affineB]
    constructor
    · positivity
    · have h1 : (1 : ℝ) / ((k : ℝ) - 1) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hden_k (by norm_num)]
        linarith
      have h2 : (1 : ℝ) / (c ^ 3 * W (k - 2)) ≤ 1 := by
        rw [div_le_one hden_c]
        have hc3 : 1 ≤ c ^ 3 := by nlinarith [sq_nonneg c]
        nlinarith
      linarith
  | succ t ih =>
    obtain ⟨hb_pos, hb_lt⟩ := ih (by omega)
    have hW_cur : 1 ≤ W (k - 3 - t) := hW_lb (k - 3 - t) (by omega) (by omega)
    have hden_c : (0 : ℝ) < c ^ 2 * W (k - 3 - t) := by positivity
    have hden_r_nat : 2 ≤ k - 2 - t := by omega
    have hden_r : (2 : ℝ) ≤ ((k - 2 - t : ℕ) : ℝ) := by exact_mod_cast hden_r_nat
    have hnum_nat : t + 2 ≤ k - 1 := by omega
    have hnum_r : ((t + 2 : ℕ) : ℝ) ≤ (k : ℝ) := by
      have : t + 2 ≤ k := by omega
      exact_mod_cast this
    simp only [affineB]
    constructor
    · positivity
    · have halpha : (((t + 2 : ℕ) : ℝ) / ((k - 2 - t : ℕ) : ℝ)) ≤ (k : ℝ) / 2 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        nlinarith
      have htail : affineB k W t / (c ^ 2 * W (k - 3 - t)) < (k : ℝ) := by
        rw [div_lt_iff₀ hden_c]
        nlinarith
      linarith

/-- Level-indexed form of `affineB_bounds`: for every `2 ≤ ℓ ≤ k - 1`, `0 < b_ℓ < 2 * k`. -/
theorem affineBLevel_bounds {k ℓ : ℕ} (hk : 3 ≤ k) (hℓ_lo : 2 ≤ ℓ) (_hℓ_hi : ℓ ≤ k - 1)
    {W : ℕ → ℝ} (hW_lb : ∀ j : ℕ, 1 ≤ j → j ≤ k - 2 → 1 ≤ W j) :
    0 < affineBLevel k W ℓ ∧ affineBLevel k W ℓ < 2 * (k : ℝ) :=
  affineB_bounds hk hW_lb (k - 1 - ℓ) (by omega)

/-! ### Part 2: Bottom Matching Denominator `D_bot` and Scalar `x = v_1` -/

/-- Exact bottom-matching slope `D_bot = c^2 * W_0 * (k * c^2 * M^2 - M)` at `c = k + 1`. -/
def Dbot (k : ℕ) (M : ℝ) (W : ℕ → ℝ) : ℝ :=
  let c : ℝ := (k : ℝ) + 1
  c ^ 2 * W 0 * ((k : ℝ) * c ^ 2 * M ^ 2 - M)

/-- Exact bottom coordinate `x = v_1 = (c - 1 + a_2) / (D_bot + b_2)`. -/
def bottomX (k : ℕ) (M : ℝ) (W : ℕ → ℝ) : ℝ :=
  let c : ℝ := (k : ℝ) + 1
  (c - 1 + affineALevel k W 2) / (Dbot k M W + affineBLevel k W 2)

/-- Lower bound `D_bot ≥ 2 * k * c^4 * M^2` whenever `k ≥ 3`, `M ≥ 1`, `W 0 ≥ 4`. -/
theorem Dbot_ge {k : ℕ} (hk : 3 ≤ k) {M : ℝ} (hM : 1 ≤ M) {W : ℕ → ℝ} (hW0 : 4 ≤ W 0) :
    let c : ℝ := (k : ℝ) + 1
    2 * (k : ℝ) * c ^ 4 * M ^ 2 ≤ Dbot k M W := by
  have hk_r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  set c : ℝ := (k : ℝ) + 1
  have hc4 : (4 : ℝ) ≤ c := by dsimp [c]; linarith
  have hc2 : (16 : ℝ) ≤ c ^ 2 := by nlinarith
  have hkc2 : (48 : ℝ) ≤ (k : ℝ) * c ^ 2 := by nlinarith
  have hM2 : M ≤ M ^ 2 := by nlinarith
  have hkc2M : (48 : ℝ) ≤ (k : ℝ) * c ^ 2 * M := by nlinarith
  have hinner_pos : 0 ≤ (k : ℝ) * c ^ 2 * M ^ 2 - M := by
    have : M ≤ (k : ℝ) * c ^ 2 * M ^ 2 := by nlinarith
    linarith
  have hstep1 : 4 * c ^ 2 * ((k : ℝ) * c ^ 2 * M ^ 2 - M) ≤ Dbot k M W := by
    unfold Dbot
    dsimp only
    have hc2_nn : 0 ≤ c ^ 2 := by positivity
    have hmul : 4 * c ^ 2 ≤ c ^ 2 * W 0 := by nlinarith
    exact mul_le_mul_of_nonneg_right hmul hinner_pos
  have hstep2 : 2 * (k : ℝ) * c ^ 4 * M ^ 2 ≤ 4 * c ^ 2 * ((k : ℝ) * c ^ 2 * M ^ 2 - M) := by
    have hdiff :
        4 * c ^ 2 * ((k : ℝ) * c ^ 2 * M ^ 2 - M) - 2 * (k : ℝ) * c ^ 4 * M ^ 2 =
          2 * c ^ 2 * M * ((k : ℝ) * c ^ 2 * M - 2) := by ring
    have hnn : 0 ≤ 2 * c ^ 2 * M * ((k : ℝ) * c ^ 2 * M - 2) :=
      mul_nonneg (by positivity) (by linarith)
    linarith
  linarith

/-- **Bottom Coordinate Bound**:
`0 < x < 1 / (2 * k * c^3 * M^2)` whenever `k ≥ 3`, `M ≥ 1`, `W 0 ≥ 4`, and `1 ≤ W j`. -/
theorem bottomX_bounds {k : ℕ} (hk : 3 ≤ k) {M : ℝ} (hM : 1 ≤ M) {W : ℕ → ℝ}
    (hW0 : 4 ≤ W 0) (hW_lb : ∀ j : ℕ, 1 ≤ j → j ≤ k - 2 → 1 ≤ W j) :
    let c : ℝ := (k : ℝ) + 1
    0 < bottomX k M W ∧ bottomX k M W < 1 / (2 * (k : ℝ) * c ^ 3 * M ^ 2) := by
  have hk_r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  set c : ℝ := (k : ℝ) + 1
  have hc4 : (4 : ℝ) ≤ c := by dsimp [c]; linarith
  obtain ⟨ha2_lo, ha2_hi1, ha2_hi2⟩ := affineALevel_bounds (ℓ := 2) hk (by omega) (by omega) hW_lb
  obtain ⟨hb2_pos, _⟩ := affineBLevel_bounds (ℓ := 2) hk (by omega) (by omega) hW_lb
  have hW1 : 1 ≤ W 1 := hW_lb 1 (by omega) (by omega)
  have ha2_pos : 0 < affineALevel k W 2 := by
    have : 0 < (c - 1) / (c ^ 2 * W 1) := div_pos (by linarith) (by positivity)
    linarith
  have ha2_lt1 : affineALevel k W 2 < 1 := by linarith
  have hDbot : 2 * (k : ℝ) * c ^ 4 * M ^ 2 ≤ Dbot k M W := Dbot_ge hk hM hW0
  have hDbot_pos : 0 < Dbot k M W := by
    have : 0 < 2 * (k : ℝ) * c ^ 4 * M ^ 2 := by positivity
    linarith
  have hden_pos : 0 < Dbot k M W + affineBLevel k W 2 := by linarith
  unfold bottomX
  constructor
  · exact div_pos (by linarith) hden_pos
  · have hden_r : 0 < 2 * (k : ℝ) * c ^ 3 * M ^ 2 := by positivity
    rw [div_lt_div_iff₀ hden_pos hden_r]
    have hnum_lt : c - 1 + affineALevel k W 2 < c := by linarith
    have hden_gt : 2 * (k : ℝ) * c ^ 4 * M ^ 2 < Dbot k M W + affineBLevel k W 2 := by linarith
    have hmul1 : (c - 1 + affineALevel k W 2) * (2 * (k : ℝ) * c ^ 3 * M ^ 2) <
        c * (2 * (k : ℝ) * c ^ 3 * M ^ 2) :=
      mul_lt_mul_of_pos_right hnum_lt hden_r
    have heq : c * (2 * (k : ℝ) * c ^ 3 * M ^ 2) = 2 * (k : ℝ) * c ^ 4 * M ^ 2 := by ring
    linarith

/-! ### Part 3: Full `(3k)`-Class Core Cascade System & Explicit Positive Solution -/

/-- Exact `(3k) × (3k)` core non-edge matrix `N_core` of the Paper 3 / Paper v1.3 cascade
for any `k ≥ 3`. -/
def cascadeCoreN (k : ℕ) : Matrix (Fin (3 * k)) (Fin (3 * k)) ℝ :=
  Matrix.of fun i j =>
    if (i.val = 0 ∧ (j.val = 3 * (k - 1) ∨ j.val = 3 * (k - 1) + 2)) ∨
       (i.val = 1 ∧ j.val = 2) ∨
       (i.val = 2 ∧ j.val = 0) ∨
       (i.val = 3 ∧ j.val = 5) ∨
       (i.val = 4 ∧ (j.val = 1 ∨ j.val = 5)) ∨
       (i.val = 5 ∧ (j.val = 0 ∨ j.val = 1)) ∨
       (6 ≤ i.val ∧ i.val % 3 = 0 ∧ j.val = i.val + 1) ∨
       (i.val = 7 ∧ (j.val = 3 ∨ j.val = 4)) ∨
       (10 ≤ i.val ∧ i.val % 3 = 1 ∧ (j.val = i.val - 4 ∨ j.val = i.val - 2)) ∨
       (6 ≤ i.val ∧ i.val % 3 = 2 ∧ j.val = 2)
    then 1 else 0

/-- Exact `(3k)`-class core weight vector `w_core` for parameters `(k, M, W)`. -/
def cascadeCoreW (k : ℕ) (M : ℝ) (W : ℕ → ℝ) : Fin (3 * k) → ℝ := fun i =>
  if i.val = 0 then 1
  else if i.val = 1 then M
  else if i.val = 2 then 1
  else if i.val = 3 then ((k : ℝ) * M - 1) * W 0
  else if i.val = 4 then W 0
  else if i.val = 5 then 1
  else if i.val % 3 = 0 then W (i.val / 3 - 1)
  else if i.val % 3 = 1 then 1
  else (((k - i.val / 3 : ℕ) : ℝ) / ((i.val / 3 : ℕ) : ℝ)) * W (i.val / 3 - 1)

/-- Closed-form solution vector `v : Fin (3 * k) → ℝ` of `(I + (k + 1) N_core D_w) v = 1`. -/
def cascadeSolution (k : ℕ) (M : ℝ) (W : ℕ → ℝ) : Fin (3 * k) → ℝ := fun i =>
  let c : ℝ := (k : ℝ) + 1
  let x : ℝ := bottomX k M W
  if i.val = 0 then (c - 1 + x) / c ^ 2
  else if i.val = 1 then x
  else if i.val = 2 then (1 - x) / c
  else if i.val = 3 then (1 + c ^ 2 * M) * x
  else if i.val = 4 then (1 + c * (c - 1) * M) * x
  else if i.val = 5 then (1 - (c ^ 2 * M + 1) * x) / c
  else if i.val % 3 = 0 then affineALevel k W (i.val / 3) - affineBLevel k W (i.val / 3) * x
  else if i.val % 3 = 1 then
    (1 - (affineALevel k W (i.val / 3) - affineBLevel k W (i.val / 3) * x)) / c
  else x

/-- Helper to collapse a sum over `Fin m` with a single nonzero index `j₀`. -/
private lemma sum_fin_single {m : ℕ} (f : Fin m → ℝ) (j₀ : Fin m)
    (hzero : ∀ j : Fin m, j ≠ j₀ → f j = 0) :
    ∑ j : Fin m, f j = f j₀ :=
  Finset.sum_eq_single j₀ (fun j _ hj => hzero j hj) (fun h => absurd (Finset.mem_univ j₀) h)

/-- Helper to collapse a sum over `Fin m` with two distinct nonzero indices `j₁ ≠ j₂`. -/
private lemma sum_fin_pair {m : ℕ} (f : Fin m → ℝ) (j₁ j₂ : Fin m) (hne : j₁ ≠ j₂)
    (hzero : ∀ j : Fin m, j ≠ j₁ → j ≠ j₂ → f j = 0) :
    ∑ j : Fin m, f j = f j₁ + f j₂ := by
  have hsub : ({j₁, j₂} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · exact Finset.sum_pair hne
  · intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    exact hzero j hj.1 hj.2

/-- **Exact Linear System Verification**:
For every `k ≥ 3`, `M ≥ 1`, `W 0 ≥ 4`, and `1 ≤ W j` (`1 ≤ j ≤ k - 2`), the explicit vector
`v = cascadeSolution k M W` satisfies `(I_{3k} + (k + 1) N_core D_{w_core}) v = 1_{3k}`. -/
theorem cascadeSolution_solves_core_system {k : ℕ} (hk : 3 ≤ k) {M : ℝ} (hM : 1 ≤ M)
    {W : ℕ → ℝ} (hW0 : 4 ≤ W 0) (hW_lb : ∀ j : ℕ, 1 ≤ j → j ≤ k - 2 → 1 ≤ W j) :
    ((1 : Matrix (Fin (3 * k)) (Fin (3 * k)) ℝ) +
      ((k : ℝ) + 1) • (cascadeCoreN k * Matrix.diagonal (cascadeCoreW k M W))) *ᵥ
        cascadeSolution k M W = fun _ => 1 := by
  have hk_r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  set c : ℝ := (k : ℝ) + 1
  have hc_ne : c ≠ 0 := by dsimp [c]; linarith
  set x : ℝ := bottomX k M W
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
    Matrix.mul_diagonal, smul_eq_mul, add_mul, Finset.sum_add_distrib]
  have hid : ∑ j : Fin (3 * k), (if i = j then (1 : ℝ) else 0) * cascadeSolution k M W j =
      cascadeSolution k M W i := by
    rw [sum_fin_single _ i (fun j hj => by simp [hj.symm])]
    simp
  rw [hid]
  have hfactor :
      ∑ j : Fin (3 * k), c * (cascadeCoreN k i j * cascadeCoreW k M W j) * cascadeSolution k M W j =
        c * ∑ j : Fin (3 * k), cascadeCoreN k i j * cascadeCoreW k M W j * cascadeSolution k M W j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hfactor]
  -- Case split on the row class `i.val`.
  by_cases hi0 : i.val = 0
  · -- Hub row 0: couples to `A_{k-1} = 3*(k-1)` and `P_{k-1} = 3*(k-1)+2`.
    let jA : Fin (3 * k) := ⟨3 * (k - 1), by omega⟩
    let jP : Fin (3 * k) := ⟨3 * (k - 1) + 2, by omega⟩
    have hjne : jA ≠ jP := by intro h; have := congrArg Fin.val h; dsimp [jA, jP] at this; omega
    have hsum :
        ∑ j : Fin (3 * k), cascadeCoreN k i j * cascadeCoreW k M W j * cascadeSolution k M W j =
          cascadeCoreN k i jA * cascadeCoreW k M W jA * cascadeSolution k M W jA +
          cascadeCoreN k i jP * cascadeCoreW k M W jP * cascadeSolution k M W jP := by
      refine sum_fin_pair _ jA jP hjne fun j hj1 hj2 => ?_
      have hN0 : cascadeCoreN k i j = 0 := by
        have h1 : j.val ≠ 3 * (k - 1) := fun h => hj1 (Fin.ext h)
        have h2 : j.val ≠ 3 * (k - 1) + 2 := fun h => hj2 (Fin.ext h)
        unfold cascadeCoreN; simp only [Matrix.of_apply]; rw [if_neg]; omega
      rw [hN0, zero_mul, zero_mul]
    rw [hsum]
    have hNA : cascadeCoreN k i jA = 1 := by
      unfold cascadeCoreN; simp only [Matrix.of_apply]; exact if_pos (by simp [jA, hi0])
    have hNP : cascadeCoreN k i jP = 1 := by
      unfold cascadeCoreN; simp only [Matrix.of_apply]; exact if_pos (by simp [jP, hi0])
    have hWA : cascadeCoreW k M W jA = W (k - 2) := by
      unfold cascadeCoreW; dsimp [jA]
      have hdiv : 3 * (k - 1) / 3 = k - 1 := by omega
      have hmod : 3 * (k - 1) % 3 = 0 := by omega
      have hsub : k - 1 - 1 = k - 2 := by omega
      simp [show 3 * (k - 1) ≠ 0 by omega, show 3 * (k - 1) ≠ 1 by omega,
        show 3 * (k - 1) ≠ 2 by omega, show 3 * (k - 1) ≠ 3 by omega,
        show 3 * (k - 1) ≠ 4 by omega, show 3 * (k - 1) ≠ 5 by omega, hmod, hdiv, hsub]
    have hWP : cascadeCoreW k M W jP = (1 : ℝ) / ((k : ℝ) - 1) * W (k - 2) := by
      unfold cascadeCoreW; dsimp [jP]
      have hdiv : (3 * (k - 1) + 2) / 3 = k - 1 := by omega
      have hmod : (3 * (k - 1) + 2) % 3 = 2 := by omega
      have hsub1 : k - (k - 1) = 1 := by omega
      have hsub2 : k - 1 - 1 = k - 2 := by omega
      have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      simp [show k - 1 ≠ 0 by omega,
        show 3 * (k - 1) + 2 ≠ 3 by omega,
        show 3 * (k - 1) + 2 ≠ 4 by omega, show 3 * (k - 1) + 2 ≠ 5 by omega,
        hmod, hdiv, hsub1, hsub2, hcast]
    have hv0 : cascadeSolution k M W i = (c - 1 + x) / c ^ 2 := by
      unfold cascadeSolution; simp [hi0, c, x]
    have hvA : cascadeSolution k M W jA =
        affineALevel k W (k - 1) - affineBLevel k W (k - 1) * x := by
      unfold cascadeSolution; dsimp [jA]
      have hdiv : 3 * (k - 1) / 3 = k - 1 := by omega
      have hmod : 3 * (k - 1) % 3 = 0 := by omega
      simp [show 3 * (k - 1) ≠ 0 by omega, show 3 * (k - 1) ≠ 1 by omega,
        show 3 * (k - 1) ≠ 2 by omega, show 3 * (k - 1) ≠ 3 by omega,
        show 3 * (k - 1) ≠ 4 by omega, show 3 * (k - 1) ≠ 5 by omega, hmod, hdiv, x]
    have hvP : cascadeSolution k M W jP = x := by
      unfold cascadeSolution; dsimp [jP]
      have hmod : (3 * (k - 1) + 2) % 3 = 2 := by omega
      simp [show k - 1 ≠ 0 by omega,
        show 3 * (k - 1) + 2 ≠ 3 by omega,
        show 3 * (k - 1) + 2 ≠ 4 by omega, show 3 * (k - 1) + 2 ≠ 5 by omega, hmod, x]
    have hW_ne : W (k - 2) ≠ 0 := by
      have := hW_lb (k - 2) (by omega) (by omega); linarith
    have hk1_ne : (k : ℝ) - 1 ≠ 0 := by linarith
    rw [hv0, hNA, hNP, hWA, hWP, hvA, hvP, affineALevel_top, affineBLevel_top]
    change (c - 1 + x) / c ^ 2 +
      c * (1 * W (k - 2) * ((c ^ 2 - c + 1) / (c ^ 3 * W (k - 2)) -
        (1 / ((k : ℝ) - 1) + 1 / (c ^ 3 * W (k - 2))) * x) +
        1 * (1 / ((k : ℝ) - 1) * W (k - 2)) * x) = 1
    field_simp [hc_ne, hW_ne, hk1_ne]
    ring
  · by_cases hi1 : i.val = 1
    · let j2 : Fin (3 * k) := ⟨2, by omega⟩
      have hsum :
          ∑ j : Fin (3 * k), cascadeCoreN k i j * cascadeCoreW k M W j * cascadeSolution k M W j =
            cascadeCoreN k i j2 * cascadeCoreW k M W j2 * cascadeSolution k M W j2 := by
        refine sum_fin_single _ j2 fun j hj => ?_
        have hN0 : cascadeCoreN k i j = 0 := by
          have hne : j.val ≠ 2 := fun h => hj (Fin.ext h)
          unfold cascadeCoreN; simp only [Matrix.of_apply]; rw [if_neg]; omega
        rw [hN0, zero_mul, zero_mul]
      rw [hsum]
      have hN : cascadeCoreN k i j2 = 1 := by
        unfold cascadeCoreN; simp only [Matrix.of_apply]; exact if_pos (by simp [j2, hi1])
      have hW2 : cascadeCoreW k M W j2 = 1 := by unfold cascadeCoreW; simp [j2]
      have hv1 : cascadeSolution k M W i = x := by unfold cascadeSolution; simp [hi1, x]
      have hv2 : cascadeSolution k M W j2 = (1 - x) / c := by
        unfold cascadeSolution; simp [j2, c, x]
      rw [hv1, hN, hW2, hv2]; field_simp [hc_ne]; ring
    · by_cases hi2 : i.val = 2
      · let j0 : Fin (3 * k) := ⟨0, by omega⟩
        have hsum :
            ∑ j : Fin (3 * k), cascadeCoreN k i j * cascadeCoreW k M W j * cascadeSolution k M W j =
              cascadeCoreN k i j0 * cascadeCoreW k M W j0 * cascadeSolution k M W j0 := by
          refine sum_fin_single _ j0 fun j hj => ?_
          have hN0 : cascadeCoreN k i j = 0 := by
            have hne : j.val ≠ 0 := fun h => hj (Fin.ext h)
            unfold cascadeCoreN; simp only [Matrix.of_apply]; rw [if_neg]; omega
          rw [hN0, zero_mul, zero_mul]
        rw [hsum]
        have hN : cascadeCoreN k i j0 = 1 := by
          unfold cascadeCoreN; simp only [Matrix.of_apply]; exact if_pos (by simp [j0, hi2])
        have hW0' : cascadeCoreW k M W j0 = 1 := by unfold cascadeCoreW; simp [j0]
        have hv2 : cascadeSolution k M W i = (1 - x) / c := by
          unfold cascadeSolution; simp [hi2, c, x]
        have hv0 : cascadeSolution k M W j0 = (c - 1 + x) / c ^ 2 := by
          unfold cascadeSolution; simp [j0, c, x]
        rw [hv2, hN, hW0', hv0]; field_simp [hc_ne]; ring
      · by_cases hi3 : i.val = 3
        · let j5 : Fin (3 * k) := ⟨5, by omega⟩
          have hsum :
              ∑ j : Fin (3 * k), cascadeCoreN k i j * cascadeCoreW k M W j * cascadeSolution k M W j =
                cascadeCoreN k i j5 * cascadeCoreW k M W j5 * cascadeSolution k M W j5 := by
            refine sum_fin_single _ j5 fun j hj => ?_
            have hN0 : cascadeCoreN k i j = 0 := by
              have hne : j.val ≠ 5 := fun h => hj (Fin.ext h)
              unfold cascadeCoreN; simp only [Matrix.of_apply]; rw [if_neg]; omega
            rw [hN0, zero_mul, zero_mul]
          rw [hsum]
          have hN : cascadeCoreN k i j5 = 1 := by
            unfold cascadeCoreN; simp only [Matrix.of_apply]; exact if_pos (by simp [j5, hi3])
          have hW5 : cascadeCoreW k M W j5 = 1 := by unfold cascadeCoreW; simp [j5]
          have hv3 : cascadeSolution k M W i = (1 + c ^ 2 * M) * x := by
            unfold cascadeSolution; simp [hi3, c, x]
          have hv5 : cascadeSolution k M W j5 = (1 - (c ^ 2 * M + 1) * x) / c := by
            unfold cascadeSolution; simp [j5, c, x]
          rw [hv3, hN, hW5, hv5]; field_simp [hc_ne]; ring
        · by_cases hi4 : i.val = 4
          · let j1 : Fin (3 * k) := ⟨1, by omega⟩
            let j5 : Fin (3 * k) := ⟨5, by omega⟩
            have hjne : j1 ≠ j5 := by intro h; have := congrArg Fin.val h; dsimp [j1, j5] at this; omega
            have hsum :
                ∑ j : Fin (3 * k), cascadeCoreN k i j * cascadeCoreW k M W j * cascadeSolution k M W j =
                  cascadeCoreN k i j1 * cascadeCoreW k M W j1 * cascadeSolution k M W j1 +
                  cascadeCoreN k i j5 * cascadeCoreW k M W j5 * cascadeSolution k M W j5 := by
              refine sum_fin_pair _ j1 j5 hjne fun j hj1 hj2 => ?_
              have hN0 : cascadeCoreN k i j = 0 := by
                have h1 : j.val ≠ 1 := fun h => hj1 (Fin.ext h)
                have h2 : j.val ≠ 5 := fun h => hj2 (Fin.ext h)
                unfold cascadeCoreN; simp only [Matrix.of_apply]; rw [if_neg]; omega
              rw [hN0, zero_mul, zero_mul]
            rw [hsum]
            have hN1 : cascadeCoreN k i j1 = 1 := by
              unfold cascadeCoreN; simp only [Matrix.of_apply]; exact if_pos (by simp [j1, hi4])
            have hN5 : cascadeCoreN k i j5 = 1 := by
              unfold cascadeCoreN; simp only [Matrix.of_apply]; exact if_pos (by simp [j5, hi4])
            have hW1' : cascadeCoreW k M W j1 = M := by unfold cascadeCoreW; simp [j1]
            have hW5' : cascadeCoreW k M W j5 = 1 := by unfold cascadeCoreW; simp [j5]
            have hv4 : cascadeSolution k M W i = (1 + c * (c - 1) * M) * x := by
              unfold cascadeSolution; simp [hi4, c, x]
            have hv1 : cascadeSolution k M W j1 = x := by unfold cascadeSolution; simp [j1, x]
            have hv5 : cascadeSolution k M W j5 = (1 - (c ^ 2 * M + 1) * x) / c := by
              unfold cascadeSolution; simp [j5, c, x]
            rw [hv4, hN1, hN5, hW1', hW5', hv1, hv5]; field_simp [hc_ne]; ring
          · by_cases hi5 : i.val = 5
            · let j0 : Fin (3 * k) := ⟨0, by omega⟩
              let j1 : Fin (3 * k) := ⟨1, by omega⟩
              have hjne : j0 ≠ j1 := by intro h; have := congrArg Fin.val h; dsimp [j0, j1] at this; omega
              have hsum :
                  ∑ j : Fin (3 * k), cascadeCoreN k i j * cascadeCoreW k M W j * cascadeSolution k M W j =
                    cascadeCoreN k i j0 * cascadeCoreW k M W j0 * cascadeSolution k M W j0 +
                    cascadeCoreN k i j1 * cascadeCoreW k M W j1 * cascadeSolution k M W j1 := by
                refine sum_fin_pair _ j0 j1 hjne fun j hj1 hj2 => ?_
                have hN0 : cascadeCoreN k i j = 0 := by
                  have h1 : j.val ≠ 0 := fun h => hj1 (Fin.ext h)
                  have h2 : j.val ≠ 1 := fun h => hj2 (Fin.ext h)
                  unfold cascadeCoreN; simp only [Matrix.of_apply]; rw [if_neg]; omega
                rw [hN0, zero_mul, zero_mul]
              rw [hsum]
              have hN0 : cascadeCoreN k i j0 = 1 := by
                unfold cascadeCoreN; simp only [Matrix.of_apply]; exact if_pos (by simp [j0, hi5])
              have hN1 : cascadeCoreN k i j1 = 1 := by
                unfold cascadeCoreN; simp only [Matrix.of_apply]; exact if_pos (by simp [j1, hi5])
              have hW0' : cascadeCoreW k M W j0 = 1 := by unfold cascadeCoreW; simp [j0]
              have hW1' : cascadeCoreW k M W j1 = M := by unfold cascadeCoreW; simp [j1]
              have hv5 : cascadeSolution k M W i = (1 - (c ^ 2 * M + 1) * x) / c := by
                unfold cascadeSolution; simp [hi5, c, x]
              have hv0 : cascadeSolution k M W j0 = (c - 1 + x) / c ^ 2 := by
                unfold cascadeSolution; simp [j0, c, x]
              have hv1 : cascadeSolution k M W j1 = x := by unfold cascadeSolution; simp [j1, x]
              rw [hv5, hN0, hN1, hW0', hW1', hv0, hv1]; field_simp [hc_ne]; ring
            · have hi6 : 6 ≤ i.val := by omega
              by_cases hmod0 : i.val % 3 = 0
              · -- Class `A_ℓ` (`ℓ = i.val / 3 ∈ [2, k - 1]`): couples to `B_ℓ = i.val + 1`.
                let jB : Fin (3 * k) := ⟨i.val + 1, by omega⟩
                have hsum :
                    ∑ j : Fin (3 * k), cascadeCoreN k i j * cascadeCoreW k M W j * cascadeSolution k M W j =
                      cascadeCoreN k i jB * cascadeCoreW k M W jB * cascadeSolution k M W jB := by
                  refine sum_fin_single _ jB fun j hj => ?_
                  have hN0 : cascadeCoreN k i j = 0 := by
                    have hne : j.val ≠ i.val + 1 := fun h => hj (Fin.ext h)
                    unfold cascadeCoreN; simp only [Matrix.of_apply]; rw [if_neg]; omega
                  rw [hN0, zero_mul, zero_mul]
                rw [hsum]
                have hNB : cascadeCoreN k i jB = 1 := by
                  unfold cascadeCoreN; simp only [Matrix.of_apply]; exact if_pos (by simp [jB, hi6, hmod0])
                have hWB : cascadeCoreW k M W jB = 1 := by
                  unfold cascadeCoreW; dsimp [jB]
                  have hmodB : (i.val + 1) % 3 = 1 := by omega
                  simp [hi0, show i.val + 1 ≠ 2 by omega, show i.val + 1 ≠ 3 by omega,
                    show i.val + 1 ≠ 4 by omega, show i.val + 1 ≠ 5 by omega, hmodB]
                have hvA : cascadeSolution k M W i =
                    affineALevel k W (i.val / 3) - affineBLevel k W (i.val / 3) * x := by
                  unfold cascadeSolution
                  simp [hi0, hi1, hi2, hi3, hi4, hi5, hmod0, x]
                have hvB : cascadeSolution k M W jB =
                    (1 - (affineALevel k W (i.val / 3) - affineBLevel k W (i.val / 3) * x)) / c := by
                  unfold cascadeSolution; dsimp [jB]
                  have hdivB : (i.val + 1) / 3 = i.val / 3 := by omega
                  have hmodB : (i.val + 1) % 3 = 1 := by omega
                  simp [hi0, show i.val + 1 ≠ 2 by omega, show i.val + 1 ≠ 3 by omega,
                    show i.val + 1 ≠ 4 by omega, show i.val + 1 ≠ 5 by omega, hmodB, hdivB, c, x]
                rw [hvA, hNB, hWB, hvB]; field_simp [hc_ne]; ring
              · by_cases hmod1 : i.val % 3 = 1
                · by_cases hi7 : i.val = 7
                  · -- Bottom relay `B_2` (index 7): couples to classes 3 and 4, matching `bottomX`.
                    let j3 : Fin (3 * k) := ⟨3, by omega⟩
                    let j4 : Fin (3 * k) := ⟨4, by omega⟩
                    have hjne : j3 ≠ j4 := by
                      intro h; have := congrArg Fin.val h; dsimp [j3, j4] at this; omega
                    have hsum :
                        ∑ j : Fin (3 * k), cascadeCoreN k i j * cascadeCoreW k M W j * cascadeSolution k M W j =
                          cascadeCoreN k i j3 * cascadeCoreW k M W j3 * cascadeSolution k M W j3 +
                          cascadeCoreN k i j4 * cascadeCoreW k M W j4 * cascadeSolution k M W j4 := by
                      refine sum_fin_pair _ j3 j4 hjne fun j hj1 hj2 => ?_
                      have hN0 : cascadeCoreN k i j = 0 := by
                        have h1 : j.val ≠ 3 := fun h => hj1 (Fin.ext h)
                        have h2 : j.val ≠ 4 := fun h => hj2 (Fin.ext h)
                        unfold cascadeCoreN; simp only [Matrix.of_apply]; rw [if_neg]; omega
                      rw [hN0, zero_mul, zero_mul]
                    rw [hsum]
                    have hN3 : cascadeCoreN k i j3 = 1 := by
                      unfold cascadeCoreN; simp only [Matrix.of_apply]; exact if_pos (by simp [j3, hi7])
                    have hN4 : cascadeCoreN k i j4 = 1 := by
                      unfold cascadeCoreN; simp only [Matrix.of_apply]; exact if_pos (by simp [j4, hi7])
                    have hW3 : cascadeCoreW k M W j3 = ((k : ℝ) * M - 1) * W 0 := by
                      unfold cascadeCoreW; simp [j3]
                    have hW4 : cascadeCoreW k M W j4 = W 0 := by
                      unfold cascadeCoreW; simp [j4]
                    have hvB2 : cascadeSolution k M W i =
                        (1 - (affineALevel k W 2 - affineBLevel k W 2 * x)) / c := by
                      unfold cascadeSolution
                      have hdiv7 : i.val / 3 = 2 := by omega
                      simp [hi0, hi1, hi2, hi3, hi4, hi5, hmod1, hdiv7, c, x]
                    have hv3 : cascadeSolution k M W j3 = (1 + c ^ 2 * M) * x := by
                      unfold cascadeSolution; simp [j3, c, x]
                    have hv4 : cascadeSolution k M W j4 = (1 + c * (c - 1) * M) * x := by
                      unfold cascadeSolution; simp [j4, c, x]
                    have hDbot_pos : 0 < Dbot k M W := by
                      have h1 := Dbot_ge hk hM hW0
                      have h2 : 0 < 2 * (k : ℝ) * ((k : ℝ) + 1) ^ 4 * M ^ 2 := by positivity
                      linarith
                    have hb2_pos : 0 < affineBLevel k W 2 :=
                      (affineBLevel_bounds (ℓ := 2) hk (by omega) (by omega) hW_lb).1
                    have hden_ne : Dbot k M W + affineBLevel k W 2 ≠ 0 := by linarith
                    have hx_eq : (Dbot k M W + affineBLevel k W 2) * x =
                        c - 1 + affineALevel k W 2 := by
                      dsimp [x, bottomX]
                      exact mul_div_cancel₀ _ hden_ne
                    have hDbot_expand :
                        c ^ 2 * (((k : ℝ) * M - 1) * W 0 * (1 + c ^ 2 * M) +
                          W 0 * (1 + c * (c - 1) * M)) = Dbot k M W := by
                      unfold Dbot
                      dsimp [c]
                      ring
                    rw [hvB2, hN3, hN4, hW3, hW4, hv3, hv4]
                    field_simp [hc_ne]
                    linear_combination hx_eq + x * hDbot_expand
                  · -- Higher relay `B_ℓ` (`ℓ = i.val / 3 ∈ [3, k - 1]`, `i.val ≥ 10`):
                    -- couples to `A_{ℓ-1} = i.val - 4` and `P_{ℓ-1} = i.val - 2`.
                    have hi10 : 10 ≤ i.val := by omega
                    set ℓ : ℕ := i.val / 3
                    have hℓ_lo : 3 ≤ ℓ := by omega
                    have hℓ_hi : ℓ ≤ k - 1 := by omega
                    let jA : Fin (3 * k) := ⟨i.val - 4, by omega⟩
                    let jP : Fin (3 * k) := ⟨i.val - 2, by omega⟩
                    have hjne : jA ≠ jP := by
                      intro h; have := congrArg Fin.val h; dsimp [jA, jP] at this; omega
                    have hsum :
                        ∑ j : Fin (3 * k), cascadeCoreN k i j * cascadeCoreW k M W j * cascadeSolution k M W j =
                          cascadeCoreN k i jA * cascadeCoreW k M W jA * cascadeSolution k M W jA +
                          cascadeCoreN k i jP * cascadeCoreW k M W jP * cascadeSolution k M W jP := by
                      refine sum_fin_pair _ jA jP hjne fun j hj1 hj2 => ?_
                      have hN0 : cascadeCoreN k i j = 0 := by
                        have h1 : j.val ≠ i.val - 4 := fun h => hj1 (Fin.ext h)
                        have h2 : j.val ≠ i.val - 2 := fun h => hj2 (Fin.ext h)
                        unfold cascadeCoreN; simp only [Matrix.of_apply]; rw [if_neg]; omega
                      rw [hN0, zero_mul, zero_mul]
                    rw [hsum]
                    have hNA : cascadeCoreN k i jA = 1 := by
                      unfold cascadeCoreN; simp only [Matrix.of_apply]; exact if_pos (by simp [jA, hi10, hmod1])
                    have hNP : cascadeCoreN k i jP = 1 := by
                      unfold cascadeCoreN; simp only [Matrix.of_apply]; exact if_pos (by simp [jP, hi10, hmod1])
                    have hdivA : (i.val - 4) / 3 = ℓ - 1 := by omega
                    have hmodA : (i.val - 4) % 3 = 0 := by omega
                    have hdivP : (i.val - 2) / 3 = ℓ - 1 := by omega
                    have hmodP : (i.val - 2) % 3 = 2 := by omega
                    have hWA : cascadeCoreW k M W jA = W (ℓ - 2) := by
                      unfold cascadeCoreW; dsimp [jA]
                      have hsub : ℓ - 1 - 1 = ℓ - 2 := by omega
                      simp [show i.val - 4 ≠ 0 by omega, show i.val - 4 ≠ 1 by omega,
                        show i.val - 4 ≠ 2 by omega, show i.val - 4 ≠ 3 by omega,
                        show i.val - 4 ≠ 4 by omega, show i.val - 4 ≠ 5 by omega,
                        hmodA, hdivA, hsub]
                    have hWP : cascadeCoreW k M W jP =
                        (((k - (ℓ - 1) : ℕ) : ℝ) / ((ℓ - 1 : ℕ) : ℝ)) * W (ℓ - 2) := by
                      unfold cascadeCoreW; dsimp [jP]
                      have hsub : ℓ - 1 - 1 = ℓ - 2 := by omega
                      simp [show i.val - 2 ≠ 0 by omega, show i.val - 2 ≠ 1 by omega,
                        show i.val - 2 ≠ 2 by omega, show i.val - 2 ≠ 3 by omega,
                        show i.val - 2 ≠ 4 by omega, show i.val - 2 ≠ 5 by omega,
                        hmodP, hdivP, hsub]
                    have hvB : cascadeSolution k M W i =
                        (1 - (affineALevel k W ℓ - affineBLevel k W ℓ * x)) / c := by
                      unfold cascadeSolution
                      simp [hi0, hi1, hi2, hi3, hi4, hi5, hmod1, ℓ, c, x]
                    have hvA : cascadeSolution k M W jA =
                        affineALevel k W (ℓ - 1) - affineBLevel k W (ℓ - 1) * x := by
                      unfold cascadeSolution; dsimp [jA]
                      simp [show i.val - 4 ≠ 0 by omega, show i.val - 4 ≠ 1 by omega,
                        show i.val - 4 ≠ 2 by omega, show i.val - 4 ≠ 3 by omega,
                        show i.val - 4 ≠ 4 by omega, show i.val - 4 ≠ 5 by omega,
                        hmodA, hdivA, x]
                    have hvP : cascadeSolution k M W jP = x := by
                      unfold cascadeSolution; dsimp [jP]
                      simp [show i.val - 2 ≠ 0 by omega, show i.val - 2 ≠ 1 by omega,
                        show i.val - 2 ≠ 2 by omega, show i.val - 2 ≠ 3 by omega,
                        show i.val - 2 ≠ 4 by omega, show i.val - 2 ≠ 5 by omega,
                        hmodP, x]
                    have hW_ne : W (ℓ - 2) ≠ 0 := by
                      have := hW_lb (ℓ - 2) (by omega) (by omega); linarith
                    have hℓ1_ne : ((ℓ - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
                    rw [hvB, hNA, hNP, hWA, hWP, hvA, hvP,
                        affineALevel_step hℓ_lo hℓ_hi, affineBLevel_step hℓ_lo hℓ_hi]
                    change (1 - (affineALevel k W ℓ - affineBLevel k W ℓ * x)) / c +
                      c * (1 * W (ℓ - 2) *
                        ((c - 1 + affineALevel k W ℓ) / (c ^ 2 * W (ℓ - 2)) -
                          (((k - (ℓ - 1) : ℕ) : ℝ) / ((ℓ - 1 : ℕ) : ℝ) +
                            affineBLevel k W ℓ / (c ^ 2 * W (ℓ - 2))) * x) +
                        1 * ((((k - (ℓ - 1) : ℕ) : ℝ) / ((ℓ - 1 : ℕ) : ℝ)) * W (ℓ - 2)) * x) = 1
                    field_simp [hc_ne, hW_ne, hℓ1_ne]
                    ring
                · -- Class `P_ℓ` (`i.val ≥ 6`, `i.val % 3 = 2`): couples to class 2.
                  have hmod2 : i.val % 3 = 2 := by omega
                  let j2 : Fin (3 * k) := ⟨2, by omega⟩
                  have hsum :
                      ∑ j : Fin (3 * k), cascadeCoreN k i j * cascadeCoreW k M W j * cascadeSolution k M W j =
                        cascadeCoreN k i j2 * cascadeCoreW k M W j2 * cascadeSolution k M W j2 := by
                    refine sum_fin_single _ j2 fun j hj => ?_
                    have hN0 : cascadeCoreN k i j = 0 := by
                      have hne : j.val ≠ 2 := fun h => hj (Fin.ext h)
                      unfold cascadeCoreN; simp only [Matrix.of_apply]; rw [if_neg]; omega
                    rw [hN0, zero_mul, zero_mul]
                  rw [hsum]
                  have hN : cascadeCoreN k i j2 = 1 := by
                    unfold cascadeCoreN; simp only [Matrix.of_apply]; exact if_pos (by simp [j2, hi6, hmod2])
                  have hW2 : cascadeCoreW k M W j2 = 1 := by unfold cascadeCoreW; simp [j2]
                  have hvP : cascadeSolution k M W i = x := by
                    unfold cascadeSolution
                    simp [hi0, hi1, hi2, hi3, hi4, hi5, hmod0, hmod1, x]
                  have hv2 : cascadeSolution k M W j2 = (1 - x) / c := by
                    unfold cascadeSolution; simp [j2, c, x]
                  rw [hvP, hN, hW2, hv2]; field_simp [hc_ne]; ring

/-! ### Part 4: Full Strict Positivity of All `3k` Core Coordinates & Clone Coordinate -/

/-- **Section 3 Main Theorem (Strict Positivity of All `3k` Core Coordinates and Clone Margin)**:
For every integer `k ≥ 3`, `M ≥ 1`, and level weights `W : ℕ → ℝ` satisfying:
- `4 ≤ W 0`,
- `1 ≤ W j ≤ k * (k + 1) * M^2` for all `1 ≤ j ≤ k - 2`,
the exact solution `v = cascadeSolution k M W` of `(I_{3k} + (k + 1) N_core D_w) v = 1_{3k}`
satisfies:
1. `0 < v i` for every `i : Fin (3 * k)`, and
2. `0 < 1 - (k + 1) * v 0` (the clone-class positivity condition `v_K > 0`). -/
theorem cascadeSolution_strictly_positive {k : ℕ} (hk : 3 ≤ k) {M : ℝ} (hM : 1 ≤ M)
    {W : ℕ → ℝ} (hW0 : 4 ≤ W 0)
    (hW_lb : ∀ j : ℕ, 1 ≤ j → j ≤ k - 2 → 1 ≤ W j)
    (hW_ub : ∀ j : ℕ, 1 ≤ j → j ≤ k - 2 → W j ≤ (k : ℝ) * ((k : ℝ) + 1) * M ^ 2) :
    (∀ i : Fin (3 * k), 0 < cascadeSolution k M W i) ∧
      0 < 1 - ((k : ℝ) + 1) * cascadeSolution k M W ⟨0, by omega⟩ := by
  have hk_r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  set c : ℝ := (k : ℝ) + 1
  have hc4 : (4 : ℝ) ≤ c := by dsimp [c]; linarith
  set x : ℝ := bottomX k M W
  obtain ⟨hx_pos, hx_lt⟩ := bottomX_bounds hk hM hW0 hW_lb
  have hc2M_lt1 : (c ^ 2 * M + 1) * x < 1 := by
    have h1 : c ^ 2 * M + 1 ≤ 2 * c ^ 2 * M := by nlinarith
    have h2 : (c ^ 2 * M + 1) * x ≤ (2 * c ^ 2 * M) * x :=
      mul_le_mul_of_nonneg_right h1 (le_of_lt hx_pos)
    have h3 : (2 * c ^ 2 * M) * x < (2 * c ^ 2 * M) * (1 / (2 * (k : ℝ) * c ^ 3 * M ^ 2)) :=
      mul_lt_mul_of_pos_left hx_lt (by positivity)
    have h4 : (2 * c ^ 2 * M) * (1 / (2 * (k : ℝ) * c ^ 3 * M ^ 2)) =
        1 / ((k : ℝ) * c * M) := by
      have hk_ne : (k : ℝ) ≠ 0 := by linarith
      have hc_ne : c ≠ 0 := by linarith
      have hM_ne : M ≠ 0 := by linarith
      field_simp [hk_ne, hc_ne, hM_ne]
    have h5 : (1 : ℝ) / ((k : ℝ) * c * M) < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith
    linarith
  have hx_lt1 : x < 1 := by
    have hnn : 0 ≤ c ^ 2 * M * x := by positivity
    linarith
  have hcore : ∀ i : Fin (3 * k), 0 < cascadeSolution k M W i := by
    intro i
    by_cases hi0 : i.val = 0
    · unfold cascadeSolution; simp only [hi0, ↓reduceIte]; exact div_pos (by linarith) (by positivity)
    · by_cases hi1 : i.val = 1
      · unfold cascadeSolution; simp only [hi1, ↓reduceIte]; exact hx_pos
      · by_cases hi2 : i.val = 2
        · unfold cascadeSolution; simp only [hi2, ↓reduceIte]
          exact div_pos (by linarith) (by positivity)
        · by_cases hi3 : i.val = 3
          · unfold cascadeSolution; simp only [hi3, ↓reduceIte]
            exact mul_pos (by nlinarith) hx_pos
          · by_cases hi4 : i.val = 4
            · unfold cascadeSolution; simp only [hi4, ↓reduceIte]
              have hfac : 0 < 1 + c * (c - 1) * M := by
                have : 0 ≤ c * (c - 1) * M := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
                linarith
              exact mul_pos hfac hx_pos
            · by_cases hi5 : i.val = 5
              · unfold cascadeSolution; simp only [hi5, ↓reduceIte]
                exact div_pos (by linarith) (by positivity)
              · set ℓ : ℕ := i.val / 3
                have hℓ_lo : 2 ≤ ℓ := by omega
                have hℓ_hi : ℓ ≤ k - 1 := by omega
                obtain ⟨ha_lo, ha_hi1, ha_hi2⟩ := affineALevel_bounds hk hℓ_lo hℓ_hi hW_lb
                obtain ⟨hb_pos, hb_lt⟩ := affineBLevel_bounds hk hℓ_lo hℓ_hi hW_lb
                have hW_cur_lb : 1 ≤ W (ℓ - 1) := hW_lb (ℓ - 1) (by omega) (by omega)
                have hW_cur_ub : W (ℓ - 1) ≤ (k : ℝ) * c * M ^ 2 := hW_ub (ℓ - 1) (by omega) (by omega)
                have hbx_lt_a : affineBLevel k W ℓ * x < affineALevel k W ℓ := by
                  have h1 : affineBLevel k W ℓ * x < (2 * (k : ℝ)) * (1 / (2 * (k : ℝ) * c ^ 3 * M ^ 2)) := by
                    calc affineBLevel k W ℓ * x
                        < (2 * (k : ℝ)) * x := mul_lt_mul_of_pos_right hb_lt hx_pos
                      _ < (2 * (k : ℝ)) * (1 / (2 * (k : ℝ) * c ^ 3 * M ^ 2)) :=
                          mul_lt_mul_of_pos_left hx_lt (by positivity)
                  have h2 : (2 * (k : ℝ)) * (1 / (2 * (k : ℝ) * c ^ 3 * M ^ 2)) =
                      1 / (c ^ 3 * M ^ 2) := by
                    have hk_ne : (k : ℝ) ≠ 0 := by linarith
                    have hc_ne : c ≠ 0 := by linarith
                    have hM_ne : M ≠ 0 := by linarith
                    field_simp [hk_ne, hc_ne, hM_ne]
                  have h3 : (1 : ℝ) / (c ^ 3 * M ^ 2) ≤ (c - 1) / (c ^ 2 * W (ℓ - 1)) := by
                    rw [div_le_div_iff₀ (by positivity) (by positivity)]
                    have hcm1 : c - 1 = (k : ℝ) := by dsimp [c]; ring
                    rw [hcm1]
                    have hscale : c ^ 2 * W (ℓ - 1) ≤ c ^ 2 * ((k : ℝ) * c * M ^ 2) :=
                      mul_le_mul_of_nonneg_left hW_cur_ub (by positivity)
                    linarith
                  linarith
                by_cases hmod0 : i.val % 3 = 0
                · unfold cascadeSolution
                  simp only [hi0, hi1, hi2, hi3, hi4, hi5, hmod0, ↓reduceIte]
                  change 0 < affineALevel k W ℓ - affineBLevel k W ℓ * x
                  linarith
                · by_cases hmod1 : i.val % 3 = 1
                  · unfold cascadeSolution
                    simp only [hi0, hi1, hi2, hi3, hi4, hi5, hmod1, ↓reduceIte]
                    change 0 < (1 - (affineALevel k W ℓ - affineBLevel k W ℓ * x)) / c
                    have hbx_pos : 0 < affineBLevel k W ℓ * x := mul_pos hb_pos hx_pos
                    have hva_lt : affineALevel k W ℓ - affineBLevel k W ℓ * x < 1 / 2 := by linarith
                    exact div_pos (by linarith) (by positivity)
                  · unfold cascadeSolution
                    simp only [hi0, hi1, hi2, hi3, hi4, hi5, hmod0, hmod1, ↓reduceIte]
                    exact hx_pos
  refine ⟨hcore, ?_⟩
  have hv0 : cascadeSolution k M W ⟨0, by omega⟩ = (c - 1 + x) / c ^ 2 := by
    unfold cascadeSolution; simp [c, x]
  rw [hv0]
  have hmargin : 1 - c * ((c - 1 + x) / c ^ 2) = (1 - x) / c := by
    have hc_ne : c ≠ 0 := by linarith
    field_simp [hc_ne]; ring
  change 0 < 1 - c * ((c - 1 + x) / c ^ 2)
  rw [hmargin]
  exact div_pos (by linarith) (by positivity)

end

end CTLN
