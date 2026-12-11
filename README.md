# `ctln-unbounded-thresholds`

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24619309.svg)](https://doi.org/10.5281/zenodo.24619309)

Lean 4 (`v4.33.1` + Mathlib `v4.33.1`) formal verification companion repository for two papers by **Weida Liu**:

1. **Paper 2 (Tag `v1.0.2` baseline, Stage 1)**: *Unbounded Parameter Thresholds for Non-Clique Stable Fixed Points in Combinatorial Threshold-Linear Networks*, [`arXiv:2612.00072 [math.CO]`](https://arxiv.org/abs/2612.00072) (November 2026) — LaTeX source: [`paper/Unbounded_CTLN_Thresholds_Weida_Liu_v1.3.tex`](paper/Unbounded_CTLN_Thresholds_Weida_Liu_v1.3.tex) | Compiled PDF: [`paper/Unbounded_CTLN_Thresholds_Weida_Liu_v1.3.pdf`](paper/Unbounded_CTLN_Thresholds_Weida_Liu_v1.3.pdf) | Zenodo Concept DOI: [`10.5281/zenodo.24619309`](https://doi.org/10.5281/zenodo.24619309).
2. **Paper 3 (Release `v2.0.0`, incorporating branch `paper3-superlog` commit `f4855de`, Stage 2)**: *Super-Logarithmic Parameter Thresholds for Non-Clique Stable Fixed Points in Combinatorial Threshold-Linear Networks* (**v1.3, December 2026**) — LaTeX source: [`paper/Superlogarithmic_CTLN_Thresholds_Weida_Liu_v1.3.tex`](paper/Superlogarithmic_CTLN_Thresholds_Weida_Liu_v1.3.tex) | Compiled PDF: [`paper/Superlogarithmic_CTLN_Thresholds_Weida_Liu_v1.3.pdf`](paper/Superlogarithmic_CTLN_Thresholds_Weida_Liu_v1.3.pdf) | Zenodo Version DOI (`v2.0.0`): [`10.5281/zenodo.25080817`](https://doi.org/10.5281/zenodo.25080817) (Concept DOI: [`10.5281/zenodo.24619309`](https://doi.org/10.5281/zenodo.24619309)).

---

## Strict Formalization Scope Separation

This repository strictly separates what is **machine-verified in Lean 4** (3,406 build jobs, 0 errors, 0 warnings, 0 `sorry`, 0 `native_decide`, and standard axioms `[propext, Classical.choice, Quot.sound]` only) from what remains **analytic prose / future end-to-end formalization**. Neither Stage 1 nor Stage 2 claims an end-to-end single-theorem Lean 4 formalization of the full asymptotic main theorems (Paper 2 Theorem 1.1 or Paper 3 Theorem 1.1).

### Stage 1 (Tag `v1.0.2` Baseline) — Core Definitions, Quotient Reduction & Witnesses $W_1$–$W_6$

1. **Core CTLN Definitions & Lyapunov Stability (`CTLN/Defs.lean`, 652 lines)**
   - Non-edge matrices (`IsNonEdgeMatrix`), legal parameter range (`LegalParams`, `legalParams_iff_ratio_gt_one`), CTLN matrix $I_n - W$ (`ctlnMatrix`), full-support positive fixed points (`FullSupportPositive`), local & global nondegeneracy (`FullSupportNondegenerate`, `IsNondegenerate`).
   - Complex positive-stability (`PositiveStable`, `positiveStable_charpoly_roots`, `positiveStable_det_ne_zero`, `positiveStable_unique_fixedPoint`).
   - **Exact Rational `LDLᵀ` Lyapunov Positive-Stability Theorem** (`positiveStable_of_lyapunov_ldlt`) and verified kernel checkers (`positiveStable_of_checkLyapunovCert`, `certifiedInverse_spec`).

2. **Weighted Clique Blow-Up Reduction (`CTLN/Quotient.lean`, 1,039 lines; Paper 2 Lemma 2.2)**
   - Exact characteristic polynomial factorization (`blowup_charpoly_rat`, `blowup_charpoly_complex`):
     $$\chi_{I_n - W}(X) = (X - \varepsilon)^{n-m}\chi_{M_{\mathrm{quot}}}(X).$$
   - Exact $(n-m)$-dimensional transverse eigenspace with eigenvalue $+\varepsilon$ (`ctlnMatrix_blowup_transverse`, `transverse_finrank`).
   - Exact spectral & positivity lifting (`blowup_eigenvalue_dichotomy`, `blowup_positiveStable_iff`, `blowup_fullSupportPositive_iff`, `blowup_fixedPoint_clusterConstant`).
   - Exact count-tuple global nondegeneracy reduction (`blowup_isNondegenerate_of_check`).

### Stage 2 / Paper 3 (Release `v2.0.0` / `paper3-superlog` `f4855de`) — Global Nondegeneracy ($W_1$–$W_8$) & Four General Core Modules

1. **Fixed-$q$ Global Nondegeneracy & Openness Bridge (`CTLN/Nondegeneracy.lean`, `CTLN/OpennessBridge.lean`)**
   - Formalizes Paper 2 Lemma 2.1 (`fixed_q_nondegenerate_finite_exceptions`, `exists_eps_nondegenerate_in_Ioo`) via polynomial algebra over $\mathbb{Q}$ at the test point $\varepsilon_* = 1 + q$.
   - Formalizes fixed-$P$ Lyapunov perturbation openness (`positiveStable_of_lyapunov_perturbation`, `exists_globally_nondegenerate_blowup_of_lyapunov`), upgrading all six Paper 2 witnesses (`all_six_witnesses_globally_nondegenerate`) plus two compact arithmetic-spectrum witnesses (`W7`, `W8`) to Lean-certified global `IsNondegenerate` counterexamples.

2. **All Eight Lean 4 Globally Nondegenerate Counterexamples (`CTLN/Witness/W1..W8.lean`, `CTLN/Witnesses.lean`)**

| Witness | Classes $m$ | Neurons $n$ | Exact $q$ | Seed $\varepsilon$ | Lean 4 Global Nondegeneracy Certification |
| :--- | ---: | ---: | :--- | :--- | :--- |
| `W1_n6_q1166` | 6 | 6 | `583/500` (`1.166`) | `1/10000` | Direct fixed-$\varepsilon$ exhaustive enumeration ($63$ subsets) |
| `W2_n8_plastic_q132` | 6 | 8 | `33/25` (`1.320`) | `1/1000` | Direct fixed-$\varepsilon$ exhaustive enumeration ($255$ subsets) |
| `W3_k2_n32_q200` | 7 | 32 | `2` | `1/10000` | `OpennessBridge` ($\exists\,\varepsilon > 0$ at exact fixed $q$) |
| `W4_k2_n107_q260` | 7 | 107 | `13/5` (`2.600`) | `1/10000` | `OpennessBridge` ($\exists\,\varepsilon > 0$ at exact fixed $q$) |
| `W5_k3_q450` | 10 | 100,339 | `9/2` (`4.500`) | `1/10^7` | `OpennessBridge` ($\exists\,\varepsilon > 0$ at exact fixed $q$) |
| `W6_k4_q650` | 13 | 10,069,305 | `13/2` (`6.500`) | `1/10^9` | `OpennessBridge` ($\exists\,\varepsilon > 0$ at exact fixed $q$) |
| `W7_k3_n407_q400` | 10 | 407 | `4` | `1/10^6` | `OpennessBridge` ($\exists\,\varepsilon > 0$ at exact fixed $q$) |
| `W8_k4_n5886_q600` | 13 | 5,886 | `6` | `1/10^7` | `OpennessBridge` ($\exists\,\varepsilon > 0$ at exact fixed $q$) |

3. **Four General Algebraic & Analytic Core Modules for Paper 3**

| Lean 4 Module | Key Audited Theorems (`namespace CTLN`) | Paper 3 Statement |
| :--- | :--- | :--- |
| `CTLN/IVTBracketing.lean` | `logCothHalf_riemann_sum_le`, `wilkinsonCond_le_subexp`, `ivt_tight_root_bracketing`, `perturbed_poly_eq_prod_roots`, `perturbed_freq_hasUniformSpacing` | Lemma 3.3 (general $k, u, h$; elementary rational majorant $< 5/2$) |
| `CTLN/RealPartSpectral.lean` | `real_part_sum_le`, `cascadeFactorPoly_hurwitz`, `cascadeFactorPoly_root_real_part_bound`, `cascadeFactorPoly_vertical_line_lower_bound` | Lemma 3.4 (general $k \ge 3$, $\tilde{\Delta} \ge 2$) |
| `CTLN/ShermanMorrison.lean` | `smMatrix_inv_eq`, `shermanMorrison_exact_cancellation`, `reducedCloneMatrix_charpoly_eq`, `det_sub_effectivePerturbedMatrix` | Lemma 3.7(1) (arbitrary field $\mathbb{F}$ and finite index set) |
| `CTLN/AffinePositivity.lean` | `affineALevel_bounds`, `affineBLevel_bounds`, `bottomX_bounds`, `cascadeSolution_solves_core_system`, `cascadeSolution_strictly_positive` | Proposition 4.1 (general $k \ge 3$, $W_0 \ge 4$, $1 \le W_j \le k(k+1)M^2$) |

### Remaining Follow-Up Formalization Targets (NOT yet formalized in Lean 4)

- End-to-end single-theorem formalization of Paper 2 Theorem 1.1 ($\lim_{n\to\infty} q^*(n) = +\infty$) and Paper 3 Theorem 1.1 ($q^*(n) = \Omega((\log n)^2)$), including the specific sub-exponential rounding instantiation (Paper 3 Lemmas 3.1–3.2), the Voronoi vertical-line ratio bound (Lemma 3.5), and the split-ladder resolvent / homotopy non-crossing steps (Lemmas 3.6–3.7(2)–(3)).

---

## Reproducible Verification & Axiom Audit

The complete `#print axioms` audit log for all **58** audited core theorems (33 Stage 1 + 25 Stage 2 / Paper 3, confirming exclusive dependence on `[propext, Classical.choice, Quot.sound]`) is archived in [`docs/AXIOM_AUDIT.txt`](docs/AXIOM_AUDIT.txt) and automatically verified on push by [`.github/workflows/lean-ci.yml`](.github/workflows/lean-ci.yml).

```bash
# 1. Zero-dependency exact rational Python verification (Stage 1 baseline)
python3 data/verify_all_witnesses.py
python3 scripts/check_nondegeneracy.py
python3 scripts/audit_stage2_prop31.py

# 2. (Optional) Regenerate exact rational Lyapunov LDL^T Lean certificates
python3 scripts/generate_lyapunov_certs.py

# 3. Build Lean 4 project (3,406 jobs, 0 errors, 0 warnings, 0 sorry)
lake exe cache get
lake build

# 4. Reproduce the full 58-theorem axiom audit
lake env lean scripts/check_axioms.lean
```
