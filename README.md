# `ctln-unbounded-thresholds`

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24619310.svg)](https://doi.org/10.5281/zenodo.24619310)

Lean 4 (`v4.33.1` + Mathlib `v4.33.1`) formal verification companion repository for:

> **Weida Liu**, *Unbounded Parameter Thresholds for Non-Clique Stable Fixed Points in Combinatorial Threshold-Linear Networks* (**v1.3, November 2026**) — LaTeX source: [`paper/Unbounded_CTLN_Thresholds_Weida_Liu_v1.3.tex`](paper/Unbounded_CTLN_Thresholds_Weida_Liu_v1.3.tex) | Compiled PDF: [`paper/Unbounded_CTLN_Thresholds_Weida_Liu_v1.3.pdf`](paper/Unbounded_CTLN_Thresholds_Weida_Liu_v1.3.pdf) | Zenodo Version DOI: [`10.5281/zenodo.24619310`](https://doi.org/10.5281/zenodo.24619310) (Concept DOI: [`10.5281/zenodo.24619309`](https://doi.org/10.5281/zenodo.24619309), Record: <https://zenodo.org/records/24619310>).

---

## Strict Formalization Scope Separation

This repository strictly separates **Stage 1** (machine-checked in Lean 4 with 0 errors, 0 warnings, 0 `sorry`, 0 `native_decide`, and standard axioms only) from **Stage 2** (not yet formalized in Lean 4). **Stage 1 does not constitute a Lean 4 formalization of Theorem 1.1.**

### Stage 1 — Formally Verified in Lean 4 (0 errors, 0 warnings, 0 `sorry`, standard axioms only)

1. **Core CTLN Definitions & Lyapunov Stability (`CTLN/Defs.lean`, 652 lines)**
   - Non-edge matrices (`IsNonEdgeMatrix`), legal parameter range (`LegalParams`, `legalParams_iff_ratio_gt_one`), CTLN matrix $I_n - W$ (`ctlnMatrix`), full-support positive fixed points (`FullSupportPositive`), local & global nondegeneracy (`FullSupportNondegenerate`, `IsNondegenerate`).
   - Complex positive-stability (`PositiveStable`, `positiveStable_charpoly_roots`, `positiveStable_det_ne_zero`, `positiveStable_unique_fixedPoint`).
   - **Exact Rational `LDLᵀ` Lyapunov Positive-Stability Theorem** (`positiveStable_of_lyapunov_ldlt`) and verified kernel checkers (`positiveStable_of_checkLyapunovCert`, `certifiedInverse_spec`).

2. **Paper Lemma 2.2: Weighted Clique Blow-Up Reduction (`CTLN/Quotient.lean`, 1,039 lines)**
   - Exact characteristic polynomial factorization (`blowup_charpoly_rat`, `blowup_charpoly_complex`):
     $$\chi_{I_n - W}(X) = (X - \varepsilon)^{n-m}\chi_{M_{\mathrm{quot}}}(X).$$
   - Exact $(n-m)$-dimensional transverse eigenspace with eigenvalue $+\varepsilon$ (`ctlnMatrix_blowup_transverse`, `transverse_finrank`).
   - Exact spectral & positivity lifting (`blowup_eigenvalue_dichotomy`, `blowup_positiveStable_iff`, `blowup_fullSupportPositive_iff`, `blowup_fixedPoint_clusterConstant`).
   - Exact count-tuple global nondegeneracy reduction (`blowup_isNondegenerate_of_check`).

3. **Six Certified Finite Counterexamples (`CTLN/Witness/W1..W6.lean`, `CTLN/Witnesses.lean`)**

| Witness | Classes $m$ | Neurons $n$ | Exact $q$ | Exact $\varepsilon$ | Lean 4 Certified Properties | Nondegeneracy Verification Scope |
| :--- | ---: | ---: | :--- | :--- | :--- | :--- |
| `W1_n6_q1166` | 6 | 6 | `583/500` (`1.166`) | `1/10000` | Non-clique, legal params, full-support positive, positive-stable, `FullSupportNondegenerate`, **global `IsNondegenerate`** | **Lean 4 exhaustive global `IsNondegenerate`** across all $2^6 - 1 = 63$ subsets $\implies$ directly certifies $q^*(6) \ge 583/500$. |
| `W2_n8_plastic_q132` | 6 | 8 | `33/25` (`1.32`) | `1/1000` | Non-clique, legal params, full-support positive, positive-stable, `FullSupportNondegenerate`, **global `IsNondegenerate`** | **Lean 4 exhaustive global `IsNondegenerate`** across all $2^8 - 1 = 255$ subsets (127 count tuples) $\implies$ directly certifies $q^*(8) \ge 33/25$. |
| `W3_k2_n32_q200` | 7 | 32 | `2` | `1/10000` | Non-clique, legal params, full-support positive, positive-stable, `FullSupportNondegenerate` | Lean 4 `FullSupportNondegenerate` + exact rational Python (`scripts/check_nondegeneracy.py`) exhaustive count-tuple global verification across all **2,495** nonempty count tuples (covering all $2^{32}-1$ subsets, 0 degeneracies). |
| `W4_k2_n107_q260` | 7 | 107 | `13/5` (`2.60`) | `1/10000` | Non-clique, legal params, full-support positive, positive-stable, `FullSupportNondegenerate` | Lean 4 `FullSupportNondegenerate` + exact rational Python (`scripts/check_nondegeneracy.py`) exhaustive count-tuple global verification across all **9,695** nonempty count tuples (covering all $2^{107}-1$ subsets, 0 degeneracies). |
| `W5_k3_q450` | 10 | 100,339 | `9/2` (`4.50`) | `1/10^7` | Non-clique, legal params, full-support positive, positive-stable, `FullSupportNondegenerate` | Lean 4 `FullSupportNondegenerate` + exact rational Python full-cluster verification across all **$2^{10}-1 = 1{,}023$** full-cluster subsets (not equivalent to exhaustive cross-cluster global nondegeneracy; the corresponding lower bound on $q^*(100{,}339)$ follows from paper **Lemma 2.1** and openness, which bridge is not yet formalized in Lean 4). |
| `W6_k4_q650` | 13 | 10,069,305 | `13/2` (`6.50`) | `1/10^9` | Non-clique, legal params, full-support positive, positive-stable, `FullSupportNondegenerate` | Lean 4 `FullSupportNondegenerate` + exact rational Python full-cluster verification across all **$2^{13}-1 = 8{,}191$** full-cluster subsets (not equivalent to exhaustive cross-cluster global nondegeneracy; the corresponding lower bound on $q^*(10{,}069{,}305)$ follows from paper **Lemma 2.1** and openness, which bridge is not yet formalized in Lean 4). |

---

### Stage 2 — Pending Future Formalization Target (NOT yet formalized in Lean 4)

- **Theorem 1.1** ($\lim_{n\to\infty} q^*(n) = +\infty$), comprising:
  - **Lemma 2.1** (Fixed-$q$ Nondegeneracy at $\varepsilon_* = 1 + q$),
  - **Lemma 2.3** (Zero-Column Clone Rank-One Subtraction, scaled characteristic polynomial convergence $\lambda_j(\varepsilon) = \varepsilon \mu_j(K) + o(\varepsilon)$),
  - **Proposition 3.1** (based on $P_k(\lambda) = E_k(\lambda) + \frac{1}{2k} E_k'(\lambda)$, explicit root intervals, and closed-form square-root imaginary-part bound $\lvert\operatorname{Re}(z) + \frac{1}{2k}\rvert \le \frac{7(k-1)}{k^2} R^{-1/2}$),
  - **Proposition 3.2** (Quadratic $M$-amplification positivity).

---

## Reproducible Verification & Axiom Audit

The complete `#print axioms` audit log for all 33 core theorems (confirming exclusive dependence on `[propext, Classical.choice, Quot.sound]`) is archived in [`docs/AXIOM_AUDIT.txt`](docs/AXIOM_AUDIT.txt).

```bash
# 1. Zero-dependency exact rational Python verification
python3 data/verify_all_witnesses.py
python3 scripts/check_nondegeneracy.py
python3 scripts/audit_stage2_prop31.py

# 2. (Optional) Regenerate exact rational Lyapunov LDL^T Lean certificates
python3 scripts/generate_lyapunov_certs.py

# 3. Build Lean 4 project (0 errors, 0 warnings, 0 sorry)
lake exe cache get
lake build

# 4. Reproduce the axiom audit
lake env lean scripts/check_axioms.lean
```
