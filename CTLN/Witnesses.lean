import CTLN.Witness.W1_n6_q1166
import CTLN.Witness.W2_n8_plastic_q132
import CTLN.Witness.W3_k2_n32_q200
import CTLN.Witness.W4_k2_n107_q260
import CTLN.Witness.W5_k3_q450
import CTLN.Witness.W6_k4_q650

/-!
# Stage 1 Summary: Certified Exact Rational CTLN Counterexamples (`W1`–`W6`)

This module aggregates the six formally verified **finite** non-clique CTLN counterexamples
from `witnesses_exact.json`:
- `W1_n6_q1166`: `n = 6`, `q = 583/500 = 1.166` (includes Lean-certified global `IsNondegenerate` across all `2^6 - 1 = 63` subsets)
- `W2_n8_plastic_q132`: `n = 8`, `q = 33/25 = 1.32` (includes Lean-certified global `IsNondegenerate` across all `2^8 - 1 = 255` subsets)
- `W3_k2_n32_q200`: `n = 32`, `q = 2` (`FullSupportNondegenerate` in Lean; all `2^32 - 1` subsets verified in exact rational Python via 2,495 count tuples)
- `W4_k2_n107_q260`: `n = 107`, `q = 13/5 = 2.60` (`FullSupportNondegenerate` in Lean; all `2^107 - 1` subsets verified in exact rational Python via 9,695 count tuples)
- `W5_k3_q450`: `n = 100,339` (10 quotient classes), `q = 9/2 = 4.50` (`FullSupportNondegenerate` in Lean)
- `W6_k4_q650`: `n = 10,069,305` (13 quotient classes), `q = 13/2 = 6.50` (`FullSupportNondegenerate` in Lean)

**Scope note**: This theorem certifies global `IsNondegenerate` (and thus the concrete lower bounds
`q*(6) ≥ 583/500` and `q*(8) ≥ 33/25`) directly in Lean 4 for `W1` and `W2`. For `W3`–`W6`, the Lean
clauses certify non-cliqueness, legal parameters, exact `q`, full-support positivity, positive-stability,
and `FullSupportNondegenerate` (omitting global `IsNondegenerate` in Lean; see Remark 4.1 of the paper
and `README.md` for the exact rational Python count-tuple checks for `W3`–`W4` and the Lemma 2.1 +
openness bridge for `W5`–`W6`). The general asymptotic divergence theorem (`lim_{n → ∞} q*(n) = +∞`,
Theorem 1.1) is a separate Stage 2 formalization target and is NOT claimed here.
-/

namespace CTLN

/-- All six concrete finite CTLN counterexamples (`W1`–`W6`) hold simultaneously. -/
theorem all_six_witnesses_certified :
    (∃ N : Matrix (Fin 6) (Fin 6) ℚ,
      IsNonEdgeMatrix N ∧ LegalParams Witness.W1_n6_q1166.ε Witness.W1_n6_q1166.δ ∧
      inhibitionRatio Witness.W1_n6_q1166.ε Witness.W1_n6_q1166.δ = 583 / 500 ∧
      FullSupportPositive (ctlnMatrix N Witness.W1_n6_q1166.ε Witness.W1_n6_q1166.δ) ∧
      PositiveStable (ctlnMatrix N Witness.W1_n6_q1166.ε Witness.W1_n6_q1166.δ) ∧
      FullSupportNondegenerate (ctlnMatrix N Witness.W1_n6_q1166.ε Witness.W1_n6_q1166.δ) ∧
      IsNondegenerate (ctlnMatrix N Witness.W1_n6_q1166.ε Witness.W1_n6_q1166.δ)) ∧
    (∃ N : Matrix (Fin 8) (Fin 8) ℚ,
      IsNonEdgeMatrix N ∧ LegalParams Witness.W2_n8_plastic_q132.ε Witness.W2_n8_plastic_q132.δ ∧
      inhibitionRatio Witness.W2_n8_plastic_q132.ε Witness.W2_n8_plastic_q132.δ = 33 / 25 ∧
      FullSupportPositive (ctlnMatrix N Witness.W2_n8_plastic_q132.ε Witness.W2_n8_plastic_q132.δ) ∧
      PositiveStable (ctlnMatrix N Witness.W2_n8_plastic_q132.ε Witness.W2_n8_plastic_q132.δ) ∧
      FullSupportNondegenerate (ctlnMatrix N Witness.W2_n8_plastic_q132.ε Witness.W2_n8_plastic_q132.δ) ∧
      IsNondegenerate (ctlnMatrix N Witness.W2_n8_plastic_q132.ε Witness.W2_n8_plastic_q132.δ)) ∧
    (∃ N : Matrix (Fin 32) (Fin 32) ℚ,
      IsNonEdgeMatrix N ∧ LegalParams Witness.W3_k2_n32_q200.ε Witness.W3_k2_n32_q200.δ ∧
      inhibitionRatio Witness.W3_k2_n32_q200.ε Witness.W3_k2_n32_q200.δ = 2 ∧
      FullSupportPositive (ctlnMatrix N Witness.W3_k2_n32_q200.ε Witness.W3_k2_n32_q200.δ) ∧
      PositiveStable (ctlnMatrix N Witness.W3_k2_n32_q200.ε Witness.W3_k2_n32_q200.δ) ∧
      FullSupportNondegenerate (ctlnMatrix N Witness.W3_k2_n32_q200.ε Witness.W3_k2_n32_q200.δ)) ∧
    (∃ N : Matrix (Fin 107) (Fin 107) ℚ,
      IsNonEdgeMatrix N ∧ LegalParams Witness.W4_k2_n107_q260.ε Witness.W4_k2_n107_q260.δ ∧
      inhibitionRatio Witness.W4_k2_n107_q260.ε Witness.W4_k2_n107_q260.δ = 13 / 5 ∧
      FullSupportPositive (ctlnMatrix N Witness.W4_k2_n107_q260.ε Witness.W4_k2_n107_q260.δ) ∧
      PositiveStable (ctlnMatrix N Witness.W4_k2_n107_q260.ε Witness.W4_k2_n107_q260.δ) ∧
      FullSupportNondegenerate (ctlnMatrix N Witness.W4_k2_n107_q260.ε Witness.W4_k2_n107_q260.δ)) ∧
    (∃ N : Matrix (Fin 100339) (Fin 100339) ℚ,
      IsNonEdgeMatrix N ∧ LegalParams Witness.W5_k3_q450.ε Witness.W5_k3_q450.δ ∧
      inhibitionRatio Witness.W5_k3_q450.ε Witness.W5_k3_q450.δ = 9 / 2 ∧
      FullSupportPositive (ctlnMatrix N Witness.W5_k3_q450.ε Witness.W5_k3_q450.δ) ∧
      PositiveStable (ctlnMatrix N Witness.W5_k3_q450.ε Witness.W5_k3_q450.δ) ∧
      FullSupportNondegenerate (ctlnMatrix N Witness.W5_k3_q450.ε Witness.W5_k3_q450.δ)) ∧
    (∃ N : Matrix (Fin 10069305) (Fin 10069305) ℚ,
      IsNonEdgeMatrix N ∧ LegalParams Witness.W6_k4_q650.ε Witness.W6_k4_q650.δ ∧
      inhibitionRatio Witness.W6_k4_q650.ε Witness.W6_k4_q650.δ = 13 / 2 ∧
      FullSupportPositive (ctlnMatrix N Witness.W6_k4_q650.ε Witness.W6_k4_q650.δ) ∧
      PositiveStable (ctlnMatrix N Witness.W6_k4_q650.ε Witness.W6_k4_q650.δ) ∧
      FullSupportNondegenerate (ctlnMatrix N Witness.W6_k4_q650.ε Witness.W6_k4_q650.δ)) := by
  have hq1 : Witness.W1_n6_q1166.q = 583 / 500 := by norm_num [Witness.W1_n6_q1166.q, mkRat]
  have hq2 : Witness.W2_n8_plastic_q132.q = 33 / 25 := by
    norm_num [Witness.W2_n8_plastic_q132.q, mkRat]
  have hq4 : Witness.W4_k2_n107_q260.q = 13 / 5 := by norm_num [Witness.W4_k2_n107_q260.q, mkRat]
  have hq5 : Witness.W5_k3_q450.q = 9 / 2 := by norm_num [Witness.W5_k3_q450.q, mkRat]
  have hq6 : Witness.W6_k4_q650.q = 13 / 2 := by norm_num [Witness.W6_k4_q650.q, mkRat]
  refine ⟨?_, ?_, Witness.W3_k2_n32_q200.exists_counterexample, ?_, ?_, ?_⟩
  · simpa [hq1] using Witness.W1_n6_q1166.exists_counterexample
  · simpa [hq2] using Witness.W2_n8_plastic_q132.exists_counterexample
  · simpa [hq4] using Witness.W4_k2_n107_q260.exists_counterexample
  · simpa [hq5] using Witness.W5_k3_q450.exists_counterexample
  · simpa [hq6] using Witness.W6_k4_q650.exists_counterexample

end CTLN
