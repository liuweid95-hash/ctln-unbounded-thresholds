"""
Generate exact rational Lyapunov LDL^T certificates for all 6 CTLN witnesses
and emit standalone Lean 4 modules under CTLN/Witness/.

Uses ONLY Python standard library (`fractions`, `decimal`, `json`, `pathlib`).
"""

from decimal import Decimal, getcontext
from fractions import Fraction
import json
from pathlib import Path

getcontext().prec = 120

ROOT = Path(__file__).resolve().parent.parent
DATA_PATH = ROOT / "data" / "witnesses_exact.json"
OUT_DIR = ROOT / "CTLN" / "Witness"


def build_M_quot_frac(w_obj):
    m = w_obj["classes_m"]
    eps = Fraction(w_obj["eps"])
    delta = Fraction(w_obj["delta"])
    w = w_obj["weights"]
    N = w_obj["N"]
    return [
        [
            (eps if i == j else Fraction(0))
            + (1 - eps) * w[j]
            + (delta + eps) * N[i][j] * w[j]
            for j in range(m)
        ]
        for i in range(m)
    ]


def frac_to_dec(fr: Fraction) -> Decimal:
    return Decimal(fr.numerator) / Decimal(fr.denominator)


def solve_linear_dec(A, b):
    n = len(b)
    M = [A[i][:] + [b[i]] for i in range(n)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(M[r][col]))
        M[col], M[piv] = M[piv], M[col]
        div = M[col][col]
        if div == 0:
            raise ValueError("Singular Lyapunov linear system")
        M[col] = [x / div for x in M[col]]
        for r in range(n):
            if r != col and M[r][col] != 0:
                fac = M[r][col]
                M[r] = [M[r][j] - fac * M[col][j] for j in range(n + 1)]
    return [M[i][n] for i in range(n)]


def solve_lyapunov_dec(M_dec, R_dec):
    """Solve P M + M^T P = R for symmetric P in high-precision Decimal."""
    m = len(M_dec)
    idx = {}
    pairs = []
    for i in range(m):
        for j in range(i, m):
            idx[(i, j)] = len(pairs)
            idx[(j, i)] = len(pairs)
            pairs.append((i, j))
    nvar = len(pairs)
    A = [[Decimal(0)] * nvar for _ in range(nvar)]
    b = [Decimal(0)] * nvar
    for eq_idx, (i, j) in enumerate(pairs):
        b[eq_idx] = R_dec[i][j]
        for k in range(m):
            A[eq_idx][idx[(i, k)]] += M_dec[k][j]
            A[eq_idx][idx[(k, j)]] += M_dec[k][i]
    sol = solve_linear_dec(A, b)
    P = [[Decimal(0)] * m for _ in range(m)]
    for (i, j), val in zip(pairs, sol):
        P[i][j] = val
        P[j][i] = val
    return P


def ldlt_frac(A):
    """Exact rational LDL^T factorization of symmetric matrix A."""
    m = len(A)
    L = [[Fraction(1 if i == j else 0) for j in range(m)] for i in range(m)]
    d = [Fraction(0)] * m
    for j in range(m):
        s = A[j][j] - sum(L[j][k] * L[j][k] * d[k] for k in range(j))
        if s <= 0:
            return False, None, None
        d[j] = s
        for i in range(j + 1, m):
            t = A[i][j] - sum(L[i][k] * L[j][k] * d[k] for k in range(j))
            L[i][j] = t / d[j]
    return True, L, d


def round_dec_sig(x: Decimal, sig_digits: int) -> Fraction:
    if x == 0:
        return Fraction(0)
    s = f"{x:.{sig_digits}e}"
    mant_str, exp_str = s.split("e")
    exp = int(exp_str)
    neg = mant_str.startswith("-")
    if neg:
        mant_str = mant_str[1:]
    parts = mant_str.split(".")
    if len(parts) == 2:
        digits = parts[0] + parts[1]
        exp -= len(parts[1])
    else:
        digits = parts[0]
    num = int(digits)
    if neg:
        num = -num
    if exp >= 0:
        return Fraction(num * (10 ** exp), 1)
    return Fraction(num, 10 ** (-exp))


def matmul_frac(A, B):
    m = len(A)
    return [
        [sum(A[i][k] * B[k][j] for k in range(m)) for j in range(m)]
        for i in range(m)
    ]


def verify_exact_cert(M_f, y_f, P_f, Lp_f, dp_f, Lq_f, dq_f):
    m = len(M_f)
    # 1. Fixed point check
    assert all(val > 0 for val in y_f)
    for i in range(m):
        assert sum(M_f[i][j] * y_f[j] for j in range(m)) == 1
    # 2. P symmetric + exact LDL^T
    assert all(d > 0 for d in dp_f)
    for i in range(m):
        assert Lp_f[i][i] == 1
        for j in range(m):
            assert P_f[i][j] == P_f[j][i]
            if i < j:
                assert Lp_f[i][j] == 0
            rec = sum(Lp_f[i][k] * dp_f[k] * Lp_f[j][k] for k in range(min(i, j) + 1))
            assert P_f[i][j] == rec
    # 3. Q = P M + M^T P exact LDL^T
    assert all(d > 0 for d in dq_f)
    for i in range(m):
        assert Lq_f[i][i] == 1
        for j in range(m):
            if i < j:
                assert Lq_f[i][j] == 0
            qij = sum(P_f[i][k] * M_f[k][j] + M_f[k][i] * P_f[k][j] for k in range(m))
            rec = sum(Lq_f[i][k] * dq_f[k] * Lq_f[j][k] for k in range(min(i, j) + 1))
            assert qij == rec


def fmt_rat(fr: Fraction) -> str:
    if fr.denominator == 1:
        return f"({fr.numerator} : ℚ)" if fr.numerator < 0 else str(fr.numerator)
    return f"mkRat ({fr.numerator}) {fr.denominator}" if fr.numerator < 0 else f"mkRat {fr.numerator} {fr.denominator}"


def emit_lower_tri_fn(fn_name: str, L, m: int) -> str:
    lines = [f"def {fn_name} : Matrix (Fin {m}) (Fin {m}) ℚ := Matrix.of fun i j =>"]
    lines.append("  match i.val, j.val with")
    for i in range(1, m):
        for j in range(i):
            if L[i][j] != 0:
                lines.append(f"  | {i}, {j} => {fmt_rat(L[i][j])}")
    lines.append("  | a, b => if a == b then 1 else 0")
    return "\n".join(lines)


def emit_symm_matrix_fn(base_name: str, P, m: int) -> str:
    lines = [f"private def {base_name}Lower : ℕ → ℕ → ℚ"]
    for i in range(m):
        for j in range(i + 1):
            if P[i][j] != 0:
                lines.append(f"  | {i}, {j} => {fmt_rat(P[i][j])}")
    lines.append("  | _, _ => 0")
    lines.append("")
    lines.append(f"def {base_name} : Matrix (Fin {m}) (Fin {m}) ℚ := Matrix.of fun i j =>")
    lines.append(f"  if j.val ≤ i.val then {base_name}Lower i.val j.val else {base_name}Lower j.val i.val")
    return "\n".join(lines)


def emit_vec_fn(fn_name: str, vec, m: int) -> str:
    lines = [f"def {fn_name} : Fin {m} → ℚ"]
    for i, val in enumerate(vec):
        lines.append(f"  | ⟨{i}, _⟩ => {fmt_rat(val)}")
    return "\n".join(lines)


def emit_nat_vec_fn(fn_name: str, vec, m: int) -> str:
    lines = [f"def {fn_name} : Fin {m} → ℕ"]
    for i, val in enumerate(vec):
        lines.append(f"  | ⟨{i}, _⟩ => {val}")
    return "\n".join(lines)


def emit_nonedge_matrix(N, m: int) -> str:
    lines = [f"def N₀ : Matrix (Fin {m}) (Fin {m}) ℚ := Matrix.of fun i j =>"]
    lines.append("  match i.val, j.val with")
    for i in range(m):
        for j in range(m):
            if N[i][j] == 1:
                lines.append(f"  | {i}, {j} => 1")
    lines.append("  | _, _ => 0")
    return "\n".join(lines)


def emit_witness_lean(w_obj, P_f, Lp_f, dp_f, Lq_f, dq_f, sig: int) -> str:
    name = w_obj["name"]
    m = w_obj["classes_m"]
    n_total = w_obj["total_neurons_n"]
    eps = Fraction(w_obj["eps"])
    delta = Fraction(w_obj["delta"])
    q = Fraction(w_obj["q"])
    w = w_obj["weights"]
    N = w_obj["N"]
    y_star = [Fraction(s) for s in w_obj["y_star"]]

    prove_global_nondegen = name in {"W1_n6_q1166", "W2_n8_plastic_q132"}
    global_nondegen_block = []
    if prove_global_nondegen:
        global_nondegen_block = [
            f"/-- Full global CTLN nondegeneracy across all `2^{n_total} - 1` nonempty subsets",
            f"verified via the exact count-tuple reduction (`blowup_isNondegenerate_of_check`). -/",
            "theorem global_nondegenerate :",
            "    IsNondegenerate (ctlnMatrix (blowupNonEdge N₀ (blowupClass w)) ε δ) :=",
            "  blowup_isNondegenerate_of_check N₀ (blowupClass w) w ε δ",
            "    (ne_of_gt legal_params.1) (blowupClass_card w) (by decide +kernel)",
            "",
        ]

    parts = [
        "import CTLN.Quotient",
        "",
        "/-!",
        f"# Certified Exact CTLN Witness `{name}`",
        "",
        f"- Quotient classes: `m = {m}`",
        f"- Total neurons: `n = {n_total}`",
        f"- Inhibition ratio: `q = {q}` (`{float(q):.4f}`)",
        f"- Legal parameters: `ε = {eps}`, `δ = {delta}`",
        f"- Lyapunov matrix `P` rounded to `{sig}` significant digits with exact rational `LDLᵀ`",
        "  certificates for both `P` and `Q = P * M_quot + M_quotᵀ * P`.",
        f"- Nondegeneracy in Lean 4: {'Full global `IsNondegenerate` (all 2^' + str(n_total) + ' - 1 subsets) + `FullSupportNondegenerate`' if prove_global_nondegen else '`FullSupportNondegenerate` (plus exact-rational count-tuple / cluster-subset checks in `scripts/check_nondegeneracy.py`)'}.",
        "-/",
        "",
        f"namespace CTLN.Witness.{name}",
        "",
        "open CTLN Matrix",
        "",
        f"abbrev m : ℕ := {m}",
        f"abbrev n : ℕ := {n_total}",
        "",
        f"def ε : ℚ := {fmt_rat(eps)}",
        f"def δ : ℚ := {fmt_rat(delta)}",
        f"def q : ℚ := {fmt_rat(q)}",
        "",
        emit_nat_vec_fn("w", w, m),
        "",
        emit_nonedge_matrix(N, m),
        "",
        emit_vec_fn("yStar", y_star, m),
        "",
        emit_symm_matrix_fn("P", P_f, m),
        "",
        emit_lower_tri_fn("LP", Lp_f, m),
        "",
        emit_vec_fn("dP", dp_f, m),
        "",
        emit_lower_tri_fn("LQ", Lq_f, m),
        "",
        emit_vec_fn("dQ", dq_f, m),
        "",
        "theorem blowupSize_eq : blowupSize w = n := by decide",
        "",
        "theorem weights_pos : ∀ c : Fin m, 0 < w c := by decide",
        "",
        "theorem inhibitionRatio_eq : inhibitionRatio ε δ = q := by",
        "  norm_num [inhibitionRatio, ε, δ, q, mkRat]",
        "",
        "theorem legal_params : LegalParams ε δ := by",
        "  norm_num [LegalParams, ε, δ, mkRat]",
        "",
        "theorem nonEdge_N₀ : IsNonEdgeMatrix N₀ :=",
        "  isNonEdgeMatrix_of_checkNonEdge (by decide)",
        "",
        "theorem quotient_positive : FullSupportPositive (quotientMatrix N₀ w ε δ) := by",
        "  rw [quotientMatrix_eq_fast]",
        "  exact fullSupportPositive_of_check (y := yStar) (by decide +kernel)",
        "",
        "theorem quotient_positiveStable : PositiveStable (quotientMatrix N₀ w ε δ) := by",
        "  rw [quotientMatrix_eq_fast]",
        "  exact positiveStable_of_checkLyapunovCert _ P LP LQ dP dQ (by decide +kernel)",
        "",
        *global_nondegen_block,
        f"/-- Certified full `{n_total}`-neuron non-clique CTLN blow-up witness `{name}` at `q = {q}`. -/",
        "theorem certified_blowup :",
        "    let N_full := blowupNonEdge N₀ (blowupClass w)",
        "    let M_full := ctlnMatrix N_full ε δ",
        "    blowupSize w = n ∧",
        "    inhibitionRatio ε δ = q ∧",
        "    IsNonEdgeMatrix N_full ∧",
        "    LegalParams ε δ ∧",
        "    FullSupportPositive M_full ∧",
        "    PositiveStable M_full ∧",
        "    FullSupportNondegenerate M_full" + (" ∧\n    IsNondegenerate M_full" if prove_global_nondegen else "") + " := by",
        "  have h := blowup_witness_of_quotient N₀ w ε δ weights_pos nonEdge_N₀ legal_params",
        "    quotient_positive quotient_positiveStable",
        "  rcases h with ⟨hN, hleg, hpos, hstab, _⟩",
        "  have hfs := fullSupportNondegenerate_of_pos_stable hpos hstab",
        "  exact ⟨blowupSize_eq, inhibitionRatio_eq, hN, hleg, hpos, hstab, hfs" + (", global_nondegenerate" if prove_global_nondegen else "") + "⟩",
        "",
        f"/-- Headline existential theorem on literal `Fin {n_total}` for witness `{name}` (`q = {q}`). -/",
        "theorem exists_counterexample :",
        "    ∃ N : Matrix (Fin n) (Fin n) ℚ,",
        "      IsNonEdgeMatrix N ∧",
        "      LegalParams ε δ ∧",
        "      inhibitionRatio ε δ = q ∧",
        "      FullSupportPositive (ctlnMatrix N ε δ) ∧",
        "      PositiveStable (ctlnMatrix N ε δ) ∧",
        "      FullSupportNondegenerate (ctlnMatrix N ε δ)" + (" ∧\n      IsNondegenerate (ctlnMatrix N ε δ)" if prove_global_nondegen else "") + " := by",
        "  have h := certified_blowup",
        ("  rcases h with ⟨hsize, hq, hN, hleg, hpos, hstab, hfs, hnd⟩" if prove_global_nondegen else "  rcases h with ⟨hsize, hq, hN, hleg, hpos, hstab, hfs⟩"),
        "  have hcast : ∀ (k : ℕ) (hk : blowupSize w = k),",
        "      ∃ N : Matrix (Fin k) (Fin k) ℚ,",
        "        IsNonEdgeMatrix N ∧",
        "        LegalParams ε δ ∧",
        "        inhibitionRatio ε δ = q ∧",
        "        FullSupportPositive (ctlnMatrix N ε δ) ∧",
        "        PositiveStable (ctlnMatrix N ε δ) ∧",
        "        FullSupportNondegenerate (ctlnMatrix N ε δ)" + (" ∧\n        IsNondegenerate (ctlnMatrix N ε δ)" if prove_global_nondegen else "") + " := by",
        "    intro k hk",
        "    subst hk",
        "    exact ⟨blowupNonEdge N₀ (blowupClass w), hN, hleg, hq, hpos, hstab, hfs" + (", hnd" if prove_global_nondegen else "") + "⟩",
        "  exact hcast n hsize",
        "",
        f"end CTLN.Witness.{name}",
        "",
    ]
    return "\n".join(parts)


def main():
    with open(DATA_PATH) as f:
        witnesses = json.load(f)["witnesses"]

    OUT_DIR.mkdir(parents=True, exist_ok=True)
    summary = []

    for w_obj in witnesses:
        name = w_obj["name"]
        m = w_obj["classes_m"]
        w = w_obj["weights"]
        eps = Fraction(w_obj["eps"])
        M_f = build_M_quot_frac(w_obj)
        y_f = [Fraction(s) for s in w_obj["y_star"]]
        M_d = [[frac_to_dec(x) for x in row] for row in M_f]
        R_d = [
            [
                (Decimal(w[i]) if i == j else Decimal(0)) * frac_to_dec(eps)
                + Decimal(w[i]) * Decimal(w[j])
                for j in range(m)
            ]
            for i in range(m)
        ]
        P_d = solve_lyapunov_dec(M_d, R_d)

        found = None
        for sig in range(2, 30):
            P_f = [[round_dec_sig(P_d[i][j], sig) for j in range(m)] for i in range(m)]
            for i in range(m):
                for j in range(i + 1, m):
                    P_f[j][i] = P_f[i][j]
            ok_p, Lp_f, dp_f = ldlt_frac(P_f)
            if not ok_p:
                continue
            PM = matmul_frac(P_f, M_f)
            Q_f = [[PM[i][j] + PM[j][i] for j in range(m)] for i in range(m)]
            ok_q, Lq_f, dq_f = ldlt_frac(Q_f)
            if ok_q:
                found = (sig, P_f, Lp_f, dp_f, Lq_f, dq_f)
                break

        if found is None:
            raise RuntimeError(f"Failed to find rational Lyapunov LDLT certificate for {name}")

        sig, P_f, Lp_f, dp_f, Lq_f, dq_f = found
        verify_exact_cert(M_f, y_f, P_f, Lp_f, dp_f, Lq_f, dq_f)

        lean_code = emit_witness_lean(w_obj, P_f, Lp_f, dp_f, Lq_f, dq_f, sig)
        out_path = OUT_DIR / f"{name}.lean"
        out_path.write_text(lean_code)

        max_dq_digits = max(
            max(len(str(x.numerator)), len(str(x.denominator))) for x in dq_f
        )
        summary.append((name, m, w_obj["total_neurons_n"], w_obj["q"], sig, max_dq_digits, len(lean_code.splitlines())))
        print(f"[GENERATED] {out_path.name} (m={m}, n={w_obj['total_neurons_n']}, q={w_obj['q']}, sig={sig}, max_dQ_digits={max_dq_digits}, lines={len(lean_code.splitlines())})")

    print(f"\nSuccessfully generated and verified all {len(summary)} Lean 4 witness modules!")


if __name__ == "__main__":
    main()
