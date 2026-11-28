"""
Independent Exact-Rational Verification Script for:
"Unbounded Parameter Thresholds for Non-Clique Stable Fixed Points in
Combinatorial Threshold-Linear Networks" (Weida Liu, 2026)

Uses ONLY Python standard library (`fractions.Fraction`) — zero floating-point arithmetic.
Verifies for each witness (weighted quotient blow-up (N, w) and rational parameters (eps, q)):
  1. Non-clique condition (N is nonzero with zero diagonal)
  2. Legal CTLN parameter range: eps > 0, delta > 0, eps < delta / (delta + 1)
  3. Exact positivity of the unique quotient fixed point y* > 0 (M_quot * y* = 1)
  4. Exact Routh-Hurwitz positive-stability of M_quot (every eigenvalue has Re > 0),
     which together with the (n - m) exact transverse eigenvalues equal to +eps > 0
     proves linear stability and non-singularity of I_n - W for the full n-neuron CTLN.
"""

from fractions import Fraction
import json
import math

def solve_exact(A, b):
    n = len(b)
    M = [[Fraction(A[i][j]) for j in range(n)] + [Fraction(b[i])] for i in range(n)]
    for col in range(n):
        piv = next((r for r in range(col, n) if M[r][col] != 0), None)
        if piv is None:
            return None
        M[col], M[piv] = M[piv], M[col]
        div = M[col][col]
        M[col] = [x / div for x in M[col]]
        for r in range(n):
            if r != col and M[r][col] != 0:
                fac = M[r][col]
                M[r] = [M[r][j] - fac * M[col][j] for j in range(n + 1)]
    return [M[i][n] for i in range(n)]

def matmul_exact(A, B):
    n = len(A)
    return [[sum(A[i][p] * B[p][j] for p in range(n)) for j in range(n)] for i in range(n)]

def charpoly_neg_exact(M):
    """Exact coefficients of det(s*I + M) = s^m + c_1 s^{m-1} + ... + c_m."""
    m = len(M)
    A = [[-M[i][j] for j in range(m)] for i in range(m)]
    coeffs = [Fraction(1)]
    for k in range(1, m + 1):
        if k == 1:
            Mk = [[Fraction(1 if i == j else 0) for j in range(m)] for i in range(m)]
        else:
            AM = matmul_exact(A, Mk)
            ck_1 = coeffs[-1]
            Mk = [[AM[i][j] + (ck_1 if i == j else Fraction(0)) for j in range(m)] for i in range(m)]
        tr = sum(sum(A[i][p] * Mk[p][i] for p in range(m)) for i in range(m))
        coeffs.append(-tr / k)
    return coeffs

def routh_exact(coeffs):
    """Exact Routh-Hurwitz check: returns (ok, first_column)."""
    if any(c <= 0 for c in coeffs):
        return False, coeffs
    m = len(coeffs) - 1
    row0 = coeffs[0::2]
    row1 = coeffs[1::2]
    while len(row1) < len(row0):
        row1.append(Fraction(0))
    first_col = [row0[0], row1[0]]
    prev2, prev1 = row0, row1
    for _ in range(2, m + 1):
        if prev1[0] <= 0:
            return False, first_col
        new_row = [
            (prev1[0] * prev2[j + 1] - prev2[0] * prev1[j + 1]) / prev1[0]
            for j in range(len(prev2) - 1)
        ]
        new_row.append(Fraction(0))
        first_col.append(new_row[0])
        if new_row[0] <= 0:
            return False, first_col
        prev2, prev1 = prev1, new_row
    return True, first_col

def verify_witness(name, N, w, q_frac, eps_frac):
    m = len(N)
    n_total = sum(w)
    # 1. Check loopless & non-clique
    assert all(N[i][i] == 0 for i in range(m)), "Diagonal must be 0"
    assert any(N[i][j] == 1 for i in range(m) for j in range(m)), "Must be non-clique"
    # 2. Check legal range
    delta = q_frac * eps_frac / (1 - eps_frac)
    legal = (eps_frac > 0) and (delta > 0) and (eps_frac < delta / (delta + 1))
    assert legal, f"{name}: parameters not in legal range!"
    # 3. Build exact m x m quotient matrix M_quot
    M_quot = [
        [
            (eps_frac if i == j else Fraction(0))
            + (1 - eps_frac) * w[j]
            + (delta + eps_frac) * N[i][j] * w[j]
            for j in range(m)
        ]
        for i in range(m)
    ]
    # 4. Solve M_quot * y = 1
    y = solve_exact(M_quot, [Fraction(1)] * m)
    assert y is not None and all(val > 0 for val in y), f"{name}: positivity failed!"
    # 5. Exact Routh-Hurwitz stability
    coeffs = charpoly_neg_exact(M_quot)
    ok_r, first_col = routh_exact(coeffs)
    assert ok_r, f"{name}: Routh-Hurwitz stability failed!"
    print(f"[PASS] {name}")
    print(f"       classes m={m}, total neurons n={n_total}, q={q_frac} ({float(q_frac):.4f}), eps={eps_frac}, delta={delta}")
    print(f"       min(y*) = {float(min(y)):.6e} > 0, det(M_quot) = {float(coeffs[-1]):.6e} > 0, all {m+1} Routh pivots > 0")
    return {
        "name": name,
        "classes_m": m,
        "total_neurons_n": n_total,
        "q": str(q_frac),
        "q_float": float(q_frac),
        "eps": str(eps_frac),
        "delta": str(delta),
        "weights": w,
        "N": N,
        "y_star": [str(val) for val in y],
        "routh_pivots_positive": True,
    }

def build_tower_witness(k, R, M_amp, K_clone):
    L = 1
    for j in range(1, k):
        L = L * j // math.gcd(L, j)
    W0 = L
    m_core = 3 * k
    N = [[0] * (m_core + 1) for _ in range(m_core + 1)]
    w = [1] * (m_core + 1)
    w[1] = M_amp
    w[3] = (k * M_amp - 1) * W0
    w[4] = W0
    N[1][2] = 1; N[2][0] = 1
    N[3][5] = 1
    N[4][1] = 1; N[4][5] = 1
    N[5][0] = 1; N[5][1] = 1
    prev_P, prev_A = 3, 4
    for lvl in range(2, k):
        a, b, p = 3 * lvl, 3 * lvl + 1, 3 * lvl + 2
        W_cur = (M_amp * W0) * (R ** (lvl - 1))
        w[a] = W_cur
        w[b] = 1
        w[p] = (W_cur * (k - lvl)) // lvl
        N[a][b] = 1
        N[b][prev_P] = 1
        N[b][prev_A] = 1
        N[p][2] = 1
        prev_P, prev_A = p, a
    N[0][prev_A] = 1
    N[0][prev_P] = 1
    # Clone class
    w[m_core] = K_clone
    N[m_core][0] = 1
    return N, w

if __name__ == "__main__":
    results = []
    # Witness 1: n=6 (beats Geneson's 29/25 = 1.16)
    N6 = [
        [0, 1, 1, 0, 0, 0],
        [0, 0, 0, 1, 1, 0],
        [0, 1, 0, 0, 1, 0],
        [0, 0, 1, 0, 0, 0],
        [1, 1, 0, 1, 0, 0],
        [0, 0, 1, 0, 0, 0],
    ]
    results.append(verify_witness("W1_n6_q1166", N6, [1]*6, Fraction(583, 500), Fraction(1, 10000)))

    # Witness 2: n=8 Plastic-number family (q = 33/25 = 1.32)
    results.append(verify_witness("W2_n8_plastic_q132", N6, [1, 1, 1, 1, 1, 3], Fraction(33, 25), Fraction(1, 1000)))

    # Witness 3: k=2 (7 classes, n=32, q = 2.0)
    N7 = [
        [0, 0, 0, 1, 0, 0, 0],
        [1, 0, 1, 0, 1, 0, 0],
        [0, 0, 0, 1, 0, 0, 0],
        [0, 1, 0, 0, 0, 0, 0],
        [1, 0, 0, 0, 0, 1, 0],
        [1, 1, 0, 0, 0, 0, 0],
        [0, 1, 0, 0, 0, 0, 0],
    ]
    results.append(verify_witness("W3_k2_n32_q200", N7, [1, 1, 1, 1, 2, 1, 25], Fraction(2, 1), Fraction(1, 10000)))

    # Witness 4: k=2 (7 classes, n=107, q = 13/5 = 2.6)
    results.append(verify_witness("W4_k2_n107_q260", N7, [1, 1, 1, 1, 2, 1, 100], Fraction(13, 5), Fraction(1, 10000)))

    # Witness 5: k=3 (10 classes, q = 9/2 = 4.5)
    N10, w10 = build_tower_witness(k=3, R=20, M_amp=5, K_clone=100000)
    results.append(verify_witness("W5_k3_q450", N10, w10, Fraction(9, 2), Fraction(1, 10**7)))

    # Witness 6: k=4 (13 classes, q = 13/2 = 6.5)
    N13, w13 = build_tower_witness(k=4, R=20, M_amp=20, K_clone=10**7)
    results.append(verify_witness("W6_k4_q650", N13, w13, Fraction(13, 2), Fraction(1, 10**9)))

    print(f"\nALL {len(results)} WITNESSES PASSED 100% EXACT RATIONAL VERIFICATION!")
