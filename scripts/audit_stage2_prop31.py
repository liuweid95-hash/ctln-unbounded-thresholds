"""
Independent exact-rational audit of v1.1 Stage 2 Proposition 3.1:
  1. Verifies det(lambda I_{3k} - M_eff) = lambda^k * P_k(lambda) with constant term
     k * M * prod_{t=0}^{k-2} W_t and W_0 = R * lcm(1, ..., k-1) across k=2,3,4,5.
  2. Verifies Routh-Hurwitz positive-stability of I_6 + (1+q) M_eff for k=2, M=1, q=2.8
     as R increases.
"""

from fractions import Fraction
import math
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "data"))
from verify_all_witnesses import charpoly_neg_exact, routh_exact


def matmul_exact(A, B):
    n = len(A)
    return [[sum(A[i][p] * B[p][j] for p in range(n)) for j in range(n)] for i in range(n)]


def charpoly_exact(M):
    n = len(M)
    coeffs = [Fraction(1)]
    for k in range(1, n + 1):
        if k == 1:
            Mk = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
        else:
            MM = matmul_exact(M, Mk)
            ck_1 = coeffs[-1]
            Mk = [[MM[i][j] + (ck_1 if i == j else Fraction(0)) for j in range(n)] for i in range(n)]
        tr = sum(sum(M[i][p] * Mk[p][i] for p in range(n)) for i in range(n))
        coeffs.append(-tr / k)
    return coeffs


def build_core_v11(k, R, M_amp):
    L = 1
    for j in range(1, k):
        L = L * j // math.gcd(L, j)
    W0 = R * L
    W0_prime = M_amp * W0
    W = [W0_prime] + [W0_prime * (R ** ell) for ell in range(1, k - 1)]

    m = 3 * k
    N = [[0] * m for _ in range(m)]
    w = [1] * m
    w[1] = M_amp
    w[3] = (k * M_amp - 1) * W0
    w[4] = W0
    N[1][2] = 1
    N[2][0] = 1
    N[3][5] = 1
    N[4][1] = 1
    N[4][5] = 1
    N[5][0] = 1
    N[5][1] = 1

    prev_P, prev_A = 3, 4
    for ell in range(2, k):
        a, b, p = 3 * ell, 3 * ell + 1, 3 * ell + 2
        W_cur = W[ell - 1]
        w[a] = W_cur
        w[b] = 1
        assert (W_cur * (k - ell)) % ell == 0
        w[p] = (W_cur * (k - ell)) // ell
        N[a][b] = 1
        N[b][prev_P] = 1
        N[b][prev_A] = 1
        N[p][2] = 1
        prev_P, prev_A = p, a

    N[0][prev_A] = 1
    N[0][prev_P] = 1

    M_eff = [
        [Fraction(N[i][j] - (1 if j == 0 else 0)) * w[j] for j in range(m)]
        for i in range(m)
    ]
    return N, w, W, M_eff


def formula_v11_Pk(k, M_amp, W):
    deg = 2 * k
    coeffs = [Fraction(0)] * (deg + 1)
    coeffs[0] = Fraction(1)
    coeffs[1] = Fraction(1)
    for j in range(1, k):
        prod_W = Fraction(1)
        for t in range(k - 1 - j, k - 1):
            prod_W *= W[t]
        coeffs[2 * j] += prod_W * Fraction(k, k - j)
        coeffs[2 * j + 1] += prod_W
    prod_all = Fraction(1)
    for t in range(0, k - 1):
        prod_all *= W[t]
    coeffs[2 * k] += Fraction(k * M_amp) * prod_all
    return coeffs


if __name__ == "__main__":
    test_cases = [
        (2, 1, 1), (2, 2, 1), (2, 20, 1), (2, 5, 2), (2, 7, 3),
        (3, 1, 1), (3, 2, 1), (3, 20, 5),
        (4, 1, 1), (4, 3, 2), (4, 20, 20),
        (5, 2, 1),
    ]
    for k, R, M_amp in test_cases:
        _, _, W, M_eff = build_core_v11(k, R, M_amp)
        actual = charpoly_exact(M_eff)
        expected = formula_v11_Pk(k, M_amp, W) + [Fraction(0)] * k
        assert actual == expected, f"Mismatch at k={k}, R={R}, M={M_amp}"
        print(f"[PASS] Prop 3.1 exact charpoly match: k={k}, R={R:2d}, M={M_amp:2d}")

    for R in [1, 5, 10, 20, 50, 100]:
        _, _, _, M_eff = build_core_v11(2, R, 1)
        c = Fraction(19, 5)
        A = [[(Fraction(1) if i == j else Fraction(0)) + c * M_eff[i][j] for j in range(6)] for i in range(6)]
        ok, _ = routh_exact(charpoly_neg_exact(A))
        print(f"[INFO] k=2, M=1, R={R:3d}, q=2.8: positive-stable = {ok}")
