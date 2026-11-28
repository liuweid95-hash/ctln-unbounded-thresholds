"""
Exact-rational (`fractions.Fraction`) nondegeneracy verifier for all 6 CTLN witnesses.
Uses the exact count-tuple reduction of Lemma 2.1:
  - W1 (n=6):   ALL 63 nonempty count-tuples (covers all 2^6 - 1 subsets)
  - W2 (n=8):   ALL 127 nonempty count-tuples (covers all 2^8 - 1 subsets)
  - W3 (n=32):  ALL 2,495 nonempty count-tuples (covers all 2^32 - 1 subsets)
  - W4 (n=107): ALL 9,695 nonempty count-tuples (covers all 2^107 - 1 subsets)
  - W5 (n=100,339):    all 2^10 - 1 = 1,023 full-cluster subsets
  - W6 (n=10,069,305): all 2^13 - 1 = 8,191 full-cluster subsets
"""

from fractions import Fraction
import json
from pathlib import Path

DATA_PATH = Path(__file__).resolve().parent.parent / "data" / "witnesses_exact.json"


def solve_exact(A, b):
    n = len(b)
    if n == 0:
        return []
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


def check_witness_nondegeneracy(w_obj):
    name = w_obj["name"]
    m = w_obj["classes_m"]
    w = w_obj["weights"]
    N = w_obj["N"]
    eps = Fraction(w_obj["eps"])
    delta = Fraction(w_obj["delta"])

    total_tuples = 1
    for wi in w:
        total_tuples *= wi + 1

    if total_tuples <= 20000:
        tuples_to_check = []
        def gen(idx, cur):
            if idx == m:
                if any(cur):
                    tuples_to_check.append(tuple(cur))
                return
            for s in range(w[idx] + 1):
                cur.append(s)
                gen(idx + 1, cur)
                cur.pop()
        gen(0, [])
        scope = f"ALL {len(tuples_to_check)} nonempty count-tuples (exhaustive over all 2^{sum(w)}-1 subsets)"
    else:
        tuples_to_check = [
            tuple(w[i] if (mask >> i) & 1 else 0 for i in range(m))
            for mask in range(1, 1 << m)
        ]
        scope = f"all 2^{m}-1 = {len(tuples_to_check)} full-cluster subsets"

    sing_fails = 0
    zero_coord_fails = 0
    outside_thresh_fails = 0

    for s in tuples_to_check:
        S = [i for i in range(m) if s[i] > 0]
        k = len(S)
        Ms = [
            [
                (eps if a == b else Fraction(0))
                + (1 - eps) * s[S[b]]
                + (delta + eps) * N[S[a]][S[b]] * s[S[b]]
                for b in range(k)
            ]
            for a in range(k)
        ]
        y = solve_exact(Ms, [Fraction(1)] * k)
        if y is None:
            sing_fails += 1
            continue
        if any(val == 0 for val in y):
            zero_coord_fails += 1
        for c in range(m):
            if s[c] == 0:
                ax_c = sum(((1 - eps) + (delta + eps) * N[c][S[b]]) * s[S[b]] * y[b] for b in range(k))
                if ax_c == 1:
                    outside_thresh_fails += 1

    assert sing_fails == 0 and zero_coord_fails == 0 and outside_thresh_fails == 0
    print(f"[PASS] {name:20s}: {scope} -> 0 singular, 0 zero-coord, 0 outside-threshold")


if __name__ == "__main__":
    with open(DATA_PATH) as f:
        witnesses = json.load(f)["witnesses"]
    for w_obj in witnesses:
        check_witness_nondegeneracy(w_obj)
