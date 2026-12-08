"""Independent integer/rational audit, deriving totals from enumerated base vectors.

This script deliberately does not use the manuscript's aggregate formulas for
A, B or J. It does not purport to instantiate the enormous product matrix.
"""
from fractions import Fraction
from itertools import combinations
from math import comb
import json
from pathlib import Path

N_OLD, N_TAG, TAG_CUTOFF, K = 11, 78, 33, 24576
HELPER_CHOICES = (0, 1, 2, 3, 4)
base = []
for old in range(1 << N_OLD):
    for helpers in HELPER_CHOICES if old.bit_count() <= 4 else (0,):
        base.append(old | (helpers << N_OLD))
base_set = set(base)
for mask in base:
    for bit in range(14):
        if mask >> bit & 1:
            assert mask ^ (1 << bit) in base_set
stars = [sum(bool(mask & (1 << bit)) for mask in base) for bit in range(14)]
assert len(base) == 4296 and stars == [1728] * 11 + [1124, 1124, 562]
assert all((1 << bit) in base_set for bit in range(14))
assert max(mask.bit_count() for mask in base) == 11

def yz(rank):
    y = 6 * rank if rank <= 5 else 4 * (11 - rank)
    z = y - 3 * rank if rank != 11 else 0
    return y, z

def xy(old):
    bits = [(old >> i) & 1 for i in range(N_OLD)]
    rank = sum(bits)
    y, z = yz(rank)
    return tuple(K * (bits[i] - bits[j]) for i, j in combinations(range(N_OLD), 2)) + (K * rank + z,), (64 * y, z)

old_vectors = [xy(mask) for mask in range(1 << N_OLD)]
A = B = 0
sum_x = [0] * len(old_vectors[0][0])
for mask in base:
    x, y = old_vectors[mask & ((1 << N_OLD) - 1)]
    A += sum(a * a for a in x)
    B += sum(a * a for a in y)
    sum_x = [a + b for a, b in zip(sum_x, x)]
J = sum(a * a for a in sum_x)
assert (A, B, J) == (126290108388015, 8077038255, 218250183064396681)

# Directly test every ordered pair of disjoint old subsets: 3**11 pairs.
# Ignoring helper-disjointness checks a superset of actual disjoint base pairs.
disjoint_checked = 0
for old in range(1 << N_OLD):
    x, y = old_vectors[old]
    complement = ((1 << N_OLD) - 1) ^ old
    sub = complement
    while True:
        xx, yy = old_vectors[sub]
        assert sum(a * b for a, b in zip(x, xx)) == sum(a * b for a, b in zip(y, yy))
        disjoint_checked += 1
        if sub == 0:
            break
        sub = (sub - 1) & complement
assert disjoint_checked == 3 ** 11

# Test all realizable triples (rank F, rank G, intersection size) for the two
# inequalities that, with q_T.q_S >= -1, prove entrywise nonnegativity.
rank_cases = 0
for s in range(12):
    ys, zs = yz(s)
    for u in range(12):
        yu, zu = yz(u)
        yy = 4096 * ys * yu + zs * zu
        assert yy >= 0
        for intersection in range(max(0, s + u - 11), min(s, u) + 1):
            xx = K * K * 11 * intersection + K * (s * zu + u * zs) + zs * zu
            assert xx >= yy
            rank_cases += 1

M = sum(comb(N_TAG, j) for j in range(TAG_CUTOFF + 1))
P = M - 1
tag_star = sum(comb(N_TAG - 1, j) for j in range(TAG_CUTOFF))
Q = sum(j * comb(N_TAG, j) for j in range(TAG_CUTOFF + 1))
assert Q == N_TAG * tag_star
assert len(base) * tag_star < max(stars) * M
assert Fraction(tag_star, M) < Fraction(2011, 5000) < Fraction(max(stars), len(base))
R = sum((Fraction(comb(N_TAG, j) * (N_TAG - j), j) for j in range(1, TAG_CUTOFF + 1)), Fraction())
trace = A * P + B * R
score = Fraction(J * P * P, trace)
largest_star = max(stars) * M
gap = score - largest_star
assert gap > 0
assert Fraction(R, P) < Fraction(14957, 10000)
assert P > 10 ** 22
slack = 10000 * (J - max(stars) * A) - 14957 * max(stars) * B
assert slack == 1023748509520
assert max(stars) * (A + B * Fraction(R, P)) / P < 1
assert gap > 314500415756634396
assert int(gap / M * 10**12) == 9785412

result = {
    "base_faces": len(base), "base_stars": stars,
    "base_maximum_rank": max(mask.bit_count() for mask in base),
    "A": A, "B": B, "J": J,
    "direct_disjoint_old_pairs_checked": disjoint_checked,
    "realizable_nonnegativity_rank_cases_checked": rank_cases,
    "tag_faces": M, "tag_star": tag_star,
    "nonempty_product_rows": len(base) * M - 1,
    "largest_product_star": largest_star,
    "harmonic_ratio": str(R / P), "harmonic_ratio_decimal": float(R / P),
    "witness_score": str(score), "absolute_gap": str(gap),
    "absolute_gap_floor": gap.numerator // gap.denominator,
    "gap_per_tag_face": str(gap / M),
    "gap_per_tag_face_decimal": float(gap / M),
    "relative_gap": str(gap / largest_star),
    "relative_gap_decimal": float(gap / largest_star),
    "finite_simplified_integer_slack": slack,
    "asymptotic_base_criterion_slack": J - max(stars) * A - (len(base) - max(stars)) * B,
    "all_assertions_passed": True,
}
target = Path(__file__).with_name("independent_core_results.json")
target.write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps(result, indent=2))
