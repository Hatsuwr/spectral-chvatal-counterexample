# SPDX-License-Identifier: MIT
# Copyright (c) 2026 Hatsuwr and contributors
"""Independent exact audit of the offset-23 completion constants.

Uses actual 15-bit base faces and integer Gram vectors, and counts the
74-cycle boundary by binary-word dynamic programming rather than the
closed run formula used by the source replay.  No third-party modules,
network access, or imports from another verifier.  The uniform completion
and near-half-density proofs are audited in AUDIT.md, not by finite tests.
"""
from collections import defaultdict
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import json


def cyclic_words(n, weight):
    """Labelled cyclic words, grouped by their number of adjacent 11 pairs."""
    answer = defaultdict(int)
    for first in (0, 1):
        states = {(first, first, 0): 1}
        for _ in range(1, n):
            following = defaultdict(int)
            for (ones, last, pairs), count in states.items():
                for bit in (0, 1):
                    if ones + bit <= weight:
                        following[ones + bit, bit, pairs + last*bit] += count
            states = following
        for (ones, last, pairs), count in states.items():
            if ones == weight:
                answer[pairs + last*first] += count
    assert sum(answer.values()) == comb(n, weight)
    return answer


def dot(left, right):
    return sum(a*b for a, b in zip(left, right))


def integer_vectors(old):
    rank = old.bit_count()
    ordinate = 70*rank if rank <= 5 else 48*(11-rank)
    correction = ordinate - 35*rank if rank < 11 else 0
    scale = 517720
    x = tuple(scale*(((old >> i) & 1) - ((old >> j) & 1))
              for i in range(11) for j in range(i+1, 11))
    return x + (scale*rank + correction,), (86*ordinate, correction)


low_helpers = (0, 1, 2, 4, 6, 8, 10, 12, 14)
base = {old | (helper << 11) for old in range(1 << 11)
        for helper in (low_helpers if old.bit_count() <= 4 else (0, 1))}
assert len(base) == 8030
assert all(face & ~(1 << i) in base for face in base for i in range(15))
stars = [sum((face >> i) & 1 for face in base) for i in range(15)]
assert stars == [3280]*11 + [2048, 2248, 2248, 2248]
assert max(face.bit_count() for face in base) == 12

A = B = 0
sum_x = [0]*56
for face in base:
    x, y = integer_vectors(face & 2047)
    A += dot(x, x)
    B += dot(y, y)
    sum_x = [a+b for a, b in zip(sum_x, x)]
J = dot(sum_x, sum_x)
assert (A, B, J) == (106379706024062218, 3751177208746,
                     348943381298449902756)

entry_cases = 0
for s in range(12):
    for v in range(12):
        x, y = integer_vectors((1 << s)-1)
        for overlap in range(max(0, s+v-11), min(s, v)+1):
            other = (1 << overlap)-1 | (((1 << (v-overlap))-1) << s)
            xx, yy = integer_vectors(other)
            X, Y = dot(x, xx), dot(y, yy)
            assert Y >= 0 and X >= Y
            if overlap == 0:
                assert X == Y
            entry_cases += 1
assert entry_cases == 364

cycle = cyclic_words(74, 32)
old_top = sum(count for pairs, count in cycle.items() if pairs >= 11)
boundary = cycle[10]
short_period = cyclic_words(37, 16)[5]
assert old_top == 832383458978805839589
assert boundary == 40149880736788637100
assert short_period == 1866220356
# A shorter period must have repetition factor dividing gcd(74,32)=2.
assert (boundary-short_period) % 74 == 0
available = (boundary-short_period)//74
assert available == 542565955877329956 > 10**16
counts = [comb(74, j) for j in range(32)] + [old_top + 74*10**16]
M = sum(counts)
P = M-1
R = sum((Q((74-j)*count, j) for j, count in enumerate(counts) if j), Q(0))
tag_star = Q(sum(j*count for j, count in enumerate(counts)), 74)
assert M == 2728475499580241228837
assert tag_star == 1114486703161960135424
m, t = 8030*M, 3280*M
tag_deficit = t-8030*tag_star
assert tag_deficit == 71412232651343130640 > 0
score = J*P*P/(A*P+B*R)
gap = score-t
gap_lower = 25705207451307348
assert gap_lower < gap < gap_lower+1

beta = Q(328, 803)
power = Q(328, 475)**23 * Q(803, 475)**88
integer_margin = (91*gap_lower*475**111
                  - 100*328**23*803**88)
assert integer_margin > 0
assert power < Q(91, 100)*gap_lower
assert Q(t, m) == beta
assert 44-1+23 == 66
assert 11+2*(74-1) == 157
_, y1 = integer_vectors(1)
_, y6 = integer_vectors(63)
assert y1[0]*y6[1]-y1[1]*y6[0] != 0

# These checks replay the finite base cases in the odd-base proof.
# The all-j argument and a common rational epsilon bound are in AUDIT.md.
odd_base_cases = []
for j in (2, 3, 4):
    n = 2*j+1
    u = Q(comb(2*j, j), 4**j)
    sign_polynomial = n*u*u*(49+u)-25*(1+u)
    t_j = (5-u)*4**j/2
    delta_over_t = n*4**j*sign_polynomial/(2*(25-u*u))
    assert sign_polynomial > 0 and delta_over_t > 0
    odd_base_cases.append({"j": j, "sign_polynomial": str(sign_polynomial),
                           "leading_slack": str(t_j*delta_over_t)})
assert Q(343, 11)-25*(1+Q(63, 256)) == Q(83, 2816) > 0

# Independent integer replay of the distinct active-tag example.
Aa, Ba, Ja = 2663526504917432, 170795198904, 8737183938838892944
active_slack = Ja-3280*Aa-4750*Ba
critical = Q(3280*Ba, Ja-3280*Aa+3280*Ba)
limit_gap = Q(Ja, Aa+Ba*Q(475, 328))-3280
assert active_slack == 5725514921984 > 0
assert critical == Q(3183001434120, 7825062284779) < beta
assert limit_gap == Q(21340555618304, 9928611606049967) > 0

report = {
    "status": "PASS",
    "method": "Actual base masks and Gram vectors; binary-cycle DP; exact fractions",
    "base_faces": len(base), "entry_cases": entry_cases,
    "A": A, "B": B, "J": J,
    "boundary_faces": boundary, "short_period37_faces": short_period,
    "available_full74_orbits": available,
    "tag_faces": M, "tag_star": int(tag_star), "face_count": m,
    "largest_star": t, "old_minus_tag_star": int(tag_deficit),
    "score": str(score), "gap": str(gap), "gap_floor": gap_lower,
    "beta": str(beta), "offset": 23, "power_ratio": str(power/gap_lower),
    "strict_integer_margin": integer_margin,
    "ground_bound": "89 + ceil(803*(r+22)/328)",
    "maximum_face_bound": "r+66", "certificate_rank": 157,
    "odd_base_cases": odd_base_cases,
    "active_critical_density": str(critical),
    "active_limit_gap": str(limit_gap),
    "scope": "Exact constants plus written uniform proof audit; no new Lean result or optimality claim."
}
Path(__file__).with_name("exact_results.json").write_text(json.dumps(report, indent=2)+"\n")
print("PASS: 8030 actual base faces and all 364 Gram entry cases")
print("PASS: binary-cycle DP, short-period removal, and orbit availability")
print("PASS: pre-completion largest star and strict gap >", gap_lower)
print("PASS: offset-23 bound is below 91/100 of the certified gap")
print("PASS: odd-base finite cases and active-tag exact constants")
print("Uniform-in-r and near-half proofs are independently reviewed in AUDIT.md.")
