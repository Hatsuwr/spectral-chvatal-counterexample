"""Exact independent arithmetic for passive-product skeleton completions.

Standard library only. The generic extension is proved in the accompanying
review; this script independently checks its concrete ring-89 constants,
the complete-pair padding cases, and the same-ground full-16-skeleton result.
No original replay module is imported.
"""

from collections import Counter
from fractions import Fraction as Q
from math import comb


def cutoff(n, k):
    return sum(comb(n, j) for j in range(max(0, min(n, k) + 1)))


# Actual 15-point base: eleven old coordinates, then helpers a,b,c,d.
low_helpers = (0, 1, 2, 4, 6, 8, 10, 12, 14)
high_helpers = (0, 1)
base_ranks = Counter()
old_ranks = Counter()
base_stars = [Counter() for _ in range(15)]
for old in range(1 << 11):
    for helper in low_helpers if old.bit_count() <= 4 else high_helpers:
        mask = old | (helper << 11)
        degree = mask.bit_count()
        base_ranks[degree] += 1
        old_ranks[old.bit_count()] += 1
        for coordinate in range(15):
            if mask >> coordinate & 1:
                base_stars[coordinate][degree] += 1

assert sum(base_ranks.values()) == 8030
assert [sum(c.values()) for c in base_stars] == [3280] * 11 + [2048, 2248, 2248, 2248]
assert max(base_ranks) == 12

# Cyclic tag: all ranks <=31, and the certified rank-32 ring layer.
top = sum(Q(74, components) * comb(31, components - 1) * comb(41, components - 1)
          for components in range(1, 22))
assert top.denominator == 1
tag_ranks = [comb(74, j) for j in range(32)] + [int(top)]
tag_star_ranks = [Q(j * count, 74) for j, count in enumerate(tag_ranks)]
assert all(x.denominator == 1 for x in tag_star_ranks)
M = sum(tag_ranks)
assert M == 2727735499580241228837
P = M - 1
R = sum(Q(count * (74 - j), j) for j, count in enumerate(tag_ranks) if j)

# Recompute the actual exact score from the matched-Gram rank moments.
epsilon = Q(1, 16384)
y = [Q(j) if 2 * j <= 11 else Q(9, 13) * (11 - j) for j in range(12)]
z = [y[j] - Q(j, 2) if j < 11 else Q(0) for j in range(12)]
A = sum(count * (11 * j / epsilon + 2 * j * z[j] + epsilon * z[j] ** 2)
        for j, count in old_ranks.items())
B = sum(count * (y[j] ** 2 + epsilon * z[j] ** 2)
        for j, count in old_ranks.items())
z_sum = sum(count * z[j] for j, count in old_ranks.items())
J = 11**2 * 3280**2 / epsilon + 2 * 11 * 3280 * z_sum + epsilon * z_sum**2
score = J * P**2 / (A * P + B * R)
t = 3280 * M
delta = score - t
delta_lower = Q(1180122557520347823748139171541, 200000000000000)
assert delta > delta_lower > Q(3, 2) ** 88
assert 8030 < 3 * 3280

# All original coordinate stars, in three helper types plus old and tag.
initial = [sum(c.values()) * M for c in base_stars]
initial += [8030 * sum(tag_star_ranks)]
assert max(initial) == t
tag_deficit = t - initial[-1]
assert tag_deficit == 213812232651343130640


def completed_stars(r):
    """Union the entire r-skeleton into the original 89-point family."""
    skeleton_star = cutoff(88, r - 1)
    covered = []
    for star_ranks in base_stars:
        covered.append(sum(count * tag_ranks[b]
                           for a, count in star_ranks.items()
                           for b in range(max(0, min(32, r - a) + 1))))
    covered.append(sum(count * tag_star_ranks[b]
                       for a, count in base_ranks.items()
                       for b in range(1, max(1, min(32, r - a) + 1))))
    return [old + skeleton_star - existing
            for old, existing in zip(initial, covered)]


full16 = completed_stars(16)
increase16 = max(full16) - t
assert increase16 == 3447358586371054
assert max(full16) < score
assert all(value == max(full16) for value in full16[:11])
assert all(value < t for value in full16[11:])

# A second derivation of the old-star increment, by the missing-face polynomial.
# Coefficients through degree15 of
# ((1+x)^3-1)(1+x)^74 ((1+x)^11-sum_{q<=3} C(10,q)x^q).
polynomial_increment = sum(
    comb(3, h) * (cutoff(85, 15 - h)
                  - sum(comb(10, q) * cutoff(74, 15 - h - q) for q in range(4)))
    for h in range(1, 4)
)
assert polynomial_increment == increase16
assert cutoff(88, 15) == 39606231406420622 < tag_deficit

# This precise unmodified witness ceases to suffice at r=17; not a general
# impossibility result about full17 counterexamples or optimized theta.
full17 = completed_stars(17)
assert max(full17) - t == 18784413346719760
assert max(full17) > score

# Complete-pair refinement at every ground size >=89.
# At 89, add exactly ab,ac,ad. At90, also add x and all89 incident pairs.
m_completed = 8030 * M + 3
assert delta > 1
assert t + 1 > 90
# For k>=2, new stars after tag-pair completion are m_completed+k-1.
# Difference from old maximum t(k+1) equals the positive affine expression.
assert 3 * t - m_completed - 1 == 1810 * M - 4 > 0
assert t - 1 > 0

print('PASS: ring score and gap recomputed with exact rational arithmetic.')
print('Ring-89 max star:', t)
print('floor(delta):', delta.numerator // delta.denominator)
print('Full16 old-star increase:', increase16)
print('Full16 certified remaining margin >', delta_lower - increase16)
print('Full17 exceeds this particular unchanged witness score.')
print('PASS: complete-pair constructions at every ground size >=89.')
print('PASS: constants for full-r skeletons at N>=3(r-1), hence n>=3r+86.')

