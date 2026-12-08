"""Exact replay for the separate follow-up supplement; standard library only.

Reconstructs the ring base and rational Gram moments, checks all entry cases,
counts the added 32-set orbits by cyclic-word dynamic programming, verifies
the full17 completion, and independently proves the fixed-witness partial17
optimum's exact arithmetic.  Then replays the 1150-vertex full18 obstruction.
The positive-diagonal results are general written proofs, not finite tests.
"""
from collections import defaultdict
from fractions import Fraction as F
from math import comb, lcm
from pathlib import Path
import runpy


def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def cyclic_words(length, weight):
    """Labelled circular binary words, counted by their number of 11 edges."""
    totals = defaultdict(int)
    for first in (0, 1):
        states = {(first, first, 0): 1}
        for _ in range(1, length):
            new = defaultdict(int)
            for (last, ones, edges), count in states.items():
                for bit in (0, 1):
                    if ones + bit <= weight:
                        new[bit, ones + bit, edges + last * bit] += count
            states = new
        for (last, ones, edges), count in states.items():
            if ones == weight:
                totals[edges + last * first] += count
    assert sum(totals.values()) == comb(length, weight)
    return totals


LOW, HIGH = {0, 1, 2, 4, 6, 8, 10, 12, 14}, {0, 1}
base_ranks, old_ranks = [0] * 16, [0] * 12
star_ranks = [[0] * 16 for _ in range(15)]
for old in range(1 << 11):
    j = old.bit_count()
    for helper in range(16):
        if helper not in (LOW if j <= 4 else HIGH):
            continue
        mask = old | (helper << 11)
        size = mask.bit_count()
        base_ranks[size] += 1
        old_ranks[j] += 1
        for i in range(15):
            star_ranks[i][size] += (mask >> i) & 1
assert sum(base_ranks) == 8030
assert [sum(row) for row in star_ranks] == [3280] * 11 + [2048, 2248, 2248, 2248]

Y = [70 * j if j <= 5 else 48 * (11 - j) for j in range(12)]
Z = [Y[j] - 35 * j if j < 11 else 0 for j in range(12)]
K = 517720
A = sum(old_ranks[j] * (11 * K * K * j + 2 * K * j * Z[j] + Z[j]**2)
        for j in range(12))
B = sum(old_ranks[j] * (86**2 * Y[j]**2 + Z[j]**2) for j in range(12))
J = sum(old_ranks[j] * (K * j + Z[j]) for j in range(12))**2
assert (A, B, J) == (106379706024062218, 3751177208746, 348943381298449902756)
cases = 0
for i in range(12):
    for j in range(12):
        yy = 86**2 * Y[i] * Y[j] + Z[i] * Z[j]
        assert yy >= 0
        for overlap in range(max(0, i + j - 11), min(i, j) + 1):
            xx = 11 * K * K * overlap + K * (i * Z[j] + j * Z[i]) + Z[i] * Z[j]
            assert xx >= yy
            if overlap == 0:
                assert xx == yy
            cases += 1
assert cases == 364
assert (86 * Y[1]) * Z[6] - Z[1] * (86 * Y[6]) == -541800

cyclic74 = cyclic_words(74, 32)
old_top = sum(count for edges, count in cyclic74.items() if edges >= 11)
boundary = cyclic74[10]
period37 = cyclic_words(37, 16)[5]
assert old_top == 832383458978805839589
assert boundary == 40149880736788637100
assert period37 == 1866220356
assert boundary == F(74, 22) * comb(31, 21) * comb(41, 21)
assert period37 == F(37, 11) * comb(15, 10) * comb(20, 10)
assert (boundary - period37) // 74 == 542565955877329956
assert (boundary - period37) % 74 == 0
assert (boundary - period37) // 74 > 10**16

L = lcm(*range(1, 33))
assert L == 144403552893600


def tag_data(top):
    counts = [comb(74, j) for j in range(32)] + [top]
    M = sum(counts)
    incidence = sum(j * c for j, c in enumerate(counts))
    assert incidence % 74 == 0
    tag_star = incidence // 74
    LR = sum(c * (74 - j) * (L // j) for j, c in enumerate(counts) if j)
    P = M - 1
    num, den = J * P * P * L, A * P * L + B * LR
    return M, tag_star, LR, num, den


# Full17 completion increments, independently counted at every coordinate.
full_star17 = sum(comb(88, j) for j in range(17))
increments = []
for row in star_ranks:
    present = sum(count * sum(C(74, q) for q in range(max(0, 18 - size)))
                  for size, count in enumerate(row))
    increments.append(full_star17 - present)
present_tag = sum(count * sum(C(73, q) for q in range(max(0, 17 - size)))
                  for size, count in enumerate(base_ranks))
increments.append(full_star17 - present_tag)
assert full_star17 == 184379306521131137
assert increments[:11] == [18784413346719760] * 11


def original_stars(M, tag_star):
    return [sum(row) * M for row in star_ranks] + [8030 * tag_star]


# Changed-tag construction: all 17-faces are present.
Mnew, starnew, LRnew, numnew, dennew = tag_data(old_top + 74 * 10**16)
assert Mnew == 2728475499580241228837
assert starnew == 1114486703161960135424
assert 3280 * Mnew - 8030 * starnew == 71412232651343130640 > full_star17
newstars = [x + y for x, y in zip(original_stars(Mnew, starnew), increments)]
newmax = max(newstars)
assert newmax == 8949399657407604577305120
assert newstars[:11] == [newmax] * 11
newgap = F(numnew, dennew) - newmax
assert newgap > 6920794104587588
assert newgap.numerator // newgap.denominator == 6920794104587588

# Fixed-tag, fixed-witness optimum.  Strictness uses integer division with -1.
M, tag_star, LR, num, den = tag_data(old_top)
assert M == 2727735499580241228837
oldmax = 3280 * M
gap_num = num - oldmax * den
allowance = (gap_num - 1) // den
assert allowance == 13207469931190237
assert allowance < F(gap_num, den) <= allowance + 1
deficit = increments[0] - allowance
assert deficit == 5576943415529523
for original in original_stars(M, tag_star)[11:]:
    assert original + full_star17 < oldmax

# Count all missing 17-faces by old rank directly from the helper masks.
missing = []
for j in range(12):
    forbidden = [h for h in range(16) if h not in (LOW if j <= 4 else HIGH)]
    helper_counts = [sum(h.bit_count() == size for h in forbidden)
                     for size in range(5)]
    assert helper_counts == ([0, 0, 3, 3, 1] if j <= 4 else [0, 3, 6, 4, 1])
    missing.append(comb(11, j) * sum(C(74, 17 - j - h.bit_count())
                                    for h in forbidden))
excess_incidence = sum((j - 4) * missing[j] for j in range(5, 12))
minimum = (11 * deficit - excess_incidence + 3) // 4
assert minimum == 12556140127559995

# Attainment: all high-old-rank omissions plus q full old-coordinate orbits
# and two special three-face covers in distinct reserved fibers.
high_count = sum(missing[5:])
high_incidence = sum(j * missing[j] for j in range(5, 12))
assert high_incidence % 11 == 0
per_old_high = high_incidence // 11
assert high_count == 9478070767955200
assert per_old_high == 4457645466582325
remaining = deficit - per_old_high
q, rem = divmod(remaining, 4)
assert remaining == 1119297948947198 and q == 279824487236799 and rem == 2
fiber_count = missing[4] // comb(11, 4)
assert fiber_count == 14805211941989
assert q <= 30 * (fiber_count - 2)

# Independently check the 30 full 11-orbits of old 4-subsets and their degrees.
old4 = {mask for mask in range(1 << 11) if mask.bit_count() == 4}
orbits = []
while old4:
    seed = min(old4)
    orbit, current = [], seed
    while current not in orbit:
        orbit.append(current)
        current = ((current << 1) & ((1 << 11) - 1)) | (current >> 10)
    assert len(orbit) == 11 and current == seed
    assert [sum((mask >> i) & 1 for mask in orbit) for i in range(11)] == [4] * 11
    old4.difference_update(orbit)
    orbits.append(orbit)
assert len(orbits) == 30
covers = [{0, 1, 2, 3}, {4, 5, 6, 7}, {8, 9, 10, 0}]
degrees = [2 * sum(i in face for face in covers) for i in range(11)]
assert degrees == [4] + [2] * 10
assert min(per_old_high + 4 * q + d for d in degrees) == deficit
assert high_count + 11 * q + 6 == minimum
all17 = comb(89, 17)
kept = all17 - minimum
assert (kept, all17) == (745373488414159760, 757929628541719755)
assert F(kept, all17) == F(3466853434484464, 3525254086240557)
residual = F(num, den) - (oldmax + allowance)
assert residual == F(22955701004791764895597178939156688045969751751537,
                     25739899962540767410061906649863985843546101497579)
assert 0 < residual <= 1

print("PASS: base and rational Gram; all 364 entry cases")
print("PASS: full17 orbit availability and exact score; rank157 by span proof")
print("new tag size / tag star =", Mnew, starnew)
print("completed largest star =", newmax)
print("full17 strict gap >", 6920794104587588)
print("PASS: fixed-witness partial17 lower bound and exact attainment")
print("allowance / per-old deficit =", allowance, deficit)
print("minimum omissions / retained17 =", minimum, kept)
print("retained fraction =", F(kept, all17))
print("strict residual =", residual)

runpy.run_path(str(Path(__file__).with_name("full18_verify.py")), run_name="__main__")
