"""Independent exact reconstruction of the extension certificates.

No imports from the supplied replays. Standard library only. PSD follows
from the explicit Gram factorization; this checks finite rank arithmetic,
all possible intersection entry signs, fibers, and the improved threshold.
"""

from fractions import Fraction as Q
from math import comb
from itertools import product


def verify_case(label, n, h, low, high, cut, N, tag, inv_eps, slope):
    low, high = set(low), set(high)
    assert high <= low
    for fiber in (low, high):
        assert 0 in fiber
        for mask in fiber:
            sub = mask
            while True:
                assert sub in fiber
                if sub == 0:
                    break
                sub = (sub - 1) & mask

    # Enumerate actual old/helper faces, independently of binomial formulas.
    counts = [0] * (n + 1)
    stars = [0] * (n + h)
    rank = 0
    for old in range(1 << n):
        for helpmask in low if old.bit_count() <= cut else high:
            counts[old.bit_count()] += 1
            full = old | (helpmask << n)
            rank = max(rank, full.bit_count())
            for i in range(n + h):
                stars[i] += (full >> i) & 1
    m, t = sum(counts), max(stars)
    assert stars[:n] == [t] * n

    eps = Q(1, inv_eps)
    y = [Q(i) if 2 * i <= n else slope * (n - i)
         for i in range(n + 1)]
    z = [y[i] - Q(i, 2) if i < n else Q(0)
         for i in range(n + 1)]

    # An entry depends only on i,j, and old-set intersection c.
    # All realizable intersections are tested, including full/zero ranks.
    for i, j in product(range(n + 1), repeat=2):
        Y = y[i] * y[j] + eps * z[i] * z[j]
        assert Y >= 0
        for c in range(max(0, i + j - n), min(i, j) + 1):
            X = n * c / eps + i * z[j] + j * z[i] + eps * z[i] * z[j]
            assert X - Y >= 0
            if c == 0:
                assert X == Y

    # Trace obtained from the i=j=c rank cases; total sum from symmetry.
    A = sum(counts[i] * (n * i / eps + 2 * i * z[i] + eps * z[i] ** 2)
            for i in range(n + 1))
    B = sum(counts[i] * (y[i] ** 2 + eps * z[i] ** 2)
            for i in range(n + 1))
    zsum = sum(counts[i] * z[i] for i in range(n + 1))
    J = n * n * t * t / eps + 2 * n * t * zsum + eps * zsum ** 2
    M, P = sum(tag), sum(tag) - 1
    tag_inc = sum(i * c for i, c in enumerate(tag))
    assert tag_inc % N == 0
    tag_star = tag_inc // N
    assert m * tag_star < t * M
    R = sum(Q(c * (N - i), i) for i, c in enumerate(tag) if i)
    trace = A * P + B * R
    score = J * P * P / trace
    margin = score / M - t
    assert margin > 0
    print(label)
    print('faces=', m, 'stars=', stars, 'base_rank=', rank)
    print('tag=', M, 'tag_star=', tag_star, 'total_rank=', rank + len(tag) - 1)
    print('A=', A, 'B=', B, 'J=', J)
    print('floor(10^15 margin per tag)=', margin * 10**15 // 1)
    return A, B, J


ring_top = sum(Q(74, r) * comb(31, r - 1) * comb(41, r - 1)
               for r in range(1, 22))
assert ring_top.denominator == 1
ring_tag = [comb(74, j) for j in range(32)] + [int(ring_top)]
split_top = sum(comb(36, j) * comb(36, 33 - j)
                for j in range(34) if j >= 23 or 33 - j >= 23)
split_tag = [comb(72, j) for j in range(33)] + [split_top]

ring_A, ring_B, ring_J = verify_case(
    'ring 89', 11, 4, [0, 1, 2, 4, 6, 8, 10, 12, 14],
    [0, 1], 4, 74, ring_tag, 16384, Q(9, 13))
verify_case('split 89', 13, 4, set(range(16)) - {13, 14, 15},
            [0, 1, 2], 5, 72, split_tag, 16384, Q(5, 7))
A, B, J = verify_case('plain 92', 11, 3, [0, 1, 2, 3, 4],
                       [0], 4, 78, [comb(78, j) for j in range(34)],
                       4096, Q(2, 3))

# Exact arithmetic for the new uniform threshold N>=2400.
scale = 147456
A0, B0, J0 = A * scale, B * scale, J * scale
t, m, p = 1728, 4296, Q(72, 179)
Delta = J0 - t * A0 - (m - t) * B0
assert Delta == 133935667921
assert 1 / (p * (p - Q(1, 2400))) < 7
assert Q(10, 9) * Q(72, 35) / (p - Q(1, 2400))**2 < 15
assert 2430 * Q(7, 10)**80 < Q(1, 100000)
assert Q(22, 2400) + Q(1, 100000) < Q(19, 2000)
assert Delta - Q(19, 2000) * t * B0 == Q(33575198173, 25)
assert (Delta - Q(19, 2000) * t * B0) * comb(2400, 3) > t * (A0 + 2 * B0)
print('PASS: all N>=2400 cutoff criterion constants.')

# The infinite-family rank identities and base cases, checked independently.
for r in range(2, 60):
    n, Qr = 2*r+1, 4**r
    u = Q(comb(2*r, r), Qr)
    U = sum(comb(n, j) * j * (n-j) for j in range(1, r+1))
    V = sum(comb(n, j) * j*j for j in range(1, r+1))
    assert U == Q(n * (n-1) * Qr, 4)
    assert V == Q(n * Qr, 4) * (n+1 - 2*n*u)
    assert n*u*u*(49+u) > 25*(1+u)
    if r >= 3:
        assert n*u*u*(Q(17, 9)+u/9) > 1+u
for r in range(7, 60):
    u = Q(comb(2*r, r), 4**r)
    assert 2*r*u*u*(17-6*u) > 9+3*u-2*u*u
print('PASS: finite checks of family identities; infinite ranges use the written monotonicity proofs.')

# Completion/product corollary constants; inequalities for arbitrary r,k
# are supplied in the accompanying written mathematical arguments.
M0 = 2727735499580241228837
t_seed = 3280 * M0
m_seed = 8030 * M0
gap_lower = M0 * Q(2163190965, 10**15)
assert gap_lower > Q(3, 2)**88 > 1
assert 2048*M0 + 3 < t_seed
assert 2248*M0 + 1 < t_seed
assert t_seed + 1 > 90
assert 3*t_seed - (m_seed+3) - 1 == 1810*M0 - 4 > 0
assert t_seed/m_seed > Q(1,3)
print('PASS: pair completion and all-r-skeleton exact constants.')

# Complete the entire 16-skeleton directly on the original 89-point seed.
base_ranks = [0]*16
star_ranks = [[0]*16 for _ in range(15)]
for old in range(1 << 11):
    for helper in ([0,1,2,4,6,8,10,12,14] if old.bit_count() <= 4 else [0,1]):
        mask = old | (helper << 11)
        size = mask.bit_count()
        base_ranks[size] += 1
        for i in range(15):
            star_ranks[i][size] += (mask >> i) & 1
tag_star = 1114166703161960135424
original_stars = [sum(row)*M0 for row in star_ranks] + [8030*tag_star]
ring_R = sum(Q(c*(74-j),j) for j,c in enumerate(ring_tag) if j)
ring_score = ring_J*(M0-1)**2/(ring_A*(M0-1)+ring_B*ring_R)
assert gap_lower < ring_score-t_seed < 6*10**15
for r in [16,17]:
    total_possible = sum(comb(88,j) for j in range(r))
    additions = []
    for row in star_ranks:
        present = sum(c * sum(comb(74,j) for j in range(max(0,r-size+1)))
                      for size,c in enumerate(row) if c)
        additions.append(total_possible-present)
    present = sum(c * sum(comb(73,j) for j in range(max(0,r-size)))
                  for size,c in enumerate(base_ranks) if c)
    additions.append(total_possible-present)
    new_star = max(o+a for o,a in zip(original_stars,additions))
    if r == 16:
        assert new_star-t_seed == 3447358586371054
        assert additions[-1] == 2911171446979024
        assert new_star < ring_score
    else:
        assert new_star-t_seed == 18784413346719760
        assert new_star > ring_score  # This witness no longer certifies 17-completion.
print('PASS: full16-skeleton on89, exact old maximum; current witness fails full17 completion.')
