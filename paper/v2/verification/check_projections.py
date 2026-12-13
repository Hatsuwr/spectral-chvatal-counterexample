"""Exact short checks for the 22-point and balanced 36-point constructions.

Python 3.10+, standard library. Coordinates in a block are interchangeable
for inner products. Multiplicities need only be regular within each block.
"""
from fractions import Fraction as Q
from math import comb, gcd

if not __debug__:
    raise SystemExit("Use Python without -O.")


def projection(counts, sizes, weights, handle, lower, upper):
    """Return values inside and outside each active support."""
    i = counts[0]
    mass = counts if i <= lower else [s - k for s, k in zip(sizes, counts)]
    denom = sum(w * k for w, k in zip(weights, mass))
    num = sum(w * k * a for w, k, a in zip(weights, mass, handle))
    c = num / denom if denom else Q(0)
    inside = [a - c if i <= lower else a for a in handle]
    outside = c if i >= upper else Q(0)
    return inside, outside


def check(name, sizes, weights, handle, lower, upper, types, rho, expected):
    T, totals, stars, rows = Q(0), [Q(0)] * len(sizes), [Q(0)] * len(sizes), []
    H = sum(n*w*a*a for n, w, a in zip(sizes, weights, handle))
    for counts, mult in types:
        active, b = projection(counts, sizes, weights, handle, lower, upper)
        diag = cross = Q(0)
        for g, (n, w, h, k, a) in enumerate(zip(sizes, weights, handle, counts, active)):
            total = k*a + (n-k)*b
            totals[g] += mult*total/n
            stars[g] += Q(mult*k, n)
            diag += w*(k*a*a + (n-k)*b*b)
            cross += w*h*total
        assert diag == cross >= 0
        T += mult*diag
        if diag:
            rows.append((counts, active, b))
    M = sum(m for _, m in types)
    assert (M, stars) == expected
    t = max(stars)
    J = sum(n*w*x*x for n, w, x in zip(sizes, weights, totals))
    assert J*H >= T*T > 0
    # For each block the product is affine in overlap. Allow all independent
    # overlaps, even ones which cannot arise from the special indicators.
    for K, A, b in rows:
        for L, B, d in rows:
            dot = Q(0)
            can_be_disjoint = True
            for g, (n, w, k, l, a, c) in enumerate(zip(sizes, weights, K, L, A, B)):
                slope = w*(a-b)*(c-d) + (rho if g == 0 else 0)
                lo, hi = max(0, k+l-n), min(k, l)
                can_be_disjoint &= lo == 0
                dot += w*(n*b*d+k*(a-b)*d+l*(c-d)*b) + min(slope*lo, slope*hi)
            assert dot >= 0
            if can_be_disjoint:
                zero = sum(w*(n*b*d+k*(a-b)*d+l*(c-d)*b)
                           for n, w, k, l, a, c in zip(sizes, weights, K, L, A, B))
                assert zero == 0
    s = stars[0]
    den = T + rho*sizes[0]*s
    inc = rho*sizes[0]*s*s
    safe = (T*T/H + inc)/den - t
    score = (J + inc)/den - t
    print(name, "faces", M, "degrees", list(map(int, stars)), "ordered type pairs", len(rows)**2)
    print("  projection excess, repaired handle bound and actual excess (display only)")
    print(" ", *(float(x) for x in (T/H-t, safe, score)))
    return T/H-t, safe, score


def example22():
    assert gcd(16, 7) == 1 and comb(16, 7) == 16*715
    types = []
    for i in range(17):
        for j in range(4 if i <= 7 else 1):
            m = 4*comb(16, i) if j == 0 else comb(4, j)*(3*comb(16, i)-4640*(i == 7))
            types.append(((i, j, (0, 0, 2, 4)[j]), m))
    assert 2**17 + 14*sum(comb(16, i) for i in range(8)) == 499734
    assert 499734-14*4640 == 434774
    ordinary, bound, actual = check(
        "22", (16, 4, 4), (Q(78, 16), Q(49, 200), Q(1, 200)),
        (Q(16, 1170), Q(-100, 49), Q(50)), 7, 9, types, Q(1, 150),
        (1303170, [520510, 520513, 520513]))
    assert ordinary > Q(2366, 10000) and actual >= bound > Q(23, 100)


def balanced36():
    types = []
    for i in range(15):
        cap, long = (12, 20687) if i <= 6 else (8, 13735)
        short = 3 if i <= 1 else 1 if i <= 3 or 7 <= i <= 12 else 0
        repeated = comb(11, cap//2)
        assert gcd(22, cap) == 2 and 11*short <= repeated
        assert 22*long <= comb(22, cap)-repeated
        for j in range(cap+1):
            mult = comb(14, i)*(comb(22, j) if j < cap else 22*long+11*short)
            types.append(((i, j), mult))
    w = Q(146431, 10000)
    rho = Q(151, 5000)*w*(1+w)
    ordinary, bound, actual = check(
        "36", (14, 22), (w/14, Q(1, 22)), (Q(1239797, 10**6), -w), 5, 9,
        types, rho, (24586862915, [10300981212]*2))
    assert ordinary > 20 and actual > 14


if __name__ == "__main__":
    example22()
    balanced36()
