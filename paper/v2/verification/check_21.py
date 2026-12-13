"""Exact checks of the two 21-point constructions. Python 3.10+, standard library.

Run python check_21.py with prime21_original_cuts.txt in the same directory.
The text file transcribes A and B from cuts.py in Nousphere thread 5, #7992,
Prime21Stronger.zip, one ordered list of eleven-bit masks per line. The compact
variant in the paper is generated below. No other input or solver is needed.
All comparisons are exact, including the bounds on the normalized objectives.
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import comb, lcm
from pathlib import Path

if not __debug__:
    raise RuntimeError("Use Python without -O or -OO.")


def rotations(m, n):
    return [((m << j) & ((1 << n)-1)) | (m >> (n-j)) for j in range(n)]


def compact_cuts():
    def orbits(*seeds):
        return {u for s in seeds for u in rotations(s, 9)}
    A = {(u << 2) | 3 for u in orbits(7, 11, 13, 73)}
    left = {u for u in range(512) if u.bit_count() == 5}
    left -= {62, 107, 143, 155, 199, 203, 279, 391, 403, 451}
    right = orbits(15, 23, 27, 29, 39, 43, 45) | set(rotations(204, 9)[:6])
    B = {u << 2 for u in left} | {(u << 2) | bit for u in right for bit in (1, 2)}
    return sorted(A), sorted(B)


def prime_base(A, B):
    assert len(A) == 30 and len(B) == 254 and len(set(A+B)) == 284
    assert all(0 <= x < 2048 and x.bit_count() == 5 for x in A+B)
    assert [sum((u >> j) & 1 for u in A+B) for j in range(11)] == [
        99, 99, 131, 130, 137, 137, 136, 138, 138, 137, 138]
    # Layout from least significant bit: old, Y, V, passive.
    cuts = {s | ((7 ^ (1 << (r % 3))) << 11) | (3 << 14) | (1 << 16)
            for r, s in enumerate(A)}
    cuts |= {s | (7 << 11) | (1 << (14 + r % 2)) | (1 << 16)
             for r, s in enumerate(B)}
    extras = {sum(1 << j for j in J) for J in
              [(0,1,2,3,4), (0,1,5,6,7), (0,1,8,9,10), (0,1,3,6,9)]}

    def allowed(x):
        i = (x & 2047).bit_count()
        j = ((x >> 11) & 7).bit_count()
        k = ((x >> 14) & 3).bit_count()
        p = x >> 16
        if i <= 5:
            return j+k <= 4
        if k <= 1:
            return j == 0 or (not p and j <= 2)
        missing = 2047 ^ (x & 2047)
        if p:
            return j == 0 and missing in extras
        return j == 0 and (i <= 7 or missing & 3 or missing & 12 == 12 or missing == 112)

    D = {x for x in range(1 << 17) if allowed(x)}
    assert len(cuts) == 284 and cuts <= D
    return D - cuts


def ordinary_base():
    orbits = {min(rotations(s, 13)) for s in range(8192) if s.bit_count() == 10}
    large = {u for m in sorted(orbits)[:13] for u in rotations(m, 13)}
    assert len(orbits) == 22 and len(large) == 169
    assert all(sum((u >> i) & 1 for u in large) == 130 for i in range(13))
    return {x for x in range(1 << 17)
            if ((x & 8191).bit_count() <= 6 and (x >> 13).bit_count() <= 2)
            or (x < 8192 and (x.bit_count() <= 9 or x in large))}


def tag(b):
    return (0, 0, b, 15)[b.bit_count()]


def overlaps():
    data = defaultdict(set)
    for b in range(15):
        assert tag(b).bit_count() == (0, 0, 2, 4)[b.bit_count()]
        for c in range(15):
            assert b & c or not (tag(b) & tag(c))
            data[b.bit_count(), c.bit_count()].add(
                ((b & c).bit_count(), (tag(b) & tag(c)).bit_count()))
    return data


def profiles(D, groups, stars):
    """Group by counts, also retaining the exact frequency of each point."""
    by_type = defaultdict(lambda: [0]*18)
    degrees = [0]*17
    for x in range(1 << 17):
        n = tuple((x & mask).bit_count() for mask in groups)
        allowed = x in D
        rec = by_type[n, allowed]
        rec[17] += 1
        u = x
        while u:
            bit = u & -u
            if allowed:
                assert x ^ bit in D
            j = bit.bit_length()-1
            rec[j] += 1
            degrees[j] += 15 if allowed else 1
            u ^= bit
    assert degrees + [7*len(D)]*4 == stars
    for (n, allowed), freq in by_type.items():
        for b in range(4 if allowed else 1):
            yield n + (b, (0, 0, 2, 4)[b]), freq, comb(4, b)


def projection(n, sizes, weights, h, low):
    counts = n if low else tuple(g-k for g, k in zip(sizes, n))
    den = sum(w*k for w, k in zip(weights, counts))
    mu = sum(w*k*a for w, k, a in zip(weights, counts, h))/den if den else Q(0)
    if low:
        active = [a-mu for a in h]
        assert sum(w*k*a for w, k, a in zip(weights, n, active)) == 0
        return active, Q(0)
    return list(h), mu


def ordinary():
    D = ordinary_base()
    assert 2**17 + 14*len(D) == 816274
    t = 342601
    stars = [342554]*13 + [294912]*4 + [t]*4
    sizes = (13, 4, 4, 4)
    w = (Q(90,13), Q(11,4), Q(81,400), Q(19,400))
    h = (Q(23,2000), Q(-7,2200), Q(-994,405), Q(494,95))
    norm = sum(g*v*a*a for g, v, a in zip(sizes, w, h))
    trace = 0
    totals = [Q(0)]*4
    # Disjoint supports and the low-row zero sum give all disjoint zeros.
    # Two high rows would require at least 2*7 old points to be disjoint.
    assert 2*7 > sizes[0] and min(w) > 0
    for n, freq, copies in profiles(D, (8191, 15 << 13), stars):
        a, o = projection(n, sizes, w, h, n[0] <= 6)
        sq = sum(v*(k*y*y+(g-k)*o*o) for v,k,y,g in zip(w,n,a,sizes))
        assert sq == sum(v*z*(k*y+(g-k)*o) for v,z,k,y,g in zip(w,h,n,a,sizes))
        trace += copies*freq[17]*sq
        for j, (k, g) in enumerate(zip(n, sizes)):
            totals[j] += copies*freq[17]*(k*a[j]+(g-k)*o)
    gap = trace/norm - t
    # Cyclic symmetry on old points and separate permutation symmetries on
    # the two remaining parts make column sums constant in each group.
    full = sum(v*x*x/g for v,x,g in zip(w,totals,sizes))/trace - t
    assert full >= gap > Q(27, 100)
    # Two low rows sharing just their auxiliary point have negative product.
    a = projection((6,1,0,0), sizes, w, h, True)[0][1]
    b = projection((0,1,1,0), sizes, w, h, True)[0][1]
    assert w[1]*a*b == Q(-544181679, 85480780000)
    print("Ordinary: 816274 faces, stars 342554/294912/342601, handle gap",
          float(gap), "full gap", float(full))


N = (9, 2, 3, 2, 4, 4)
W = (Q(66424,11000), Q(63707,11000), Q(13545,3000), Q(7256,2000),
     Q(999760,4000000), Q(240,4000000))
WH = (Q(1068502,11000000), Q(1061726,11000000), Q(-3807,300000),
      Q(-292,20000), Q(-497339,1000000), Q(247339,1000000))
H = tuple(v/w for v, w in zip(WH, W))
R = tuple(Q(v, 10**6) for v in (10605, 10496, 6875, 7330, 10000, 0))
# The last zero denotes an absent repair block. No coordinate is attached to p.
assert min(W) > 0 and min(R[:-1]) > 0 and 2*6 > sum(N[:2])


def prime_row(n):
    i, u, b = sum(n[:2]), sum(n[2:4]), n[4]
    a, o = projection(n, N, W, H, i <= 5)
    if i == 6 and b == 0 and u in (0, 5):
        da, dy, do = (2721, 0, 1889) if u == 0 else (1648, 2741, 3783)
        a = [y-Q(d, 10**7) for y, d in zip(a, (da, da, dy, dy, 0, 0))]
        o += Q(do, 10**7)
    repair = [Q(1)]*5 + [Q(0)]
    if i == 0 and u == 1:
        if n[2]:
            repair[2] = Q((10000, 11365, 10841, 10367)[b], 10000)
        else:
            repair[3] = Q((10000, 11483, 10823, 10240)[b], 10000)
    return a, o, repair


def audit(row_types, special):
    """Clear denominators per row. Check the least dot product for each
    realizable special overlap, allowing all nonspecial overlaps in range.
    Relaxing the nonspecial restrictions can only decrease the minimum."""
    scale = lcm(*(x.denominator for x in W+R))
    w, r = [[int(x*scale) for x in weights] for weights in (W, R)]
    total = sum(v*g for v, g in zip(w, N))
    rows = []
    for n in row_types:
        a, o, repair = prime_row(n)
        L = lcm(*(x.denominator for x in a+[o]+repair))
        d = [int((v-o)*L) for v in a]
        inc = [int(v*L) for v in repair]
        cross = sum(v*k*y for v,k,y in zip(w,n,d))
        rows.append((n, int(o*L), d, inc, cross))
    tested = 0
    for (n,o,d,h,x), (m,p,e,j,y) in combinations_with_replacement(rows, 2):
        base = total*o*p + p*x + o*y
        if all(k+l <= g for k,l,g in zip(n,m,N)):
            assert base == 0
        c = [v*a*b + f*s*t for v,a,b,f,s,t in zip(w,d,e,r,h,j)]
        for i in range(4):
            lo, hi = max(0,n[i]+m[i]-N[i]), min(n[i],m[i])
            base += min(c[i]*lo, c[i]*hi)
        for z, zz in special[n[4],m[4]]:
            assert base + c[4]*z + c[5]*zz >= 0, (n,m,z,zz)
            tested += 1
    assert tested == 1037686
    print("Both prime variants:", len(rows), "types,", tested, "overlap checks passed")


def prime(label, cuts):
    D = prime_base(*cuts)
    assert len(D) == 88687 and 2**17 + 14*len(D) == 1372690
    t = 620809
    stars = [620804]*16 + [549040] + [t]*4
    groups = (2044, 3, 7 << 11, 3 << 14)
    bands = [[j for j in range(16) if g >> j & 1] for g in groups]
    assert tuple(map(len, bands)) == N[:4]
    sums = [[Q(0)]*g for g in N]
    repair_sums = [[Q(0)]*g for g in N]
    mult = defaultdict(int)
    trace = 0
    for n, freq, copies in profiles(D, groups, stars):
        a, o, repair = prime_row(n)
        M = freq[17]*copies
        mult[n] += M
        for i, (k,g) in enumerate(zip(n,N)):
            trace += M*(W[i]*(k*a[i]**2 + (g-k)*o**2) + R[i]*k*repair[i]**2)
            # Special and indicator columns are uniform at each rank.
            if i < 4:
                hits = [freq[j]*copies for j in bands[i]]
            else:
                assert M*k % g == 0
                hits = [M*k//g]*g
            assert sum(hits) == M*k
            for j, f in enumerate(hits):
                sums[i][j] += f*a[i] + (M-f)*o
                repair_sums[i][j] += f*repair[i]
    assert sum(mult.values()) == 1372690 and len(mult) == 1164 and trace > 0
    pairs = list(zip(W+R, sums+repair_sums))
    exact = sum(v*sum(x*x for x in band) for v, band in pairs)/trace - t
    lower = sum(v*sum(band)**2/len(band) for v, band in pairs)/trace - t
    assert exact >= lower > Q(438, 10**9)
    assert exact > Q(439, 10**9)
    print(label, "1372690 faces, stars 620804/549040/620809, trace", float(trace),
          "grouped gap", float(lower), "full gap", float(exact), flush=True)
    return mult


if __name__ == "__main__":
    special = overlaps()
    ordinary()
    compact = prime("Prime, compact:", compact_cuts())
    path = Path(__file__).with_name("prime21_original_cuts.txt")
    original = prime("Prime, original:", [list(map(int, line.split()))
                                          for line in path.read_text().splitlines()])
    assert original == compact
    audit(compact, special)
