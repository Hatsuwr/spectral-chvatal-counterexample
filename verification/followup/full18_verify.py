"""Independent exact replay of the fixed 15+74 full-18 obstruction.

Uses the supplied rational tangent certificate data. This implementation
independently enumerates all base masks,
counts completed stars by convolution, and uses an LDL^T quadratic maximum
certificate instead of the supplied verifier's Gaussian solve.

Scope: fixed ring base and centered uniform-marker tag ansatz; arbitrary
real y_6,...,y_10 and every epsilon>0.  This is not a global 89-point bound.
Python standard library only.  All decisions use integers or Fractions.
"""

from fractions import Fraction as F
from math import comb
from pathlib import Path
from hashlib import sha256

N, n, r, t, m = 74, 11, 18, 3280, 8030
LOW = {0, 1, 2, 4, 6, 8, 10, 12, 14}
HIGH = {0, 1}


def C(a, b):
    return comb(a, b) if 0 <= b <= a else 0


def cutoff_count(a, upper):
    return sum(C(a, j) for j in range(max(0, min(a, upper) + 1)))


# Enumerate actual 15-bit faces, independent of the source's rank formula.
base = []
rank_count = [0] * 16
old_star_rank = [0] * 16
stars = [0] * 15
active_weights = [0] * 12
for mask in range(1 << 15):
    old, helper = mask & ((1 << 11) - 1), mask >> 11
    old_rank = old.bit_count()
    if helper not in (LOW if old_rank <= 4 else HIGH):
        continue
    base.append(mask)
    size = mask.bit_count()
    rank_count[size] += 1
    old_star_rank[size] += mask & 1
    active_weights[old_rank] += 1
    for i in range(15):
        stars[i] += (mask >> i) & 1

assert len(base) == m
assert stars == [t] * 11 + [2048, 2248, 2248, 2248]
assert max(mask.bit_count() for mask in base) == 12
assert active_weights == [C(11, j) * (9 if j <= 4 else 2)
                          for j in range(12)]
assert sum(active_weights[1:11]) == 8019

# A full rank-18 star on 89 points and its exact missing-old-face count.
full_star = cutoff_count(88, 17)
old_missing = full_star - sum(
    count * cutoff_count(N, r - size)
    for size, count in enumerate(old_star_rank))
assert old_missing == 94276703012881519

# Each cutoff vertex: (P, incidence Q, reciprocal sum R, old O, average T).
# O,T are counted by taking the original star plus all rank<=18 faces,
# subtracting the product faces already present.  There is no borrowing
# of the supplied H/B/U formulas or its precomputed value of I_18.
cutoffs = []
for k in range(N + 1):
    M = cutoff_count(N, k)
    P = M - 1
    Q = sum(j * C(N, j) for j in range(1, k + 1))
    R = sum((F((N - j) * C(N, j), j)
             for j in range(1, k + 1)), F(0))
    O = t * M + full_star - sum(
        count * cutoff_count(N, min(k, r - size))
        for size, count in enumerate(old_star_rank))
    T = m * cutoff_count(N - 1, k - 1) + full_star - sum(
        count * cutoff_count(N - 1, min(k - 1, r - 1 - size))
        for size, count in enumerate(rank_count))
    assert N * cutoff_count(N - 1, k - 1) == Q
    cutoffs.append(tuple(map(F, (P, Q, R, O, T))))

zero = [i for i, v in enumerate(cutoffs) if v[3] == v[4]]
positive = [i for i, v in enumerate(cutoffs) if v[3] > v[4]]
negative = [i for i, v in enumerate(cutoffs) if v[3] < v[4]]
assert zero == list(range(7))
assert positive == list(range(7, 32))
assert negative == list(range(32, 75))

vertices = {(i,): v for i, v in enumerate(cutoffs)}
for i in positive:
    for j in negative:
        a, b = cutoffs[i], cutoffs[j]
        ga, gb = a[3] - a[4], b[3] - b[4]
        lam = -gb / (ga - gb)
        assert 0 < lam < 1
        v = tuple(lam * x + (1 - lam) * y for x, y in zip(a, b))
        assert v[3] == v[4]
        vertices[i, j] = v
assert len(vertices) == 75 + 25 * 43 == 1150

# Tangents are the only imported proof-certificate data.
tangent_path = Path(__file__).with_name("full18_tangents.tsv")
data = tangent_path.read_bytes()
tangents = {}
for line in data.decode().splitlines()[1:]:
    name, values = line.split("\t")
    key = tuple(map(int, name.split(",")))
    assert key not in tangents
    p = list(map(F, values.split(",")))
    assert len(p) == 10 and p[:5] == list(map(F, range(1, 6)))
    tangents[key] = p


def elementary_bound(s, kappa):
    """Exact unrestricted maximum of the coefficient F(y)."""
    sk = s * kappa
    result = F(0)
    for j in range(1, 11):
        w, h = active_weights[j], n * t - s * j
        result += w * (h * j - sk * j * j if j <= 5
                       else h * h / sk - h * j)
    return result


def quadratic_bound(s, kappa, p):
    """Maximize a rational tangent quadratic by a reconstructed LDL^T."""
    c, sk = s * (1 + kappa), s * kappa
    low_linear = sum(F(active_weights[j] * j, 2) for j in range(1, 6))
    low_quadratic = sum(F(active_weights[j] * j * j, 4)
                        for j in range(1, 6))
    uw = active_weights[6:11]
    H = [[F(0)] * 6 for _ in range(6)]
    H[0][0] = c * low_quadratic - low_linear**2
    for i, w in enumerate(uw, 1):
        H[0][i] = H[i][0] = -low_linear * w
        for j, z in enumerate(uw, 1):
            H[i][j] = (c * w if i == j else 0) - w * z
    b = [sum(active_weights[j] * ((n * t - s * j) * j - sk * j * j)
             for j in range(1, 6))
         + sk * sum(active_weights[j] * (p[j - 1]**2 - j * p[j - 1])
                    for j in range(6, 11))]
    b += [2 * active_weights[j] * (n * t - s * j - sk * p[j - 1])
          for j in range(6, 11)]

    lower = [[F(int(i == j)) for j in range(6)] for i in range(6)]
    diagonal = []
    for i in range(6):
        d = H[i][i] - sum(lower[i][q]**2 * diagonal[q]
                          for q in range(i))
        assert d > 0
        diagonal.append(d)
        for j in range(i + 1, 6):
            lower[j][i] = (H[j][i] - sum(
                lower[j][q] * lower[i][q] * diagonal[q]
                for q in range(i))) / d
    for i in range(6):
        for j in range(6):
            assert H[i][j] == sum(lower[i][q] * diagonal[q] * lower[j][q]
                                  for q in range(6))

    # If H=L D L^T, b^T H^{-1}b = sum((L^{-1}b)_i^2 / D_i).
    transformed = []
    for i in range(6):
        transformed.append(b[i] - sum(lower[i][q] * transformed[q]
                                      for q in range(i)))
    value = -(s - t) * n * n * t + sum(
        x * x / d for x, d in zip(transformed, diagonal)) / 4
    return value


pruned, surviving, empty = [], [], []
for key, (P, Q, R, O, T) in vertices.items():
    if P == 0:
        assert key == (0,) and Q == R == 0 and O == T == full_star > 0
        empty.append(key)
        continue
    s, kappa = max(O, T) / P, R / P
    assert s > t and kappa > 0 and s * (1 + kappa) >= m
    if elementary_bound(s, kappa) <= 0:
        pruned.append(key)
        continue
    p = tangents.pop(key)
    value = quadratic_bound(s, kappa, p)
    assert value < -8
    surviving.append((value, key))

assert not tangents
assert len(empty) == 1 and len(pruned) == 1104 and len(surviving) == 45
expected_survivors = {(30, 32), (31, 32)} | {(i,) for i in range(32, 75)}
assert {key for value, key in surviving} == expected_survivors
worst, worst_key = max(surviving)
assert worst_key == (31, 32)

print("PASS: independent 8030-mask base enumeration and completed-star convolution")
print("base rank counts =", rank_count)
print("fixed old-point rank counts =", old_star_rank)
print("full rank-18 star =", full_star)
print("missing old-star count =", old_missing)
print("cutoff sign counts =", len(zero), len(positive), len(negative))
print("clipped vertices =", len(vertices))
print("empty / elementary failures / tangent certificates =",
      len(empty), len(pruned), len(surviving))
print("PASS: all 270 LDL pivots positive, all 45 exact maxima < -8")
print("least negative tangent bound occurs at", worst_key)
print("tangent data sha256 =", sha256(data).hexdigest())
print("Scope: fixed 15+74 centered uniform-marker matched-pair construction;")
print("all real upper ordinates y6..y10 and every epsilon>0; no global bound.")
