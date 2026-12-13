"""Exact checks for the 22-point construction and complete layers in main.tex.

Python 3.10+, standard library. Run python check_full_cube.py.
The proof for arbitrary n and r is in the paper. This checks the fixed input,
all row types on the 22-cube and the numerical inequalities by fractions.
"""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import comb, gcd

if not __debug__:
    raise SystemExit("Use ordinary Python without -O.")

w = (F(78, 16),) * 16 + (F(49, 200),) * 4 + (F(1, 200),) * 4
h = (F(16, 1170),) * 16 + (F(-100, 49),) * 4 + (F(50),) * 4
H = sum(y * x * x for y, x in zip(w, h))
assert H > 54


def row(i, mask):
    j = mask.bit_count()
    virtual = 0 if j < 2 else mask if j == 2 else 15
    active = ((1 << i) - 1) | (mask << 16) | (virtual << 20)
    on = [bool(active & (1 << k)) for k in range(24)]
    selected = [k for k in range(24) if on[k] == (i <= 7)]
    mass = sum(w[k] for k in selected)
    c = sum(w[k] * h[k] for k in selected) / mass if mass else F(0)
    a = h[0] - c if i <= 7 else h[0]
    b = c if i >= 9 else F(0)
    x = [(h[k] - c if i <= 7 else h[k]) if on[k] else b for k in range(24)]
    energy = sum(y * z * z for y, z in zip(w, x))
    assert energy == sum(y * z * t for y, z, t in zip(w, x, h))
    return a, b, x[16:], energy / H


rows = {(i, m): row(i, m) for i in range(17) for m in range(16)}
assert gcd(16, 7) == 1 and comb(16, 7) // 16 >= 290
faces = old = special = 0
gap_sum = F(0)
dimension_sum = 0
baseline = gain = loss = F(0)
for (i, m), (_, _, _, score) in rows.items():
    assert score + rows[16 - i, 15 ^ m][3] == 1
    if not m:
        count = 4 * comb(16, i)
    elif i <= 7 and m != 15:
        count = 3 * comb(16, i) - 290 * 16 * (i == 7)
    else:
        count = 0
    faces += count
    old += count * i
    special += count * (m & 1)
    gap_sum += count * score
    j = m.bit_count()
    k = (0, 0, 2, 4, 4)[j]
    dimension_sum += count * (i+j+k - (i <= 7 and i+j > 0) + (i >= 9))
    base = (i*w[0]*h[0]**2 + j*w[16]*h[16]**2 + k*w[20]*h[20]**2) / H
    baseline += count * base
    if i >= 9:
        gain += count * (score-base)
    elif i <= 7:
        loss += count * (base-score)

assert (faces, old, special) == (1303170, 16 * 520510, 520513)
assert gap_sum - special > F(2366, 10000)
assert F(dimension_sum, 24) == F(5725621, 12)
assert gap_sum == baseline + gain - loss
assert [round(v*10**6) for v in (gain, loss, special-baseline, gap_sum-special)] == [
    25649708, 25412282, 809, 236617]
q = 16 / (150 * H)
assert (F(2366, 10000) - 3 * q) / (1 + q) > F(23, 100)

# The actual special mask is retained. The old-coordinate product is affine
# in the count of shared old points, so the two endpoints suffice.
tested = 0
required = F(0)
for left, right in combinations_with_replacement(rows, 2):
    i, m = left
    k, n = right
    a, b, x, _ = rows[left]
    c, d, y, _ = rows[right]
    fixed = sum(s * u * v for s, u, v in zip(w[16:], x, y))
    for overlap in {max(0, i + k - 16), min(i, k)}:
        old_dot = (overlap * a * c + (i - overlap) * a * d
                   + (k - overlap) * b * c + (16 - i - k + overlap) * b * d)
        raw = fixed + w[0] * old_dot
        assert raw + F(overlap, 150) >= 0
        if not overlap and not m & n:
            assert raw == 0
        if overlap:
            required = max(required, -raw / overlap)
    tested += 1
assert tested == 37128
print(f"Verified {len(rows)} types and {tested} unordered pairs.")
print(f"Minimum common incidence weight {required} < 1/150.")
print("Complement, star, energy and strict margin checks passed.")
