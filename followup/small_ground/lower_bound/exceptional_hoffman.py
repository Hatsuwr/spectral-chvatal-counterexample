#!/usr/bin/env python3
"""Exact replay of the six-point exception and direct rational Hoffman matrix.

The seven dual orbit coefficients are from Tern's forum-2430 certificate,
independently replayed by Rook in forum 2431. This script adds the direct
Hoffman conversion, all exact support/row/eigenvalue checks, and a portable
integer matrix export. It uses only Python's standard library.
"""
from fractions import Fraction
from itertools import combinations, permutations
from pathlib import Path
import json


FACETS = (7, 11, 21, 26, 28, 38, 41, 44, 49, 50)
FACES = [x for x in range(64) if any(x & f == x for f in FACETS)]
VERTICES = [x for x in FACES if x]
OUR_MASK = int("111053f035f777f", 16)


def image(p, x):
    return sum(1 << p[i] for i in range(6) if x >> i & 1)


def matrix_vector(a, v):
    return [sum(x * y for x, y in zip(row, v)) for row in a]


def exact_psd_pivots(a):
    """Symmetric exact Schur elimination; a zero pivot needs a zero row."""
    b = [[Fraction(x) for x in row] for row in a]
    pivots = []
    for i in range(len(b)):
        p = b[i][i]
        assert p >= 0, (i, p)
        pivots.append(p)
        if p == 0:
            assert all(b[i][j] == 0 for j in range(i, len(b)))
            continue
        for j in range(i + 1, len(b)):
            for k in range(i + 1, len(b)):
                b[j][k] -= b[j][i] * b[i][k] / p
    return pivots


def main():
    assert len(FACES) == 32 and len(VERTICES) == 31
    degrees = [sum(bool(x & (1 << i)) for x in VERTICES) for i in range(6)]
    assert degrees == [11] * 6
    family = set(FACES)
    stabilizer = []
    orbit = set()
    mapping = None
    for p in permutations(range(6)):
        permuted = {image(p, x) for x in family}
        mask = sum(1 << x for x in permuted)
        orbit.add(mask)
        if permuted == family:
            stabilizer.append(p)
        if mask == OUR_MASK and mapping is None:
            mapping = p
    assert len(orbit) == 12 and len(stabilizer) == 60 and mapping is not None

    # Coefficients are 2Y, avoiding rational arithmetic in matrix construction.
    twice_y = {}
    seeds = ((1, 2, 4), (1, 6, -3), (1, 12, 6), (1, 26, 4),
             (3, 12, -1), (3, 20, 4), (3, 28, 9))
    for a, b, value in seeds:
        pairs = {tuple(sorted((image(p, a), image(p, b)))) for p in stabilizer}
        assert all(x != y and not (x & y) for x, y in pairs)
        assert not (pairs & twice_y.keys())
        twice_y.update({edge: value for edge in pairs})
    assert twice_y.keys() == {
        (x, y) for x, y in combinations(VERTICES, 2) if not (x & y)
    }

    # Q=2S, where S=11I-J+Y is the nonempty-face dual matrix.
    q = [[(22 if x == y else 0) - 2 + twice_y.get(tuple(sorted((x, y))), 0)
          for y in VERTICES] for x in VERTICES]
    assert q == [list(row) for row in zip(*q)]
    pivots = exact_psd_pivots(q)
    assert sum(p > 0 for p in pivots) == 25
    for point in range(6):
        star = [int(bool(x & (1 << point))) for x in VERTICES]
        assert matrix_vector(q, star) == [0] * 31

    # Put the empty face last. Q_ext=TQT^T, T=[I;-1^T], is PSD.
    sums = [sum(row) for row in q]
    q_ext = [row + [-s] for row, s in zip(q, sums)]
    q_ext.append([-s for s in sums] + [sum(sums)])
    two_b = [[q_ext[i][j] + 2 for j in range(32)] for i in range(32)]
    assert all(sum(row) == 64 for row in two_b)
    b_pivots = exact_psd_pivots(two_b)
    assert sum(p > 0 for p in b_pivots) == 26

    # W=(B-11I)/21. Export its integer numerator over denominator42.
    w_num = [[two_b[i][j] - (22 if i == j else 0)
              for j in range(32)] for i in range(32)]
    order = VERTICES + [0]
    assert all(sum(row) == 42 for row in w_num)
    for i, x in enumerate(order):
        for j, y in enumerate(order):
            if x & y:
                assert w_num[i][j] == 0
    assert w_num == [list(row) for row in zip(*w_num)]
    # A difference of two equal-size stars is a nonzero B-kernel vector.
    kernel = [int(bool(x & 1)) - int(bool(x & 2)) for x in order]
    assert any(kernel)
    assert matrix_vector(two_b, kernel) == [0] * 32
    assert matrix_vector(w_num, kernel) == [-22 * x for x in kernel]
    # W+11/21 I is PSD by the checked two_b. Thus lambda_min=-11/21
    # exactly, and the constant-row-sum Hoffman expression is exactly11.
    eigenvalue = Fraction(-11, 21)
    assert Fraction(32) * (-eigenvalue) / (1 - eigenvalue) == 11

    output = {
        "description": "Exact six-point exceptional downset Hoffman matrix",
        "source_posts": [2430, 2431],
        "facets_as_binary_masks": FACETS,
        "face_order": order,
        "matrix_numerator": w_num,
        "matrix_denominator": 42,
        "row_sum": 1,
        "least_eigenvalue": "-11/21",
        "hoffman_value": 11,
        "least_eigenvector": kernel,
        "twice_dual_positive_schur_pivots": [str(p) for p in pivots if p],
        "twice_dual_zero_pivots": sum(p == 0 for p in pivots),
        "twice_gram_positive_schur_pivots": [str(p) for p in b_pivots if p],
        "twice_gram_zero_pivots": sum(p == 0 for p in b_pivots),
        "peer_to_enumeration_permutation_one_based": [x + 1 for x in mapping],
        "exception_orbit_masks_hex": [f"{x:016x}" for x in sorted(orbit)],
    }
    path = Path(__file__).with_name("exceptional_hoffman_matrix.json")
    path.write_text(json.dumps(output, indent=2) + "\n")
    print("Exact dual: 25 positive, 6 zero Schur pivots.")
    print("Exact 2B: 26 positive, 6 zero Schur pivots.")
    print("Direct W: rational denominator42; row sum1; correct disjointness support;")
    print("least eigenvalue=-11/21; Hoffman value=11; all checks exact.")
    print("Exception orbit12; representative mapped by", output["peer_to_enumeration_permutation_one_based"])
    print("Matrix saved to", path.name)


if __name__ == "__main__":
    main()
