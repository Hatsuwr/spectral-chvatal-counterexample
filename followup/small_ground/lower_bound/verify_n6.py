#!/usr/bin/env python3
"""Independently check the six-point coverage, partitions, and exact SDP dual.

Uses antichains to enumerate five-point downsets, then validates the supplied
CSV certificates.  Builds the exceptional PSD matrix from automorphism orbits
and checks an exact rational LDL factorization in reversed face order.
"""

import csv
from fractions import Fraction as Q
import hashlib
from itertools import permutations
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
INPUT = HERE / "certificates.csv"
OUT = HERE / "audit_output"


def faces(family):
    result = []
    while family:
        bit = family & -family
        result.append(bit.bit_length() - 1)
        family ^= bit
    return result


def antichain_downsets(n):
    """Each antichain is the unique collection of maximal faces of a downset."""
    m = 1 << n
    lower = [sum(1 << v for v in range(m) if v & u == v) for u in range(m)]
    comparable = [sum(1 << v for v in range(m)
                      if v & u == v or v & u == u) for u in range(m)]
    answer = []

    def visit(candidates, family):
        answer.append(family)
        while candidates:
            bit = candidates & -candidates
            candidates ^= bit
            u = bit.bit_length() - 1
            visit(candidates & ~comparable[u], family | lower[u])

    visit((1 << m) - 1, 0)
    assert len(answer) == len(set(answer))
    return sorted(answer)


def maps(n):
    return [[sum(1 << p[i] for i in range(n) if face & (1 << i))
             for face in range(1 << n)] for p in permutations(range(n))]


def transform(family, mapping):
    return sum(1 << mapping[face] for face in faces(family))


def exact_ldl(matrix):
    """Return an exact congruence M=L D L^T; zero pivots need zero residual row."""
    n = len(matrix)
    L = [[Q(int(i == j)) for j in range(n)] for i in range(n)]
    D = [Q(0) for _ in range(n)]
    for j in range(n):
        D[j] = matrix[j][j] - sum(L[j][r] ** 2 * D[r] for r in range(j))
        assert D[j] >= 0, "negative LDL pivot"
        for i in range(j + 1, n):
            value = matrix[i][j] - sum(L[i][r] * L[j][r] * D[r]
                                       for r in range(j))
            if D[j]:
                L[i][j] = value / D[j]
            else:
                assert value == 0, "nonzero residual at zero pivot"
    for i in range(n):
        for j in range(n):
            assert matrix[i][j] == sum(L[i][r] * D[r] * L[j][r]
                                       for r in range(min(i, j) + 1))
    return L, D


def check_residual(missing):
    facets = [7, 11, 21, 26, 28, 38, 41, 44, 49, 50]
    f = sum(1 << s for s in range(64) if any(s & a == s for a in facets))
    pmaps = maps(6)
    orbit = {transform(f, p) for p in pmaps}
    stabilizer = [p for p in pmaps if transform(f, p) == f]
    assert len(orbit) == 12 and len(stabilizer) == 60
    assert len(missing) == 1 and missing <= orbit
    # Reversed face order deliberately differs from both published verifiers.
    V = list(reversed(faces(f & ~1)))
    assert len(V) == 31
    sizes = [sum(bool(v & (1 << i)) for v in V) for i in range(6)]
    assert sizes == [11] * 6
    pair_values = [(1, 2, Q(2)), (1, 6, Q(-3, 2)), (1, 12, Q(3)),
                   (1, 26, Q(2)), (3, 12, Q(-1, 2)), (3, 20, Q(2)),
                   (3, 28, Q(9, 2))]
    weights = {}
    orbit_sizes = []
    for a, b, weight in pair_values:
        pairs = {tuple(sorted((p[a], p[b]))) for p in stabilizer}
        assert pairs.isdisjoint(weights)
        assert all(x in V and y in V and x != y and x & y == 0 for x, y in pairs)
        weights.update({pair: weight for pair in pairs})
        orbit_sizes.append(len(pairs))
    all_edges = {tuple(sorted((x, y))) for x in V for y in V if x < y and not x & y}
    assert set(weights) == all_edges
    S = [[Q(11 * int(x == y) - 1) + weights.get(tuple(sorted((x, y))), Q(0))
          for y in V] for x in V]
    assert all(S[i][j] == S[j][i] for i in range(31) for j in range(31))
    for i in range(6):
        star = [int(bool(v & (1 << i))) for v in V]
        assert all(sum(row[j] * star[j] for j in range(31)) == 0 for row in S)
    L, D = exact_ldl(S)
    assert sum(x > 0 for x in D) == 25
    # Direct lift to the graph with the universal looped empty-set vertex.
    # B=J_32+T S T^T, where T has first row -1 and remaining rows I_31.
    row_sums = [sum(row) for row in S]
    B = [[Q(1) + sum(row_sums)] + [1 - x for x in row_sums]]
    B += [[1 - row_sums[i]] + [1 + S[i][j] for j in range(31)]
          for i in range(31)]
    assert all(sum(row) == 32 for row in B)
    M = [[(B[i][j] - 11 * int(i == j)) / 21 for j in range(32)]
         for i in range(32)]
    assert all(sum(row) == 1 for row in M)
    for i, a in enumerate(V, 1):
        assert M[i][i] == 0
        for j, b in enumerate(V, 1):
            if a & b:
                assert M[i][j] == 0
    # Exact lower bound for the fractional clique cover, and matching cover.
    # The only nonempty face sizes are 1,2,3 and no two facets are disjoint.
    assert all(a & b for a in facets for b in facets)
    assert [sum(v.bit_count() == r for v in V) for r in (1, 2, 3)] == [6, 15, 10]
    # Ground-point partitions into three pairs (15 rows, each weight 1/9).
    matching_rows = set()
    for p in permutations(range(6)):
        row = tuple(sorted((1 << p[i]) | (1 << p[i + 1]) for i in (0, 2, 4)))
        matching_rows.add(row)
    assert len(matching_rows) == 15
    fractional_rows = [(row, Q(1, 9)) for row in matching_rows]
    for triangle in facets:
        complement = 63 ^ triangle
        for single in (1 << i for i in range(6) if complement & (1 << i)):
            fractional_rows.append(((triangle, complement ^ single, single), Q(1, 3)))
    assert len(fractional_rows) == 45
    assert sum(weight for _, weight in fractional_rows) == Q(35, 3)
    for row, _ in fractional_rows:
        assert all(v in V for v in row)
        assert sum(row) == 63
        assert all(not a & b for k, a in enumerate(row) for b in row[k + 1:])
    assert all(sum(weight for row, weight in fractional_rows if v in row) >= 1 for v in V)
    # Feasible fractional independent-set weights: 0,1/3,2/3 by face size.
    assert sum(Q(v.bit_count() - 1, 3) for v in V) == Q(35, 3)
    proof = {
        "facets": facets,
        "family_hex": format(f, "x"),
        "missing_csv_family_hex": [format(x, "x") for x in sorted(missing)],
        "orbit_size": len(orbit),
        "automorphism_group_size": len(stabilizer),
        "nonempty_faces": len(V),
        "star_sizes": sizes,
        "edge_orbit_sizes": orbit_sizes,
        "dual_face_order": V,
        "dual_matrix": [[str(x) for x in row] for row in S],
        "ldl_diagonal": [str(x) for x in D],
        "ldl_positive_pivots": sum(x > 0 for x in D),
        "ldl_zero_pivots": sum(x == 0 for x in D),
        "hoffman_least_eigenvalue": "-11/21",
        "hoffman_value": 11,
        "fractional_clique_cover_value": "35/3",
    }
    (OUT / "n6_residual_exact_certificate.json").write_text(json.dumps(proof, indent=2) + "\n")
    return {key: value for key, value in proof.items()
            if key not in {"dual_face_order", "dual_matrix", "ldl_diagonal"}}


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    ds = antichain_downsets(5)
    assert len(ds) == 7581
    seen = set()
    reps = {}
    five_maps = maps(5)
    for lo in ds:
        if lo in seen:
            continue
        orbit = {transform(lo, p) for p in five_maps}
        assert orbit.isdisjoint(seen)
        seen.update(orbit)
        reps[lo] = len(orbit)
    assert seen == set(ds) and len(reps) == 210
    expected = {lo | (hi << 32) for lo in reps for hi in ds if hi & lo == hi}
    degree = {d: [sum(bool(v & (1 << i)) for v in faces(d)) for i in range(5)] for d in ds}
    observed = set()
    weighted = 0
    with INPUT.open(newline="") as src:
        for row in csv.DictReader(src):
            family = int(row["family_hex"], 16)
            assert family in expected and family not in observed
            observed.add(family)
            lo, hi = family & ((1 << 32) - 1), family >> 32
            weighted += reps[lo]
            star_sizes = [a + b for a, b in zip(degree[lo], degree[hi])] + [hi.bit_count()]
            t = max(star_sizes)
            assert t == int(row["k"])
            assignment = list(map(int, row["colors_in_ascending_face_order"].split()))
            V = faces(family & ~1)
            assert len(assignment) == len(V)
            unions = [0] * t
            used_colors = set()
            for face, color in zip(V, assignment):
                assert 0 <= color < t
                assert not (unions[color] & face), "same class has intersecting faces"
                unions[color] |= face
                used_colors.add(color)
            assert len(used_colors) == t
    missing = expected - observed
    residual = check_residual(missing)
    weighted_missing = sum(reps[f & ((1 << 32) - 1)] for f in missing)
    result = {
        "n5_downsets_from_antichains": len(ds),
        "n5_permutation_orbits": len(reps),
        "expected_n6_representative_pairs": len(expected),
        "csv_partitions_verified": len(observed),
        "missing_partition_pairs": len(missing),
        "weighted_labeled_cases_with_partition": weighted,
        "weighted_labeled_residual_cases": weighted_missing,
        "weighted_labeled_cases_total": weighted + weighted_missing,
        "residual": residual,
        "input_csv_sha256": hashlib.sha256(INPUT.read_bytes()).hexdigest(),
        "verdict": "No spectral Chvatal H counterexample on a ground set of size at most six",
    }
    (OUT / "n6_audit_results.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
