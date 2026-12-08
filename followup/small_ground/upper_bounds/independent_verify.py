#!/usr/bin/env python3
"""Independent exact audit of the 37-point H and 42-point theta-prime leads.

Uses blockwise binomial star counts, a general Mobius orbit count, normalized
one-auxiliary-coordinate Gram products, and binary-search rational clipping.
No floating point is used to decide feasibility or the score inequality.
"""

from fractions import Fraction as Q
from itertools import combinations_with_replacement
import json
from math import comb, gcd
from pathlib import Path


def mobius(x):
    sign = 1
    p = 2
    while p * p <= x:
        if x % p == 0:
            x //= p
            if x % p == 0:
                return 0
            sign = -sign
        p += 1
    return -sign if x > 1 else sign


def full_orbits(N, b):
    g = gcd(N, b)
    aperiodic = sum(mobius(d) * comb(N // d, b // d)
                   for d in range(1, g + 1) if g % d == 0)
    assert aperiodic % N == 0
    return aperiodic // N, comb(N, b) - aperiodic


def rational_sqrt_floor(rad, denominator=1000):
    """Return the largest a/denominator with (a/denominator)^2 <= rad."""
    assert rad >= 0
    target_numerator = rad.numerator * denominator**2
    target_denominator = rad.denominator
    lo, hi = 0, 1
    while hi**2 * target_denominator <= target_numerator:
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**2 * target_denominator <= target_numerator:
            lo = mid
        else:
            hi = mid
    assert lo**2 * target_denominator <= target_numerator < (lo + 1)**2 * target_denominator
    return Q(lo, denominator)


def verify(n, N, cut, low_max, high_full, K, w, nonnegative, margin):
    w = Q(w)
    v, s = 1 / (1 + w), w / (1 + w)
    boundary = high_full + 1
    assert 0 < boundary <= low_max < N
    capacity, short_words = full_orbits(N, boundary)
    assert 0 < K <= capacity

    # Independent blockwise counting, not a sum over all rank-type incidences.
    old_low_count = sum(comb(n, i) for i in range(cut + 1))
    old_high_count = 2**n - old_low_count
    old_low_star = sum(comb(n - 1, i) for i in range(cut))
    old_high_star = 2**(n - 1) - old_low_star
    tag_low_count = sum(comb(N, j) for j in range(low_max + 1))
    tag_high_base = sum(comb(N, j) for j in range(high_full + 1))
    tag_high_count = tag_high_base + N * K
    tag_low_star = sum(comb(N - 1, j) for j in range(low_max))
    tag_high_base_star = sum(comb(N - 1, j) for j in range(high_full))
    tag_high_star = tag_high_base_star + boundary * K
    total = old_low_count * tag_low_count + old_high_count * tag_high_count
    t_old = old_low_star * tag_low_count + old_high_star * tag_high_count
    t_tag = old_low_count * tag_low_star + old_high_count * tag_high_star
    t = max(t_old, t_tag)
    delta = old_high_star * N - old_high_count * boundary
    assert delta > 0
    balance_rhs = (old_low_count * tag_low_star + old_high_count * tag_high_base_star
                   - old_low_star * tag_low_count - old_high_star * tag_high_base)
    assert K == -(-balance_rhs // delta)
    assert 0 <= t_old - t_tag < delta

    low_layers = {j: comb(N, j) for j in range(low_max + 1)}
    high_layers = {j: comb(N, j) for j in range(high_full + 1)}
    high_layers[boundary] = N * K
    assert all(low_layers.get(j, 0) >= h for j, h in high_layers.items())
    rows = []
    score = Q(0)
    direct_total = direct_old_incidence = direct_tag_incidence = 0
    clipped = 0
    bounds = {}
    for i in range(n + 1):
        if nonnegative and 2 * i > n:
            rad = Q(n * (2 * i - n)) * (1 + w) / w
            bounds[i] = rational_sqrt_floor(rad)
        for j, hj in (low_layers if i <= cut else high_layers).items():
            mult = comb(n, i) * hj
            direct_total += mult
            direct_old_incidence += i * mult
            direct_tag_incidence += j * mult
            if i == 0 or j == 0:
                continue
            k = Q(N - j, j)
            beta = Q(i) if 2 * i <= n else Q(n - i) / k
            unconstrained_beta = beta
            if nonnegative and 2 * i > n:
                beta = min(Q(i), max(beta, i - bounds[i]))
                assert 0 <= i - beta <= bounds[i]
                clipped += beta != unconstrained_beta
            assert beta >= 0
            z = i + w * beta
            assert z > 0
            # Normalize the scalar coordinate to one; a=sqrt(v)A,b=sqrt(s)B.
            A, B = (1 + w) / z, (1 + w) * beta / z
            d = 1 + v * A**2 * i * (n - i) + s * B**2 * k
            f = 1 / d
            original_f = z**2 / (z**2 + (1 + w) * i * (n - i)
                                + w * (1 + w) * k * beta**2)
            assert 0 < f <= 1 and f == original_f
            if i == n:
                assert beta == 0 and f == 1
            elif 2 * i <= n:
                assert f == Q(i) / (v * n + s * i * (1 + k))
            else:
                optimum_q = v * Q(i, n - i) + s / k
                optimum_f = optimum_q / (1 + optimum_q)
                assert f <= optimum_f
                if beta == unconstrained_beta:
                    assert f == optimum_f
            score += mult * f
            rows.append((i, j, beta, A, B, f))
    assert direct_total == total
    assert direct_old_incidence == n * t_old
    assert direct_tag_incidence == N * t_tag

    pairs = disjoint_pairs = negative_minima = 0
    negative_example = None
    for (i, j, beta, A, B, _), (r, ell, gamma, AA, BB, _) in combinations_with_replacement(rows, 2):
        old_product, tag_product = v * A * AA, s * B * BB
        assert old_product >= 0 and tag_product >= 0
        constant = 1 - i * r * old_product - tag_product
        unscaled_correction = -w / (1 + w) * (i - beta) * (r - gamma)
        normalization = (1 + w) / ((i + w * beta) * (r + w * gamma))
        assert constant == normalization * unscaled_correction
        old_overlap = max(0, i + r - n)
        tag_overlap = max(0, j + ell - N)
        minimum = (constant + n * old_product * old_overlap
                   + tag_product * Q(N * tag_overlap, j * ell))
        if old_overlap == 0 and tag_overlap == 0:
            assert constant == minimum == 0
            disjoint_pairs += 1
        if nonnegative:
            assert minimum >= 0
        elif minimum < 0:
            negative_minima += 1
            if negative_example is None:
                negative_example = {
                    "types": [[i, j], [r, ell]],
                    "old_overlap": old_overlap,
                    "tag_overlap": tag_overlap,
                    "normalized_unscaled_kernel": str(minimum),
                }
        pairs += 1

    # The singleton-pair rank minor has a positive determinant after scaling.
    rank = n + N - 1
    singleton_minor = v**(n - 1) * s**(N - 1) * n**n * N**N
    assert singleton_minor > 0
    if not nonnegative:
        assert (n, N) == (15, 22)
        beta = Q(15 - 8, 22 - 1)
        actual_negative_kernel = 15 - Q(25, 26) * (8 - beta)**2
        assert actual_negative_kernel == Q(-9715, 234)
        assert negative_minima > 0
    assert score > t + margin
    excess = score - t
    # Record an exact six-decimal interval without decimal arithmetic.
    floor_scaled = (excess.numerator * 10**6) // excess.denominator
    assert Q(floor_scaled, 10**6) < excess < Q(floor_scaled + 1, 10**6)
    result = {
        "ground_elements": n + N,
        "old_points": n,
        "tag_points": N,
        "old_cutoff": cut,
        "low_tag_cutoff": low_max,
        "high_tag_full_cutoff": high_full,
        "high_tag_boundary": boundary,
        "selected_full_orbits": K,
        "available_full_orbits": capacity,
        "excluded_short_period_words": short_words,
        "old_low_faces": old_low_count,
        "old_high_faces": old_high_count,
        "old_low_star": old_low_star,
        "old_high_star": old_high_star,
        "tag_low_faces": tag_low_count,
        "tag_high_faces": tag_high_count,
        "tag_low_star": tag_low_star,
        "tag_high_star": tag_high_star,
        "faces_including_empty": total,
        "nonempty_graph_vertices": total - 1,
        "old_star": t_old,
        "tag_star": t_tag,
        "star_difference": t_old - t_tag,
        "star_difference_increment_per_boundary_orbit": delta,
        "w": str(w),
        "v": str(v),
        "s": str(s),
        "entrywise_nonnegative": nonnegative,
        "active_rank_types": len(rows),
        "unordered_rank_pairs": pairs,
        "rank_pairs_admitting_disjoint_faces": disjoint_pairs,
        "rank_pairs_with_negative_formal_minimum": negative_minima,
        "negative_example": negative_example,
        "clipped_rank_types": clipped,
        "clipping_bounds": {str(i): str(q) for i, q in bounds.items()},
        "exact_gram_rank": rank,
        "maximum_face_size": max(cut + low_max, n + boundary),
        "score_numerator": str(score.numerator),
        "score_denominator": str(score.denominator),
        "certified_absolute_margin": margin,
        "exact_excess_interval": [f"{floor_scaled}/10^6", f"{floor_scaled+1}/10^6"],
        "absolute_margin_decimal_display_only": float(excess),
        "relative_margin_decimal_display_only": float(excess / t),
    }
    return result


def main():
    cases = [verify(15, 22, 6, 11, 7, 1733, 25, False, 200000),
             verify(13, 29, 6, 16, 12, 499593, 7, True, 72000000)]
    assert cases[0]["faces_including_empty"] == 31646745326
    assert cases[0]["old_star"] == 12623462950 and cases[0]["tag_star"] == 12623454280
    assert cases[1]["faces_including_empty"] == 2258366910464
    assert cases[1]["old_star"] == 1001506450546 and cases[1]["tag_star"] == 1001506447360
    out = Path(__file__).with_name("independent_results.json")
    out.write_text(json.dumps({"verdict": "Both exact certificates independently verified", "cases": cases}, indent=2) + "\n")
    for case in cases:
        print(json.dumps({k: value for k, value in case.items()
                          if k not in {"score_numerator", "score_denominator"}}, indent=2))


if __name__ == "__main__":
    main()
