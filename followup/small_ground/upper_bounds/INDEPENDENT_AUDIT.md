# Independent exact audit: 37-point H and 42-point theta-prime certificates

## Verdict and scope

Both constructions in the supplied handoff pass independent exact arithmetic
verification and the associated rank-to-matrix reduction. The 37-point
certificate is PSD and satisfies every disjointness zero, with objective
strictly above the maximum star. The 42-point certificate additionally has
every entry nonnegative.

Combined with the separately verified exclusion through six points, these give

$$
7\le n_{\min,H}\le37,
\qquad
7\le n_{\min,\vartheta'}\le42.
$$

Neither minimum is determined. The 37-point witness has negative entries, so
that witness establishes an H counterexample without establishing a
theta-prime gap. This does not rule out a different nonnegative witness on
the same 37-point family.

The handoff's lower bound through five points is superseded by the separate
six-point audit; its new upper bounds do not themselves establish a lower
bound.

## Family definitions and complete orbit counts

Both families have an old block and a tag block. Old ranks at most c use a
full tag truncation; higher old ranks use a shorter truncation together with
K complete cyclic orbits at the next tag rank.

| Parameter | 37-point H example | 42-point theta-prime example |
|---|---:|---:|
| Old points n | 15 | 13 |
| Tag points N | 22 | 29 |
| Old cutoff c | 6 | 6 |
| Low-old tag cutoff | 11 | 16 |
| High-old full tag cutoff | 7 | 12 |
| High-old partial boundary | 8 | 13 |
| Selected full-length boundary orbits K | 1733 | 499593 |
| Available full-length boundary orbits | 14520 | 2340135 |
| Excluded shorter-period boundary words | 330 | 0 |

For length 22 and weight eight, an orbit can have size 22 or 11: a repetition
factor must divide both 22 and eight. Exactly `binom(11,4)=330` labeled
words are repetitions of an eleven-bit word. Consequently the number of
full-length orbits is

$$
\frac{\binom{22}{8}-\binom{11}{4}}{22}=14520.
$$

All 330 excluded words have period eleven, comprising thirty shorter orbits.
For length 29 and weight thirteen the gcd is one, so every orbit has full
length and there are `binom(29,13)/29=2340135` available orbits.

The independent verifier obtains both counts from the general Möbius formula

$$
\frac1N\sum_{d\mid\gcd(N,b)}\mu(d)\binom{N/d}{b/d}.
$$

Thus no shorter orbits are mistakenly counted as full-length orbits. Selecting
the first K full-length orbits by minimal-rotation lexicographic order is
well-defined. Each partial boundary is cyclically invariant and gives every
tag coordinate exactly bK incident boundary faces.

The high-old tag family is contained in the low-old one, and all lower tag
layers are included. Therefore the resulting family is hereditary. It
contains all old and tag singletons, so all advertised ground elements are
used. More strongly, every old-singleton/tag-singleton pair is included.

## Independent star and family counts

Let L and H be the counts of low and high old faces, and let p and q be their
individual old-coordinate star counts. Let A and B be the two tag-family
sizes, and U and V their individual tag-coordinate star counts. Then

$$
|\mathcal F|=LA+HB,\qquad t_O=pA+qB,\qquad t_T=LU+HV.
$$

These direct block formulas were checked separately against full rank-type
incidence sums. The intermediate values are:

| Quantity | 37-point example | 42-point example |
|---|---:|---:|
| L | 9949 | 4096 |
| H | 22819 | 4096 |
| p | 3473 | 1586 |
| q | 12911 | 2510 |
| A | 2449868 | 413858131 |
| B | 318726 | 137500978 |
| U | 1048576 | 191718188 |
| V | 96024 | 52790222 |

This gives:

| Verified quantity | 37-point example | 42-point example |
|---|---:|---:|
| Faces, including empty | 31,646,745,326 | 2,258,366,910,464 |
| Nonempty graph vertices | 31,646,745,325 | 2,258,366,910,463 |
| Each old star | 12,623,462,950 | 1,001,506,450,546 |
| Each tag star | 12,623,454,280 | 1,001,506,447,360 |
| Old-star advantage | 8670 | 3186 |
| Maximum face size | 23 | 26 |

Old permutation symmetry and cyclic tag symmetry establish that these are
the only two kinds of coordinate stars. Thus the old-star values are the
true maxima.

In each case K is the smallest integer boundary count at which the old star
dominates. Increasing K by one changes `t_O−t_T` by 101490 and 19542,
respectively. These integer balance identities are checked exactly.

## Independent Gram calculation

The verifier rewrites the supplied vectors with scalar coordinate one. Put
`v=1/(1+w)`, `s=w/(1+w)`, and for a rank type with the handoff's ordinate
beta define

$$
D=i+w\beta,\qquad A=\frac{1+w}{D},\qquad B=\frac{(1+w)\beta}{D}.
$$

The row has old coefficient `sqrt(v)A`, tag coefficient `sqrt(s)B`, and
squared norm

$$
d=1+vA^2i(n-i)+sB^2k,\qquad k=N/j-1.
$$

Scaling this normalized row by `1/d` produces exactly the same final vector
as the handoff's scalar-coordinate scaling. All products and weights used
by the verifier are rational. It checks

$$
\frac1d=
\frac{(i+w\beta)^2}
 {(i+w\beta)^2+(1+w)i(n-i)+w(1+w)k\beta^2}.
$$

Unclipped upper ranks also agree exactly with the independent quadratic
optimizer `Q/(1+Q)`, where `Q=vi/(n−i)+s/k`. Full-old ranks contribute one.

For the 42-point case the rational clipping bounds are computed by integer
binary search, independently of the peer's integer-square-root code. The
verifier checks both the lower square inequality and maximality of the
chosen thousandth. Exactly seventeen active rank types are clipped.

For two types, the constant term of the normalized kernel is

$$
C=1-irvAA'-sBB'.
$$

The coefficients of old and tag intersection sizes are `nvAA'` and
`NsBB'/(j ell)`, both nonnegative. The code verifies the algebraic
equivalence to the handoff's correction and checks all rank pairs:

| Check | 37-point example | 42-point example |
|---|---:|---:|
| Active rank types | 138 | 187 |
| Unordered rank pairs | 9591 | 17578 |
| Rank pairs admitting disjoint old and tag sets | 5215 | 8910 |

Every required disjoint-pair zero holds exactly. For the 42-point certificate,
every entry at the minimum possible old and tag intersections is nonnegative.
Monotonicity in both intersections then proves nonnegativity of every entry.
Gram form proves PSD without constructing the enormous graph matrix.

For the 37-point example, take old sets of size eight with intersection one,
and distinct singleton tags. These faces are included. The handoff's raw
kernel is exactly **−9715/234**, so the final entry remains negative after
positive scaling. In scalar-normalized coordinates it is **−9715/2401**.
This confirms the distinction between the two certificates.

## Exact score, rank, and transfer to H

At each retained rank pair, all old faces are combined with a cyclically
invariant tag family. Rank-dependent scaling therefore preserves cancellation
of the old and tag difference blocks. The scalar coordinate and squared norm
of each scaled row both equal `1/d`, so the sum of scalar coordinates and the
trace both equal the score S. Normalizing the Gram matrix yields objective S.

The independent exact calculation gives:

$$
204721.442115<S_{37}-12623462950<204721.442116,
$$

$$
72771890.296691<S_{42}-1001506450546<72771890.296692.
$$

The decimals in these inequalities denote exact finite decimal rationals.
They certify the handoff's claimed margins of 200000 and 72000000. The exact
score numerators and denominators are retained in `independent_results.json`.

The rank is exactly n+N−1, giving 36 and 41. The upper bound follows from
the old difference space, scalar direction, and tag difference space. The
contained singleton pairs attain it. Their scalar-normalized unweighted Gram
matrix has entries `vn[p=p']+sN[q=q']`; a selection of n+N−1 such rows has
positive determinant `v^(n−1)s^(N−1)n^nN^N`. Positive row scaling and trace
normalization preserve rank.

Finally, adjoining the zero row at the empty face and pairing any admissible
Hoffman matrix H with the normalized Gram witness gives
`S≤d·u/(1+u)`, where `u=−lambda_min(H)≥0` and d is the total number of faces.
This follows from PSD of `H+uI−(1+u)J/d`. Consequently every weighted Hoffman
bound is strictly greater than the largest star in both examples. Only the
42-point witness additionally establishes the nonnegative theta-prime gap.

## Replay and provenance

From the repository root, run `python3 followup/small_ground/upper_bounds/independent_verify.py` without `-O` or `PYTHONOPTIMIZE`. Only the Python standard
library is required; no assertion uses floating point. This program is
independent of the verification program embedded in the original handoff.

The original handoff is preserved as
`source/Chvatal_H_37_42_agent_handoff.md`, with SHA-256
`65047af8b2fc3ea93b3f1b747e4318b8897d551631dde9b93c91c20f09df9c6a`.
The audit is exact arithmetic plus a mathematical construction proof, not
a formal proof assistant development or a claim of human review.
