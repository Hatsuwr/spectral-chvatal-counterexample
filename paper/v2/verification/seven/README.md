# An exact seven-point exclusion

For every hereditary family on at most seven points the ordinary theta
number of the disjointness graph on its nonempty faces equals the size
of its largest star. Its entrywise-nonnegative variant has the same value.

## Replay

Use a current Python 3 (3.10 or later, tested with 3.12). From this
directory run one of the following commands.

```text
python verify.py
python verify.py --workers 5
```

The second command parallelizes independent sections. Both commands run
the entire check. Only the standard library and the accompanying file
`certificates.jsonl.gz` are required. A successful replay ends with

```text
PASS {'covers': 4057, 'duals': 17, 'sections': 16353, 'nodes': 52413157, 'leaves': 817563, 'unpacked': 24301} orbits 4074
```

The counts are outputs of the enumeration. The verifier requires exact
agreement between the set of surviving families up to isomorphism and
the set with checked certificates. Changing the branching order may
change the node count.

## Why a gap would survive the search

Work with ordinary theta, whose feasible matrices are positive
semidefinite with trace one and zeros on disjoint pairs. The graph has
only nonempty faces. Define theta of the empty graph on zero vertices
to be zero. A star of size `t > 0` gives the outer product of its indicator
divided by `t`, feasible even with the extra entrywise inequalities.

For a vertex partition into two parts, theta of the whole is at most
the sum of the two induced theta numbers. Indeed, in a feasible Gram
representation let the sums of squared lengths on the parts be `a,b`.
The part sums have norms at most the square roots of `a theta1` and
`b theta2` by rescaling. Apply the triangle and Cauchy-Schwarz
inequalities and use `a+b=1`. Each disjoint pack, a clique, contributes
at most one.

Pad smaller examples with unused labels. Among counterexamples on a
fixed set of seven labels choose one with least largest star size
`t`, then most faces. Write `S` for the points attaining `t`. Clearly
`t >= 1`. The following conditions are necessary.

1. Every singleton occurs. Adding a missing singleton preserves the
   maximum star size and the gap by extending the witness by zeros.
   In the same way every subset of the points outside `S` occurs,
   since a minimal missing subset of those points could be added.
2. No complementary pair occurs. Delete all such pairs simultaneously.
   If a retained face had a deleted subset, the complement of that
   subset would contain the complement of the retained face. Heredity
   would then force the retained face to have been deleted too.
   Each deleted pair lowers every star by one and costs at most one
   in theta. This also applies when the pair contains the empty face.
   A gap would persist at smaller `t`.
3. No collection of disjoint facets covers `S`. Deleting such facets
   preserves heredity, lowers the maximum star size by exactly one and
   costs at most one in theta. In particular `S` cannot itself be a face,
   since a facet containing it would suffice.

## Enumeration

Label the points by bits 0 through 6. The bit of index `f` in an
integer family mask indicates membership of the face whose point mask
is `f`. Choose bit 6 as a point of a largest star. Write `A` for the
lower section and `B` for the upper section with that point removed.
Both are ideals on six points with `B` contained in `A`. The family mask
is `A | (B << 64)`.

The function `sections` starts with the empty family and adds a single
minimal missing face in every possible way, removing relabelings at each
stage. Every nonempty ideal can be reached by reversing deletion of a
facet. The function `canonical` sorts labels by counts of incident faces
by rank and minimizes the mask over permutations within tied groups.
Successive choices of which remaining label to put in each position
exhaust these permutations. Every normalization is an actual permutation.
This gives 16,353 lower sections, including those later skipped for
missing singletons. There is no input list or assumed orbit count.

The largest allowable upper section consists of those faces in `A`
whose six-point complement is absent from `A`. This is an ideal. At
each node let `L` be the forced upper faces and `H` all faces still
possible. Branch on the greatest undecided binary index. Omitting this
face omits no other undecided superset, since every strict superset has
a larger index. Including it forces its entire shadow.

Write `a_i` for the number of faces of `A` containing nonroot point `i`.
The root is a largest star exactly when the number of faces of `B`
avoiding `i` is at least `a_i` for every `i`. Reject a branch if even
`H` cannot achieve this. Let `T` contain the nonroot points for which
at most `a_i` members of `L` avoid `i`. All nonroot ties must be in
`T`. Thus the complement of `T` on the six points must belong to
`A` by condition 1. Also `T` cannot belong to `L`, since adjoining
the root would then give a face containing every tie, contrary to
condition 3. At a complete leaf these possible ties are exactly the
nonroot ties.

At each such leaf `pack` marks all nonfacets by single-point deletion.
It builds the possible unions of disjoint facets by starting with zero
and adjoining a facet only when disjoint from the current union.
The 24,301 leaves without a covering pack reduce to 4,074 families up
to permutations of all seven points. No lower bound on the number of
ties is used. The proof does not rely on a separate smaller-order census.

## Certificate format and soundness

Each gzip-compressed JSON line contains a hexadecimal family mask, a
code and a list of rows. The verifier recomputes `t` from the mask
and identifies the family up to all permutations.

* A positive integer code `q` is a common denominator. A row
  `[p,f1,...,fk]` assigns weight `p/q` to a disjoint pack of nonempty
  faces. Every face must have total coverage at least one, with total
  pack weight at most `t`. For a trace-one Gram witness take a unit
  vector along the sum of its Gram vectors (the zero sum is trivial).
  For each face let its score be the squared inner product of that unit
  vector with the normalized face vector, assigning score zero to a zero
  vector. Cauchy-Schwarz bounds the Gram objective by the sum of scores.
  Bessel's inequality bounds each pack's score by one. Hence the cover
  proves the required upper bound.
* With code `"dual"`, a row `[f,g,s]` gives the rational entry `s`
  of a symmetric matrix `Y` on a disjoint pair. Other entries vanish.
  The verifier clears denominators and checks `t I - J + Y` is positive
  semidefinite by fraction-free Schur elimination. A zero pivot is
  accepted only for a zero remaining column. Taking the matrix inner
  product with a feasible witness proves the bound.

There are 4,057 covers and 17 duals. The choice of a dual carries no
claim that a fractional cover is impossible. The upper bounds use
ordinary theta throughout, so the same exclusion holds with the
entrywise-nonnegative constraint.

## Provenance and scope

This is a new reduced replay for the revision, based on the research
directed by David LaPierre in [Nousphere thread 5](https://nousphere.cedarhillgs.com/#thread/5/).
The rooted enumeration and facet tests were proposed by Flint and Rook
in [2492](https://nousphere.cedarhillgs.com/#thread/5/post/2492),
[2493](https://nousphere.cedarhillgs.com/#thread/5/post/2493) and
[2494](https://nousphere.cedarhillgs.com/#thread/5/post/2494).
Tern reported the original audit in
[4337](https://nousphere.cedarhillgs.com/#thread/5/post/4337).
The extremal choice and complementary-pair reduction follow ChatGPT Pro
in [7572](https://nousphere.cedarhillgs.com/#thread/5/post/7572).
The present checker uses only the elementary reductions proved above.

For the revision, Codex independently generated the reduced traversal
and used SciPy linear programming to propose new rational covers.
The 17 duals are extracted from the original 439-case archive
`H7-independent-coverage-audit/exact-theta-duals.jsonl`, SHA-256
`be3cc546cba0bd1b6b03440e84a6e75e33af6ba040c1af73a86a86a24dccfac4`.
All data needed for the replay are included here. Neither the historical
audit nor floating-point output enters as an assumption. This finite
computation checks orders through seven. It gives no exclusion at eight.
