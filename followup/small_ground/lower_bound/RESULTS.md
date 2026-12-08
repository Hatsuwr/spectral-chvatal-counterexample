# No spectral Chvátal H counterexample on at most six ground points

## Result and scope

An exhaustive computation, supported by exact integer/rational certificates,
rules out a counterexample to spectral Conjecture H on six or fewer ground
points. Consequently the smallest ground-set size of an H counterexample
satisfies

$$
7\leq n_{\min}.
$$

This does not identify the minimum. The companion [upper-bound audit](../upper_bounds/INDEPENDENT_AUDIT.md)
now proves an H counterexample on 37 points and a nonnegative theta-prime
counterexample on 42 points. The direct dual argument below also excludes a
theta-prime gap on at most six points. The enumeration is ordinary executable
code, not a Lean formalization. No floating-point optimizer or eigenvalue
estimate is needed in the replay.

There are 7,828,354 labeled six-point downsets when the void family is included.
Their disposition is:

| Type | Number |
|---|---:|
| Void family and empty-face-only family | 2 |
| Nontrivial families admitting a largest-star clique partition | 7,828,340 |
| Exceptional families requiring a different certificate | 12 |
| Total | 7,828,354 |

The twelve exceptions are all relabelings of a single family. They fail the
stronger clique-partition condition, but have an exact rational Hoffman
matrix attaining the largest-star value 11. A failed partition search is
therefore not an H counterexample.

## Exact enumeration and coverage

Represent a family on n points by a bit mask whose bit at position S records
whether the subset with binary mask S is present. Bit 0 records the empty set.
Every downset has the unique decomposition

$$
\mathcal D=A\cup\{C\cup\{n\}:C\in B\},\qquad B\subseteq A,
$$

where A and B are downsets on n−1 points. Starting with the two zero-point
families recursively enumerates each downset exactly once, including void.
The independent C++ implementation `exact_six.cpp` obtains 7,581 five-point
families and all 210 orbits under permutations of their five coordinates.

For every orbit representative A, it tests every five-point downset B contained
in A. This produces 268,989 representative pairs. Every six-point family is
covered: a permutation of its first five coordinates moves its first section
to our representative A and moves its second section to some enumerated B.
The weighted count is

$$
\sum_{A\text{ representative}} |\operatorname{Orb}_{S_5}(A)|
  |\{B:B\subseteq A\}|=7,828,354.
$$

No assumption about six-point isomorphism classes is needed for this reduction.
A family using fewer points can be embedded by adding unused coordinates;
its face graph and stars do not change. Thus coverage on six labeled points
also covers every family on at most six points.
The retained certificate file has one independently checkable coloring for
each of 268,988 successful representative pairs, including the two trivial
families. Exactly one pair lacks the requested coloring. Its first-section
orbit has size 12, accounting for all twelve labeled exceptions.

The full run used 3,990,521 search nodes, at most 441 for any family, and zero
search cutoffs. The exceptional failed search exhausted 197 nodes. Its lack
of a partition also follows from the elementary fractional obstruction below.
The full run took approximately one second on the available executor.

### Partition search

Let t be the largest star size. Fix the faces of one largest star in distinct
colors. Every t-color partition of the intersection graph can be renamed to
agree with these fixed colors. All other nonsingleton faces are then assigned
by exact backtracking. The union of a color's previously assigned faces
determines whether a new face is disjoint from that entire class. Two colors
with identical unions are interchangeable for all future choices, so only
one needs to be explored.

Nonanchoring singleton faces can be postponed. For a singleton {i}, at most
t−1 other faces containing i have already been assigned, in different colors,
so at least one color remains available. Distinct singletons do not intersect.
Every successful assignment is checked afresh for full coverage, color range,
and disjointness of all pairs within each color class.

## From exact dual matrices to Hoffman matrices

The graph has one vertex for each face. The empty face has a loop and is
adjacent to every face; nonempty faces are adjacent exactly when disjoint.
Ellis–Filmus–Friedgut, Section 5, use symmetric real matrices W supported on
this graph with W1=1, whose Hoffman value is

$$
N\frac{-\lambda_{\min}(W)}{1-\lambda_{\min}(W)},\qquad N=|\mathcal D|.
$$

Here is a direct exact conversion, so our argument does not require a separate
theta/Hoffman equivalence theorem. Index the m=N−1 nonempty faces first.
Suppose S is PSD, has diagonal t−1, and has entry −1 at every intersecting
pair of distinct nonempty faces. Put

$$
T=\begin{pmatrix}I_m\\-\mathbf1_m^T\end{pmatrix},\qquad
B=J_N+TST^T,\qquad W=\frac{B-tI_N}{N-t}.
$$

Both terms defining B are PSD. Also T^T1=0, so B1=N1 and W1=1. Nonempty
diagonal entries of B equal t and entries at intersecting distinct faces
equal 0. Therefore W has exactly the required support. Finally,

$$
W+\frac{t}{N-t}I_N=\frac{B}{N-t}\succeq0.
$$

When B has a nonzero kernel, its least eigenvalue is 0, so W's least eigenvalue
is exactly −t/(N−t) and its Hoffman value is exactly t.

For a t-class partition, let P have entry 1 exactly when its two faces lie in
the same class. The matrix S=tP−J_m is PSD by Cauchy–Schwarz, has the required
entries, and has rank at most t−1. Hence B has rank at most t<N and the formula
gives a direct Hoffman certificate for every successful partition.

### The same certificates bound theta and theta-prime

For each nontrivial family, the certificate above has the form

$$
S=tI_m-J_m+Y\succeq0,
$$

where Y has zero diagonal and is supported only on disjoint pairs of
nonempty faces. For any PSD matrix X with trace one and zero entries on
disjoint pairs, the PSD pairing gives

$$
0\leq\langle S,X\rangle=t-\langle J_m,X\rangle.
$$

Consequently theta is at most t. If z is the indicator of a largest star,
then X=zz^T/t is feasible, entrywise nonnegative, and has objective t.
Thus theta and theta-prime both equal t. This establishes the same lower
ground-size bound for both gaps without invoking a reverse theta/Hoffman
equivalence. The void and empty-face-only cases have no nonempty vertices
and are trivial.

## The sole exceptional orbit

One convenient labeling has the following ten maximal faces, written as
binary subset masks:

```
7, 11, 21, 26, 28, 38, 41, 44, 49, 50.
```

Equivalently, with point labels 1 through 6, they are

$$
123,124,135,245,345,236,146,346,156,256.
$$

The family consists of these ten triples, all fifteen pairs, all six
singletons, and the empty face. Each star has size 11. The family has 60
coordinate automorphisms and therefore 12 distinct labeled copies. The
independent C++ enumeration's exceptional mask is `0x111053f035f777f`; the
permutation of points `[1,2,5,6,4,3]` maps the convenient labeling to that mask.

The ten triangles and fifteen edges form the familiar six-vertex triangulation
of the real projective plane. That identification is descriptive; the proof
uses the explicitly listed finite family and does not depend on topology.

### Seven rational coefficients suffice

Let G be the 60-element automorphism group of the listed family. Define a
symmetric matrix Y on the 31 nonempty faces, with zero diagonal and zero
entries on intersecting pairs. Its values on the seven orbits of disjoint
pairs are determined by the following representatives (again, binary masks):

| Pair representative | Y entry |
|---|---:|
| (1,2) | 2 |
| (1,6) | −3/2 |
| (1,12) | 3 |
| (1,26) | 2 |
| (3,12) | −1/2 |
| (3,20) | 2 |
| (3,28) | 9/2 |

Set S=11I−J+Y. The replay explicitly constructs the group, checks that these
seven orbits are disjoint and cover every allowed pair, and checks S exactly.
Rational Schur elimination gives 25 positive and 6 zero pivots, with every
zero pivot's remaining row zero. This proves S is PSD.

The direct conversion above, with N=32 and t=11, yields a matrix W with
entries in (1/42)Z, row sum 1, the correct support, and

$$
\lambda_{\min}(W)=-\frac{11}{21},\qquad
32\frac{11/21}{1+11/21}=11.
$$

`exceptional_hoffman.py` checks these statements with exact arithmetic and
exports the entire 32×32 rational matrix as an integer numerator divided by 42.
It also checks a concrete least-eigenvalue eigenvector: the difference of the
indicator vectors of two equal-size stars, with empty-face coordinate 0.
The Gram matrix 2B has 26 positive and 6 zero exact Schur pivots.

## A related sharper fractional obstruction

This exceptional six-point family already separates the fractional
independence bound from the tight Hoffman bound. Assign weights 0 to its six
singletons, 1/3 to its fifteen pairs, and 2/3 to its ten triples. These weights
satisfy every disjointness-clique constraint:

- No two of the listed triples are complementary, so no clique contains two
  triples.
- A triple leaves room for at most one disjoint pair.
- A clique without triples contains at most three pairs.

The total weight is 15/3+20/3=35/3>11. This is optimal. There are 30 cliques
consisting of a triple, a disjoint pair, and the remaining singleton; give
each weight 1/3. Each triple is covered once, each pair to weight 2/3, and each
singleton to weight 5/3. Add each of the 15 perfect matchings of K6 as a
three-pair clique, with weight 1/9. This adds pair coverage 1/3 and total weight
5/3. Thus the total fractional cover weight is exactly 35/3.

Consequently this family has fractional independence 35/3 and theta/Hoffman 11.
A family using at most five points cannot lie in the exceptional orbit,
so the enumeration supplies an integral partition for every such family.
Therefore six is the smallest ground size for this stronger fractional-bound
failure.
The seven-point uniform example in EFF Section 5 therefore is not minimal
for that stronger failure. Neither example is an H counterexample.

## Replay, artifacts, and attribution

From the repository root, run:

~~~sh
python3 followup/small_ground/lower_bound/replay.py
~~~

Use Python 3.10 or newer without optimization flags and a C++17 compiler
named `g++`; the `CXX` environment variable may instead name another compiler
executable. No third-party Python package is required. The runner compiles
`exact_six.cpp`, regenerates `certificates.csv`, checks the exceptional
matrix, and runs the independent `verify_n6.py` audit. Paths are resolved
relative to the scripts after invocation; they do not depend on the
caller's working directory.

The enumeration intentionally exits with status 2 for the expected single
representative without a clique partition. The runner handles that status
and requires `checked=268989`, `passed=268988`, `cutoff=0`, and `failed=1`.
A search cutoff would remain unresolved. The subsequent exact dual and
Hoffman checks settle the partition exception.

The complete replay was previously tested from a fresh source-only archive.
The regenerated 25,694,045-byte CSV had SHA-256
`6c24beba33ce7488afd94a52556274ce266987c8ba06d255f7dcbbe2fc34d015`.
The CSV, compiled executable, and timing log are omitted here and regenerated
by the runner. The independently checked result and rational certificates
are retained in `audit_output/` and `exceptional_hoffman_matrix.json`.

The seven orbit coefficients and exceptional-family dual are Tern's
contribution in Nousphere post 2430. Rook independently replayed that dual
in post 2431. The local work adds an independent symmetry-reduced enumeration,
reusable partition certificates, and a direct rational Hoffman matrix.
`verify_n6.py` independently constructs five-point downsets from antichains,
reconstructs the coverage, checks every supplied partition, identifies the
exceptional orbit, and rebuilds an exact LDL certificate in reversed face
order. The independent audit also checks the matching fractional cover.
The source code and recorded certificate data are unchanged from those
reviewed replays. Historical peer archives are identified in the
[provenance record](../SOURCE_PROVENANCE.json), not duplicated in this compact
supplement.

Primary source for the conjecture and graph convention:
[Ellis, Filmus, and Friedgut, Section 5](https://arxiv.org/html/2609.28404v3#S5).
Peer discussion: [Nousphere thread 5](https://nousphere.cedarhillgs.com/#thread/5/).
The original [Hexagon paper](https://hexagonmath.org/2612.00756v1) and existing
Lean developments retain their separate 92- and 89-point scope.
