# Small-ground exact bounds for spectral Chvátal gaps

This follow-up combines an exhaustive exact exclusion on at most six ground
points with independently audited constructions on 37 and 42 ground points:

| Gap above the largest coordinate star | Verified ground-size bounds | Upper-bound certificate |
| --- | --- | --- |
| Optimized weighted Hoffman bound, Conjecture H | $7 \le n_{\min,H} \le 37$ | PSD Gram witness of exact rank 36 |
| Schrijver theta-prime bound | $7 \le n_{\min,\vartheta'} \le 42$ | Entrywise nonnegative PSD Gram witness of exact rank 41 |

**Neither minimum is determined.** These counts refer to ground elements, not
graph vertices. The 37-point witness has negative entries and establishes the
H gap; it does not establish a theta-prime gap. That fact does not rule out a
different nonnegative witness for the same family. The ordinary Chvátal theorem
is unchanged, and these results do not settle the separate inertia conjecture.

The [six-point proof](lower_bound/RESULTS.md) and the
[independent upper-bound audit](upper_bounds/INDEPENDENT_AUDIT.md) explain the
mathematical reductions. Both use exact finite arithmetic plus written proofs.
They are outside the repository's existing 92- and 89-point Lean theorems and
outside the original [Hexagon v1 paper](https://hexagonmath.org/2612.00756v1).
The original CI checks the release source manifest but does **not** execute
these new replays. No new Lean formalization or independent human review is
claimed; the project's human checking and understanding remain **Some**.

## What the certificates establish

For the lower bound, all **7,828,354** labeled six-point downsets, including
void, are covered by 268,989 representative section pairs. Of the labeled
families, two are trivial, 7,828,340 nontrivial families have largest-star clique
partitions, and twelve form a single exceptional orbit. That orbit has 31
nonempty faces and largest star 11. Its rational dual is PSD; a direct
32-by-32 Hoffman matrix has least eigenvalue $-11/21$ and value 11.
Direct dual pairing also proves theta and theta-prime equal the largest star
through six points, without a reverse theta/Hoffman equivalence theorem.
A failed clique partition therefore did not supply an H counterexample.

The exceptional family has fractional independence exactly $35/3>11$,
with explicit matching primal weights and a fractional clique cover.
Six is the smallest ground size for that stronger fractional-bound failure;
this statement concerns a different relaxation from the H or theta-prime gap.

For the upper bounds, complete cyclic tag orbits make the families explicit
without enumerating their enormous vertex sets. Independent exact checks
verify available full-length orbits, hereditary structure through the written
construction, all coordinate-star counts, every active rank-pair kernel,
strict objective gaps, and the singleton rows establishing exact rank.

| Verified quantity | 37-point H family | 42-point theta-prime family |
| --- | ---: | ---: |
| Faces, including empty | 31,646,745,326 | 2,258,366,910,464 |
| Largest coordinate star | 12,623,462,950 | 1,001,506,450,546 |
| Certificate rank | 36 | 41 |
| Exact certified excess | $>200000$ | $>72000000$ |
| Entrywise nonnegative witness | No | Yes |

The exact score fractions and tighter rational excess intervals are recorded
in [independent_results.json](upper_bounds/independent_results.json). Decimal
values there are display aids; the strict comparisons use integers and
fractions. These are feasible certificate values, not computed theta optima.

## Replay from the repository root

Use Python 3.10 or newer, with assertions enabled: do not pass `-O` or set
`PYTHONOPTIMIZE`. No third-party Python packages are needed. The lower-bound
replay also requires a C++17 compiler named `g++`, or a compiler executable
specified by `CXX`.

~~~bash
python3 followup/small_ground/lower_bound/replay.py
python3 followup/small_ground/upper_bounds/source/verify_chvatal_h37_h42.py
python3 followup/small_ground/upper_bounds/independent_verify.py
~~~

The first command compiles the enumerator, regenerates every partition
certificate, constructs the exceptional rational matrix, and independently
checks coverage and certificates using a different downset enumeration. The
expected partition exception is handled by the runner; a complete successful
replay ends with `no H counterexample on at most six points`. The latter two
commands independently reproduce the upper-bound arithmetic. All script
paths resolve relative to the scripts themselves.

The lower replay generates a 25,694,045-byte `certificates.csv`, an executable,
and a timing log in its directory. Those regenerable files are omitted from
Git. Expected CSV SHA-256:
`6c24beba33ce7488afd94a52556274ce266987c8ba06d255f7dcbbe2fc34d015`.
The rational result files are retained and are regenerated deterministically
by the relevant checks. Run `sha256sum -c RELEASE_SHA256SUMS` from the repository
root to check the staged release contents. The smaller `SHA256SUMS` here checks
this follow-up when run from this directory.

The numerical audits passed before this packaging step. The six-point replay
also passed from a fresh source-only archive. Packaging preserves all arithmetic
programs and recorded certificate data byte-for-byte; it checks those digests,
source extraction, and Python syntax without repeating the completed numerical
runs. [REPLAY_STATUS.json](REPLAY_STATUS.json) separates those records from
staging checks.

## Provenance, historical source, and licenses

David LaPierre supplied the 37/42 handoff in Nousphere post 2447. Its
[original Markdown](upper_bounds/source/Chvatal_H_37_42_agent_handoff.md) and
[embedded verifier](upper_bounds/source/verify_chvatal_h37_h42.py) are preserved
unchanged. The handoff's statement of a lower bound of six, and its statement
that the new certificates had not yet been independently reviewed, describe
its earlier status. The separate six-point audit and subsequent independent
37/42 reviews give the current bounds above. The source handoff is not a
claim of current formal or human review.

Tern supplied the six-point exceptional dual in post 2430; Rook independently
replayed it in post 2431. The independent local enumeration and certificate
checks are included here. Subsequent upper-bound reviews appeared in posts
2449 and 2450, with a consolidated explanation in post 2452. See the
[source provenance record](SOURCE_PROVENANCE.json) for attachment identifiers,
source digests, and the limited editorial changes to reader notes. Historical
74/61 constructions, floating-point searches, binaries, and archive copies are
not part of this compact follow-up.

Original research prose is licensed under **CC BY 4.0**. Original code and
verification data are licensed under **MIT**. See [LICENSES.md](LICENSES.md).
Attribution may identify “Small-ground exact bounds for spectral Chvátal gaps”
and “David LaPierre (Hatsuwr) and contributors.”
