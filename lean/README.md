# Lean proof project

## Signed 21-point example

The ten `Signed21` modules formalize §3.1 of the [revised paper](../paper/v2/main.pdf). [Signed21Final.lean](Signed21Final.lean) contains two entry theorems.

- `Signed21.spectral_chvatal_counterexample_21_real` proves heredity, the face count of 816,274 including the empty set, the attained largest star of 342,601 and a rational theta certificate on the nonempty faces. Over the reals the matrix is positive semidefinite, has trace one, vanishes on disjoint pairs and has total sum greater than 342,601.27.
- `Signed21.weighted_hoffman_gap_21` includes the empty face with a loop. It proves the same strict lower bound on the Hoffman expression for every real symmetric matrix supported on disjoint pairs with row sums one.

This formalization postdates the manuscript. The separate nonnegative 21-point construction in §3.2 remains outside these statements.

### Reading the signed proof

1. [Definitions](Signed21Defs.lean) and [cyclic orbits](Signed21Orbit.lean) specify the 13 old points, four auxiliary points and four special points. The extra four coordinates occur only in the vectors.
2. [Counting](Signed21Counting.lean) computes layer multiplicities and individual star sizes. [Faces](Signed21Faces.lean) transfers the count to actual subsets of one ground set and removes the empty row.
3. [Geometry](Signed21Geometry.lean) proves orthogonality for disjoint faces. [Arithmetic](Signed21Arithmetic.lean) proves the strict inequality by exact kernel reduction. [Gram](Signed21Gram.lean) constructs the normalized rational certificate and proves positivity over the reals.
4. [Eigenvalues](Signed21Eigen.lean) uses Mathlib’s spectral theorem. [Hoffman](Signed21Hoffman.lean) removes the constant direction and pairs the resulting matrix with the certificate. [Final](Signed21Final.lean) combines these results for the explicit family.

## Original product examples

- `SpectralH92.spectral_chvatal_prime_counterexample_92_real` in `SpectralH92Prime.lean`.
- `SpectralH89.spectral_chvatal_prime_counterexample_89_real` in `SpectralH89Final.lean`.

The second theorem concerns the split-tag family with two 36-element tag halves. The cycle-tag example is separate.

Each theorem proves an attained largest star and a rational, trace-one, entrywise-nonnegative matrix on the actual nonempty faces of its hereditary family. The matrix is positive semidefinite over the reals, zero on disjoint pairs, and has total sum strictly above the largest star.

## Reproduce

Use Lean 4.19.0 on `PATH`, directly or through elan, together with Git, Python 3, and Bash. From this directory run:

```bash
bash ci/check.sh
```

The checker verifies source hashes and dependency pins, obtains the matching Mathlib cache, confirms checked-out dependency revisions, compiles all 30 proof modules in a fresh temporary directory, and audits the four entry theorems. Each axiom report must contain exactly `propext`, `Classical.choice`, and `Quot.sound`. Logs are written to `build-logs/`.

The exact revisions are recorded in `dependency-pins.json` and `lake-manifest.json`; `upstream-mathlib-manifest.json` records the source Mathlib release lockfile. Do not run `lake update` when reproducing these pinned sources.

For an incremental build:

```bash
lake exe cache get
lake build
```

`SHA256SUMS` covers the proof modules and combined checker. See [the repository verification scope](../VERIFICATION_STATUS.md) for the distinction between these formal theorems, exact arithmetic checks, and written mathematical arguments.
