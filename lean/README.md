# Lean proof project

The two entry theorems are:

- `SpectralH92.spectral_chvatal_prime_counterexample_92_real` in `SpectralH92Prime.lean`.
- `SpectralH89.spectral_chvatal_prime_counterexample_89_real` in `SpectralH89Final.lean`.

The second theorem concerns the split-tag family with two 36-element tag halves. The cycle-tag example is separate.

Each theorem proves an attained largest star and a rational, trace-one, entrywise-nonnegative matrix on the actual nonempty faces of its hereditary family. The matrix is positive semidefinite over the reals, zero on disjoint pairs, and has total sum strictly above the largest star.

## Reproduce

Use Lean 4.19.0 on `PATH`, directly or through elan, together with Git, Python 3, and Bash. From this directory run:

```bash
bash ci/check.sh
```

The checker verifies source hashes and dependency pins, obtains the matching Mathlib cache, confirms checked-out dependency revisions, compiles all 20 proof modules in a fresh temporary directory, and audits both final theorems. Each axiom report must contain exactly `propext`, `Classical.choice`, and `Quot.sound`. Logs are written to `build-logs/`.

The exact revisions are recorded in `dependency-pins.json` and `lake-manifest.json`; `upstream-mathlib-manifest.json` records the source Mathlib release lockfile. Do not run `lake update` when reproducing these pinned sources.

For an incremental build:

```bash
lake exe cache get
lake build
```

`SHA256SUMS` covers the proof modules and combined checker. See [the repository verification scope](../VERIFICATION_STATUS.md) for the distinction between these formal theorems, exact arithmetic checks, and written mathematical arguments.
