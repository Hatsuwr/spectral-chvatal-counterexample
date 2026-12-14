# Verification scope

## Lean theorems

### Signed 21-point construction

The [two entry theorems](lean/Signed21Final.lean) added after version 2 concern the family in §3.1.

- `Signed21.spectral_chvatal_counterexample_21_real` proves that the downset has 816,274 faces including the empty set, and that the largest star has size 342,601. The rational certificate on the nonempty faces has trace one, real positive semidefiniteness, zeros on disjoint pairs and total sum strictly greater than 342,601.27.
- `Signed21.weighted_hoffman_gap_21` proves that every real symmetric matrix on all faces with row sums one and support on disjoint pairs gives a weighted Hoffman bound strictly greater than 342,601.27. This convention allows the loop at the empty face.

The separate 21-point nonnegative example in §3.2 has a written proof and [exact arithmetic checks](paper/v2/verification/check_21.py).

### Original product constructions

- `SpectralH92.spectral_chvatal_prime_counterexample_92_real` in `lean/SpectralH92Prime.lean`.
- `SpectralH89.spectral_chvatal_prime_counterexample_89_real` in `lean/SpectralH89Final.lean`.

Each theorem concerns the actual nonempty faces of an explicit hereditary family. It proves an attained largest star and a rational matrix with trace one, real positive semidefiniteness, entrywise nonnegativity, zeros on disjoint pairs, and total sum strictly larger than the largest star. These are strict feasible certificates for the theta and theta-prime bounds; neither theorem computes an exact optimum.

The 89-element formalization uses two tag halves of 36 elements. It is distinct from the 89-element cycle construction checked by the Python programs.

### Reproduction

The build uses Lean 4.19.0 and pinned Mathlib 4.19.0 dependencies. `lean/ci/check.sh` checks source hashes and dependency revisions and compiles all 30 proof modules in a fresh output directory. Each of the four entry theorems must report exactly these axioms.

```text
propext, Classical.choice, Quot.sound
```

## Exact arithmetic

The verification programs use Python's standard-library integers and rational arithmetic. Decimal output is explanatory; mathematical comparisons are exact.

| Program under `verification/` | Scope |
|---|---|
| `verify_92.py` | Enumerates the 92-element example's base faces and vectors, disjointness cases, tag arithmetic, stars, and strict score comparison. |
| `verify_extensions.py` | Reconstructs the split-tag and cycle-tag variants, rank/intersection entry cases, and related finite inequalities. |
| `verify_skeleton_extensions.py` | Counts stars and added faces for the complete-pair and lower-layer extensions. |
| `verify_ring89_completion.py` | Checks the stronger cycle witness and its specified partial rank-17 completion. |
| `audit_ring89_completion.py` | Independently reconstructs integer vectors and cycle boundary counts for that completion. |
| `followup/verify_seven_base.py` | Checks the 80-face, seven-element base and the sufficient cutoff constants used with the written existence proof. Seven is the base size, not the ground size of the resulting counterexamples. |
| `followup/verify.py` | Checks the changed-tag full rank-17 completion and optimal partial rank-17 completion for a fixed seed and witness; also invokes `full18_verify.py`. |
| `followup/full18_verify.py` | Checks 1,150 vertices of a specified cutoff-mixture reduction, including 45 rational tangent certificates using exact LDL factorization. This concerns only the fixed 15+74 centered uniform-marker construction, not all 89-element families or matrices. |
| `followup/verify_91_full18.py` | Reconstructs the 91-element construction's base masks and integer vectors, cyclic-orbit availability, completed coordinate stars, and strict score after adjoining every subset of size at most 18. |

These finite checks support written mathematical arguments. They do not numerically solve a semidefinite program, enumerate the full product matrices, or formalize the general reductions in Lean. Lean verifies the Gram construction for the three families above.

## Build evidence

The [verification workflow](.github/workflows/verify.yml) runs the eight top-level Python commands, including the nested full rank-18 replay, and a clean Lean build. The original public build reports cover only the 92-point and 89-point split-tag examples. For the signed example, distinguish a local build from a [GitHub Actions run](https://github.com/Hatsuwr/spectral-chvatal-counterexample/actions/workflows/verify.yml) on the revision being checked. Its Lean log should include both `Signed21` axiom reports.

`RELEASE_SHA256SUMS` covers the release files, `lean/SHA256SUMS` covers the Lean modules and combined checker, and `SOURCE_PROVENANCE.json` records the verifier and certificate-data hashes. Generated reports and build logs are excluded from the source tree.

## Results outside the Lean theorems

The weighted Hoffman implication for the original 92- and 89-point products, exact matrix ranks, cycle-tag construction, completion arguments, infinite families, positive boundary cases and follow-up results have written proofs with exact arithmetic support where applicable. No minimum ground size, classification of all counterexamples or exact theta optimum is asserted.

Human checking and understanding are partial. The AI contribution and review scope are stated in [PROVENANCE.md](PROVENANCE.md).

## Version 2

The [new checks](paper/v2/README.md) run with `python paper/v2/verification/run_all.py --workers 5`. The local exact replay checked the 21-, 22- and 36-point examples, all 37,128 full-cube type pairs, the complete seven-point enumeration and its 4,074 certificates, two restricted eight-point results and the original product checks. The full-cube lift and the nearly full family for general n are written proofs. These checks run separately from the original CI arithmetic and Lean jobs. The original CI workflow verifies the release manifest, including the revision files.
