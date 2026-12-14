# Spectral Chvátal counterexamples

[Revised paper](paper/v2/main.pdf) · [LaTeX source](paper/v2/main.tex) · [Technical supplement](paper/v2/supplement.pdf) · [Exact checks](paper/v2/) · [Hexagon v1](https://hexagonmath.org/2612.00756v1)

David LaPierre (Hatsuwr) and contributors study **Conjecture H** in [Ellis, Filmus and Friedgut, Section 5](https://arxiv.org/html/2609.28404v3#S5). These examples show that the optimized weighted Hoffman bound and Schrijver’s theta-prime bound can both exceed the largest star of a hereditary family. The ordinary Chvátal theorem is unaffected. Conjecture I concerns a separate inertia bound.

## Current results

| Result | Scope |
| --- | --- |
| $8 \le n_H \le n_+ \le 21$ | A complete exclusion through seven points and two distinct 21-point examples. Both minima remain open. |
| Complete lower layers | For $1 \le r \le n-22$, a rank-at-most-40 nonnegative certificate with all sets through size $r$ and no sets above $r+21$. This allows every fixed density below one. |
| Almost the full cube | For every $n \ge 22$, a downset omitting just 1,303,170 sets, with all sets through size $n-19$ present. |

Run the new exact checks from the repository root with Python 3.10 or newer.

```sh
python paper/v2/verification/run_all.py --workers 5
```

The [revision package](paper/v2/) includes all finite proof data and the [research credits](paper/v2/SOURCES.md). The new checks run separately from the original CI jobs. The [earlier small-ground follow-up](followup/small_ground/README.md) records the previous six-point exclusion and 37- and 42-point examples.

## Formal statements

After version 2 was written, the Lean project added a proof of the **signed 21-point example** in §3.1. The family has 816,274 faces including the empty set. Its largest star has size 342,601. The proof gives a rational Lovász theta certificate and shows directly that every admissible weighted Hoffman matrix gives a bound strictly above 342,601.27.

| Entry theorem | Source |
| --- | --- |
| Signed21.spectral_chvatal_counterexample_21_real | [Signed21Final.lean](lean/Signed21Final.lean) |
| Signed21.weighted_hoffman_gap_21 | [Signed21Final.lean](lean/Signed21Final.lean) |
| SpectralH92.spectral_chvatal_prime_counterexample_92_real | [SpectralH92Prime.lean](lean/SpectralH92Prime.lean) |
| SpectralH89.spectral_chvatal_prime_counterexample_89_real | [SpectralH89Final.lean](lean/SpectralH89Final.lean) |

For all three families, Lean checks heredity, the attained largest star and a rational matrix on the nonempty faces. Its real interpretation is positive semidefinite, has trace one, vanishes on disjoint pairs and has total sum above the largest star. The 92-point and 89-point split-tag proofs also establish entrywise nonnegativity, giving Schrijver theta-prime certificates. The separate nonnegative 21-point construction in §3.2 and the 89-point cycle construction have written proofs and exact arithmetic checks. See the [verification scope](VERIFICATION_STATUS.md).

## Original exact arithmetic

Run from the repository root with Python 3.10 or newer. No third-party Python packages are required.

~~~bash
python3 verification/verify_92.py
python3 verification/verify_extensions.py
python3 verification/verify_skeleton_extensions.py
python3 verification/verify_ring89_completion.py
python3 verification/audit_ring89_completion.py
python3 verification/followup/verify_seven_base.py
python3 verification/followup/verify_91_full18.py
python3 verification/followup/verify.py
~~~

The final command also runs the restricted full-18 verifier, so these eight entrypoints cover nine programs. The checks use exact integers and fractions; decimal output is for display.

The programs reconstruct base families, coordinate stars, Gram-vector entries, tag counts, and strict gap comparisons. They also check specified completion constructions and finite certificates supporting written arguments. Finite checks do not replace proofs of infinite statements.

Follow-ups include a full-18 completion on 91 ground elements, smaller bases, and restricted optimality or obstruction certificates. These are outside the Lean theorems. The 91-element follow-up is also outside the main manuscript. Detailed scope appears in [VERIFICATION_STATUS.md](VERIFICATION_STATUS.md) and the [follow-up documentation](verification/followup/README.md).

The earlier [dense-layer follow-up](followup/dense_layers/README.md) contains the full proofs for rank-157 completions and every fixed skeleton density below one half, plus two independent exact-arithmetic replays of the numerical constants. It is outside the Lean statements and the original manuscript. Its replays run separately from the existing CI workflow. The follow-up declares its own prose and code licenses.

The earlier [quantitative near-half follow-up](followup/near_half_constants/README.md) makes the finite seed choice explicit: it gives a sufficient construction at density 49/100 and polynomial bounds on rank, additive face size, and the ground-size threshold as the density approaches one half. Its written proof and two local exact-arithmetic replays are outside the existing Lean statements and original CI workflow. These are sufficient construction costs, with no optimum or density-one-half endpoint claim.

## Lean reproduction

The build uses:

- Lean **4.19.0**, release commit 6caaee842e9495688c1567e78c0e68dbb96942aa.
- Mathlib **v4.19.0**, commit c44e0c8ee63ca166450922a373c7409c5d26b00b.
- The transitive revisions in [lake-manifest.json](lean/lake-manifest.json).

With the pinned Lean release available on PATH, plus Git, Python 3, and Bash:

~~~bash
bash lean/ci/check.sh
~~~

The checker verifies source hashes and dependency pins, obtains the matching Mathlib cache and compiles all three developments in a fresh temporary directory. Each of the four entry theorems must report exactly these axioms.

~~~text
propext, Classical.choice, Quot.sound
~~~

Keep the committed dependency manifest when reproducing this version; do not replace it with a dependency update. Build transcripts are written to the lean/build-logs directory.

## Continuous integration

The [workflow](.github/workflows/verify.yml) has separate exact-arithmetic and Lean jobs. It checks the repository source manifest, runs all eight Python entrypoints, performs the clean pinned Lean build, and retains its build logs as an artifact. A successful run establishes these checks for that run's source revision.

## Scope and provenance

The weighted Hoffman implication for the two original product examples, cycle examples, exact matrix ranks, infinite families, completion arguments and positive boundary cases have written proofs outside the Lean theorems. The arithmetic programs verify their stated finite calculations. Neither minimum ground size nor an exact theta optimum is claimed.

The work used substantial AI assistance. Human checking and understanding are declared **partial**. See [PROVENANCE.md](PROVENANCE.md).

## License

Original code, verification data, and build documentation are covered by the [MIT license](LICENSE). Research manuscripts and other research prose require their own license notice. Third-party dependencies retain their respective licenses. See [LICENSE_SCOPE.md](LICENSE_SCOPE.md).
