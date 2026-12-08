# Explicit quantitative near-half constants

Read the [research note](RESEARCH_NOTE.md) for the full construction and proof, and the [independent audit](independent_audit/REVIEW.md) for a separate reconstruction. This follow-up supplies explicit finite seed sizes for the inherited [dense-layer theorem](../dense_layers/RESEARCH_NOTE.md), Part I §§1 and 4 ([immutable source at commit f034a006](https://github.com/Hatsuwr/spectral-chvatal-counterexample/blob/f034a006b1ab30cef19d1e56197fce444ab5fc64/followup/dense_layers/RESEARCH_NOTE.md)). It is separate from the original manuscript and both existing Lean statements.

## Results and scope

For every integer $n\ge 97\,972\,537\,023$, the construction gives a hereditary family on exactly $n$ used points containing every subset of size at most $\lfloor49n/100\rfloor$. Its maximum face size is at most $\lfloor49n/100\rfloor+244\,956\,653$. An entrywise-nonnegative trace-one PSD certificate, zero on disjoint pairs, has **rank exactly 20,000,255** and score strictly above the largest star.

For each real $0<\epsilon\le1/100$, with $\alpha=1/2-\epsilon$, the written proof supplies a fixed certificate rank at most $\lceil267\epsilon^{-3}\rceil$, an additive maximum-face bound $\lceil35\epsilon^{-4}\rceil$, and a construction for every integer $n\ge\lceil137\epsilon^{-5}\rceil$. The seed and rank are fixed after choosing the density and before varying $n$.

These are sufficient construction costs. They do not establish minimum rank or ground size, an exact theta optimum, or the density-one-half endpoint. Matrix rank, ground size, maximum face size, and number of faces are different quantities. The continuous-parameter proof is written mathematics; the programs check its exact scalar arithmetic rather than enumerate all real epsilon.

The separate [singleton rank limitation](RANK_LIMITATION.md), with its [independent proof review](independent_audit/RANK_REVIEW.md), explains the role of zero singleton rows: a strict certificate with $k$ positive singleton diagonals has rank at least $k+1$. Combined with the existing incidence perturbation, all-positive nonempty diagonals have asymptotically optimal rank $n+O_\alpha(1)$ at fixed density. This finite-dimensional observation needs no numerical test.

## Reproduce locally

From the repository root, use Python 3.10 or later with assertions enabled. No third-party packages are required.

```sh
python3 followup/near_half_constants/verify_constants.py
python3 followup/near_half_constants/independent_audit/independent_check.py
```

Each program writes its JSON result beside its own source file, regardless of the current working directory. The primary replay uses 258 old-rank classes for the numerical example. The independent replay uses closed incomplete-binomial moments and does not import the primary program. Neither enumerates faces, forms a giant matrix, or evaluates the enormous active cutoff sum.

The [local replay record](REPLAY_STATUS.json) reports both runs and the exact agreement of their shared Gram constants. **These follow-up replays were run locally and are not run by the repository's original CI workflow.** No new Lean theorem or CI result is claimed here.

## Source record

- [RESEARCH_NOTE.md](RESEARCH_NOTE.md) and [independent_audit/REVIEW.md](independent_audit/REVIEW.md) are reader editions with GitHub math delimiters and public source links.
- [RESULTS.md](RESULTS.md) and [independent_audit/AUDIT.md](independent_audit/AUDIT.md) preserve the reviewed source texts byte for byte, including their original context labels.
- [verify_constants.py](verify_constants.py), [exact_constants.json](exact_constants.json), [independent_check.py](independent_audit/independent_check.py), and [independent_results.json](independent_audit/independent_results.json) are byte-identical to the independently reviewed programs and results.
- [SOURCE_PROVENANCE.json](SOURCE_PROVENANCE.json) maps the historical source labels in the primary output to the corresponding public files and records hashes and editorial changes. Those labels are provenance only; the replay does not read those paths.
- [SHA256SUMS](SHA256SUMS) covers every other file in this directory.

Research prose is licensed under [CC BY 4.0](LICENSES.md), with attribution to “Hatsuwr and contributors”; original verification code is licensed under MIT. The repository's [provenance declaration](../../PROVENANCE.md) applies: the work is substantially AI-assisted and human checking and understanding are partial.
