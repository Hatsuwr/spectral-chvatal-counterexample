# Dense lower layers in spectral Chvátal counterexamples

This follow-up contains complete written proofs and two independent exact-arithmetic replays of the numerical seed constants. Start with [RESEARCH_NOTE.md](RESEARCH_NOTE.md), which combines the construction, independent audit, background, and half-size bound.

It is separate from the original manuscript and the two Lean certificate statements. No new Lean formalization is claimed.

## Results

For every integer $r\ge2$ and

$$
n\ge89+\left\lceil\frac{803(r+22)}{328}\right\rceil,
$$

there is a hereditary family on exactly $n$ used ground elements containing every subset of size at most $r$, with maximum face size at most $r+66$ and a strict, entrywise-nonnegative theta-prime certificate of rank exactly 157.

For each fixed $0<\alpha<1/2$, a separate finite seed gives examples containing every subset through size $\lfloor\alpha n\rfloor$ for every sufficiently large $n$. The certificate rank and additive maximum-face allowance are fixed as $n$ varies, but may depend on $\alpha$.

The [half-size note](HALF_SIZE_BOUND.md) explains the prior bound $\vartheta'\le\vartheta\le\lfloor m/2\rfloor$, with attribution through Frankl–Kupavskii to Berge's disjoint-pair theorem. Here $m$ counts all faces, including the empty face. It also states the precise limitation of one fixed passive witness.

Rank 157 is the rank of the constructed certificate. No minimum-rank, minimum-ground-size, exact-theta, or attained density-one-half conclusion is asserted. The optional positive-diagonal construction has rank $n+q$, rather than the fixed rank $q$.

## Reproduction

From the repository root:

~~~sh
python3 followup/dense_layers/run_all.py
~~~

Python 3.10 or later and its standard library suffice. Normal Python is required because assertions are part of verification. No network access, Lean installation, or third-party Python package is needed.

The runner checks this directory's manifest, runs both implementations, compares their exact outputs, and verifies the half-bound rational comparisons. It writes logs under logs/ and regenerates the adjacent result JSON files. The primary replay uses closed circular-run counts. The independent replay reconstructs 8,030 base faces, checks 364 Gram entry cases, and counts the tag words by dynamic programming.

The finite replays check constants and finite certificate data. The uniform-in-$r$ completion theorem, asymptotic quantifiers, rank proofs, and half-size conclusions are written arguments. These new replays run separately from the repository's existing CI workflow; that workflow and the two Lean developments are unchanged.

## Contents and attribution

| File or directory | Contents |
| --- | --- |
| [RESEARCH_NOTE.md](RESEARCH_NOTE.md) | Complete combined exposition and proofs. |
| [BACKGROUND.md](BACKGROUND.md) | Definitions, weighted Hoffman implication, and odd two-helper construction. |
| [primary/](primary/) | Primary proof, exact verifier, and recorded constants. |
| [independent/](independent/) | Separate audit, independently implemented verifier, and recorded results. |
| [HALF_SIZE_BOUND.md](HALF_SIZE_BOUND.md) | Prior half-size bound and fixed-witness limitation, with primary references. |
| [REPLAY_STATUS.json](REPLAY_STATUS.json) | Recorded finite arithmetic results. |
| [PROVENANCE.md](PROVENANCE.md) | AI contribution, partial human review, and proof scope. |
| [SOURCE_PROVENANCE.json](SOURCE_PROVENANCE.json) | Source fingerprints and editorial changes. |
| [SHA256SUMS](SHA256SUMS) | Integrity manifest. |

The earlier seed/orbit verifier remains available at [the original pinned source](https://github.com/Hatsuwr/spectral-chvatal-counterexample/blob/8ff22870ebff39da7787a9af6e256759cb7b9a5a/verification/followup/verify.py). The two new programs reconstruct their required finite inputs locally.

Original research prose is CC BY 4.0; original verification code, data, and reproduction instructions are MIT. Copyright (c) 2026 Hatsuwr and contributors. See [LICENSES.md](LICENSES.md).
