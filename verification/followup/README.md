# Follow-up exact arithmetic checks

These programs are companion verification code. They are separate from both concrete Lean formalizations. The repository contains code, certificate data, and reproduction documentation; research prose is distributed separately.

## Run

From the repository root, with Python 3.10 or newer:

```bash
python3 verification/followup/verify_seven_base.py
python3 verification/followup/verify.py
python3 verification/followup/verify_91_full18.py
```

The second command also runs `full18_verify.py`. To run only that check:

```bash
python3 verification/followup/full18_verify.py
```

All programs use the Python standard library. The full-18 replay locates `full18_tangents.tsv` relative to its own file, so the working directory is immaterial. The seven-base replay writes `seven_base_exact.json` beside its source; the 91-element replay writes `exact_result.json`. These generated reports are ignored by Git.

## Scope

| File | What it checks |
|---|---|
| `verify_seven_base.py` | The actual 80-face family on five old points and two helpers, its stars, rational Gram vectors, all old-subset entry cases, strict matched-pair slack, and sufficient cutoff-tag constants for every tag ground size at least 20,000. Seven counts the base points; the complete examples have an additional tag ground. |
| `verify.py` | The improved cycle-89 Gram arithmetic, availability of the added cyclic orbits, the changed-tag full rank-17 completion, and the exact optimal partial rank-17 completion for the unchanged seed and fixed witness. It then invokes the full-18 replay. |
| `full18_verify.py` | Exact finite certificates used by the restricted full rank-18 obstruction: all 1,150 vertices in the cutoff-mixture reduction, 1,104 elementary eliminations, and 45 rational tangent bounds checked through positive LDL pivots. |
| `full18_tangents.tsv` | The 45 rational tangent vectors consumed by the full-18 replay; each is checked rather than assumed correct. |
| `verify_91_full18.py` | The 91-element construction with all faces of size at most 18: actual base masks, integer vectors, cyclic-orbit counts, all coordinate stars after completion, and the strict score comparison. |

The fixed-witness partial rank-17 optimum and changed-tag full rank-17 construction refer to different families. The former retains the original tag and the displayed witness; the latter changes the tag. The replay does not assert an optimum over all witnesses or tags.

The full rank-18 obstruction concerns the fixed 15-point cycle base with 74 tag points and the centered uniform-marker matched-pair construction. The low ordinates remain `y_j=j` for ranks one through five, the full old row uses `y_11=z_11=0`, and the certificate covers arbitrary real upper ordinates `y_6,...,y_10` and every positive epsilon. It is not a global bound on counterexamples on 89 points. The finite checks support the separate mathematical reduction to these vertices; they do not formalize that reduction in Lean.

The positive 91-element example uses the same 15-element base with 76 tag points. The tag family contains all subsets of size at most 32 and the first `33400000000000000000` cyclic orbits of 33-subsets, ordered by their lexicographically least binary words with `0 < 1`. Since 76 and 33 are coprime, every such orbit has 76 members. The parameters are `gamma = 7/10` and `epsilon = 1/4096`. After adjoining all subsets of size at most 18, the largest star is `33943726492887327652845533`, and the exact score gap has integer part `169105707715369096`. The finite span checks support the written rank-161 argument. This example is separate from the restricted 89-element obstruction and is outside both Lean theorems.

Likewise, the seven-base script checks the finite quantities and sufficient constants used with the written cutoff theorem; it does not replace the theorem's proof. Positive-diagonal results and general rank theorems are not additional finite-test claims made by these programs.

All mathematical decisions use exact integers or rational numbers. No SDP numerical optimization is performed. The source and data hashes are recorded in `SOURCE_PROVENANCE.json` and the repository-wide `RELEASE_SHA256SUMS`. The repository's MIT code license also covers this original machine-readable verification data; research prose has separate licensing.
