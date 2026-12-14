# Counterexamples to the spectral Chvátal conjecture H

**David LaPierre · Version 2 · 13 December 2026**

[Read the paper](main.pdf) · [Single-file LaTeX source](main.tex) · [Technical supplement](supplement.pdf) · [Supplement source](supplement.tex)

[Immutable proof package cited in the paper](https://github.com/Hatsuwr/spectral-chvatal-counterexample/tree/0d257885099e856db1c8e9dad6220acc40c0fafa/paper/v2) · [Original Hexagon paper](https://hexagonmath.org/2612.00756v1)

The two minimum ground sizes satisfy $8 \le n_H \le n_+ \le 21$. Two different 21-point families give the upper bounds. A single 22-point construction yields a strict nonnegative gap on every $n$ with $1 \le r \le n-22$, while including all subsets through size $r$ and none larger than $r+21$. Its certificate has rank at most 40. A related example omits exactly 1,303,170 subsets from the full cube, independent of $n \ge 22$.

## Verify the results

Run these commands from this directory with Python 3.10 or newer. Only the standard library is required.

```sh
python verification/run_all.py --workers 5
```

Omit the worker option to run sequentially. The seven-point enumeration takes most of the time. A complete replay ends with `All checks passed.` The programs use exact arithmetic for the comparisons. Decimals printed to the console are for readability.

| Question | Files and checks |
| --- | --- |
| How does the 22-point example work? | [Projection sums](verification/check_projections.py) for 22 and 36 points. The 36-point family has equal stars. |
| Why do full copies of the cube preserve the bound? | [Full-cube check](verification/check_full_cube.py) verifies complementary projection values, the gain calculation, the average eigenvalue and all 37,128 unordered pairs of types. The proof for arbitrary parameters is algebraic. |
| Are both 21-point certificates strict? | [21-point check](verification/check_21.py) recomputes the signed example, the compact nonnegative example and the original list of deletions. The compact example has 1,164 types and 1,037,686 overlap comparisons. |
| Why are seven points impossible? | [Seven-point proof and data format](verification/seven/README.md). The verifier regenerates 16,353 six-label sections and 4,074 surviving isomorphism classes. It checks exact agreement with the 4,057 pack covers and 17 semidefinite duals in [the certificate file](verification/seven/certificates.jsonl.gz). |
| What is known on eight points? | [Tied stars](verification/three/README.md) and [an arbitrary third layer over all pairs](verification/eight/README.md). Neither result settles the general case. |
| How are the product constructions checked? | [Product checks](verification/check_products.py) for all three original examples and the fixed-pair tag bound in the technical supplement. |

The original [Lean source](https://github.com/Hatsuwr/spectral-chvatal-counterexample/tree/8ff22870ebff39da7787a9af6e256759cb7b9a5a/lean) and [build reports](https://github.com/Hatsuwr/spectral-chvatal-counterexample/actions/runs/47972036862) concern only the 92-point and 89-point split-tag constructions.

After the manuscript was written, the [Lean project](../../lean/README.md) added a [formal proof](../../lean/Signed21Final.lean) of the signed 21-point example in §3.1, including the weighted Hoffman implication. The separate nonnegative example in §3.2 has a written proof and exact checks. There is no claim of minimality, an exact theta optimum or a resolution of Conjecture I.

## Build the manuscripts

Each source is self-contained and uses pdfLaTeX. Compile twice to resolve the internal references. The paper has an inline bibliography and requires no external figures or bibliography file.

```sh
pdflatex main.tex
pdflatex main.tex
pdflatex supplement.tex
pdflatex supplement.tex
```

## Credits and reuse

The project was initiated and directed by David LaPierre (Hatsuwr). [Source notes](SOURCES.md) identify the AI-assisted research contributions, prior versions, changes and limits of human review. The research text is distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) with attribution to David LaPierre and contributors. The verification software and data use the [repository MIT license](LICENSE). Third-party works retain their own licenses.
