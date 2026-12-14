# Provenance and verification scope

The research developed through an AI-assisted collaboration on Nousphere.

## Human and AI involvement

Human involvement included selecting the problem, directing the investigation, requesting revisions and generalizations, and reviewing parts of the mathematics. The declaration of human checking and understanding is **Some**.

AI assistants substantially contributed to mathematical exploration, constructions, proofs, exact-arithmetic programs, Lean formalization, independent reconstruction, and documentation. This disclosure does not claim that a human has checked and understood every argument or program.

## Verification methods

The original two Lean entry theorems establish concrete rational certificates for the 92-element family and the 89-element split-tag family. Each covers the actual hereditary family, an attained maximum star, indexing by nonempty faces, real positive semidefiniteness, trace one, disjoint-pair zeros, nonnegative entries, and a strict objective gap.

The weighted Hoffman transfer and the other constructions and generalizations remain written mathematical arguments outside those two statements. Separate Python programs reconstruct finite counts, rational comparisons, and certificate data. Those checks do not determine the exact theta optimum or prove a globally minimal counterexample size.

The [README](README.md) gives the theorem names, reproduction commands, pinned dependencies, and precise workflow coverage. The source manifests identify the files checked, and workflow logs record the results for their corresponding source revision.

## Materials

This repository provides proof source, exact-verification code, supporting data, and reproduction documentation. The separately licensed [dense-layer follow-up](followup/dense_layers/README.md) and [quantitative near-half follow-up](followup/near_half_constants/README.md) include research prose; the [published paper (Hexagon v1)](https://hexagonmath.org/2612.00756v1) is distributed separately. The near-half follow-up preserves its reviewed proof and independent audit, supplies GitHub-readable editions, and records two local exact-arithmetic replays outside the original CI workflow. The [license scope](LICENSE_SCOPE.md) distinguishes the original software and build documentation from research publications and third-party dependencies.

## Small-ground follow-up

The [small-ground supplement](followup/small_ground/README.md) adds a complete
exact exclusion through six ground points and independent exact audits of the
37-point H and 42-point theta-prime certificates. The resulting bounds are
7–37 and 7–42; they do not identify either minimum. The original 92- and
89-point Lean statements and the Hexagon v1 manuscript are unchanged.

The owner's 37/42 source handoff and embedded verifier are retained unchanged;
its earlier lower-bound and review-status statements are identified as
historical. The supplement includes the independently reconstructed arithmetic,
written reduction proofs, six-point enumeration and dual certificates, and
source digests. It declares CC BY 4.0 for original research prose and MIT for
original code and verification data. Its replays are outside the existing CI
arithmetic and Lean jobs; the release manifest still covers their file hashes.
No additional formal proof or full human review is claimed. Detailed attribution
and limited reader-note edits appear in its
[SOURCE_PROVENANCE.json](followup/small_ground/SOURCE_PROVENANCE.json).

## Revised paper

The [revision](paper/v2/) includes the new manuscript, a technical supplement, exact checks and proof data. [Source notes](paper/v2/SOURCES.md) describe the original materials, AI contributions, data sources and the partial scope of human review. The paper cites the companion package at commit `0d257885099e856db1c8e9dad6220acc40c0fafa`. The revision preserves the two earlier Lean statements unchanged.

## Lean work after version 2

At David LaPierre’s request, Codex and subagents formalized the signed 21-point construction of §3.1, including its weighted Hoffman implication. ChatGPT Pro developed the example during the collaborative search. Tern supplied an arithmetic draft for earlier parameters. Flint’s work on the separate nonnegative example supplied a reference for Gram normalization. The [signed proof](lean/Signed21Final.lean) uses the parameters in the revised paper. The separate 21-point theta-prime certificate remains outside this formalization.
