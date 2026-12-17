# Lean proofs: conic identifiability, background and truncation debiasing, and higher-order invariants for single-molecule RNA probing

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_rna-ensemble-shape-cone).

This folder proves in Lean 4, with Lean's mathematical library, the mathematical results of Section 3 of the paper: the conic containment of Theorem 3.1 under any dose law and multiplicative read-through, the strong duality and the calibration of the conic test in Theorem 3.2 and Remark 3.3, the exact background inversion and the pre-RT bounds of Theorem 3.4, the truncation bias, its limits and the leave-two-out correction of Theorem 3.5, the Laplace-frailty obstruction of Theorem 3.7, the reactivity-blindness twins and the triple-cumulant occupancy invariant of Theorems 3.8 and 3.9 with Corollaries 3.10 and 3.11, and the exact optimization of Theorem 3.12. They are proved from Lean's three standard axioms, with no other axiom, no cited result and no computer check assumed. The asymptotic surrogate expansions of Theorem 3.12 and the statistical and experimental Sections 4 and 5 are not formalized here.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 57 distinct declarations across 58 mapped rows (10 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
