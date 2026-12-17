# Math Exposes How One RNA Shape Can Fake Several States

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1` (December 17, 2026)

This repository contains the frozen manuscript (`v1`), public LaTeX source with figures and bibliography, and Lean 4 formalization companion (`lean/` and `comparator/`) for *Math Exposes How One RNA Shape Can Fake Several States*.

## Summary

Single-molecule chemical probing of RNA (DMS-MaPseq and SHAPE-MaP) is widely used to detect alternative RNA conformations, yet reagent dose heterogeneity across molecules, multiplicative masking of correlated background errors, and archival left-truncation (`≥ 2` mutations) can each make one rigid RNA structure appear multi-state, while pairwise statistics alone cannot identify two-state population fractions. We prove that every rigid structure under any dose distribution and any multiplicative reverse-transcription read-through lies in an explicit variance-capped doubly nonnegative covariance cone with strong-duality semidefinite tests; derive an exact all-order survival-ratio inversion for correlated post-RT background errors; prove strict negative bias under archival left-truncation at fixed dose for `≥ 3` reactive sites alongside Leave-Two-Out conditioning restoring nonnegativity; establish a Laplace-transform obstruction separating local unfolding from dose variation; and give a scale-free third-order invariant recovering two-state occupancy at uniform dose, a rank-one sign test, and multi-reagent design rules. In `100` hostile rigid-structure simulations, the tests make no false calls (where standard two-component mixture fitting reports a spurious second state in all `40` cases tested); on public data they flag heterogeneity in all `11` treated adenine-riboswitch libraries analyzed and in HIV-1 RRE RNA in living T cells; and across `133` deep windows from five transcriptome-wide archives, leave-two-out conditioning cuts flagged archival windows from `123` to `34`, of which `29` lie in one ATP-depleted human sample whose cause remains unresolved.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/rna_ensemble_shape_cone_v1.pdf` | Frozen `v1` manuscript PDF (30 pages) |
| `paper/rna_ensemble_shape_cone.tex` | Public LaTeX source for `v1` |
| `paper/references.bib` | BibTeX bibliography for `v1` |
| `paper/figures/` | Four publication figure PDFs (`fig1_controls_and_psd_separation.pdf`, `fig2_add_titration_and_q3.pdf`, `fig3_draco_l2o_spectrum.pdf`, `fig4_hiv1_rre_and_codesign.pdf`) |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`57` mapped declarations across `38` `.lean` files, `0` custom axioms, `0` cited axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, bibliography, figures, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`57` declarations across `58` mapped rows, `0` custom axioms, `0` cited axioms; `7` rows explicitly not formalized + `3` not counted remain in paper):** The conic results of Theorems 3.1 and 3.2 and Remark 3.3, the inversion and error bounds of Theorem 3.4, the truncation formulas, limits, and covariance signs of Theorem 3.5, the transform results of Theorem 3.7, the population identities and bounds of Theorems 3.8 and 3.9 and Corollaries 3.10 and 3.11, and the threshold and interval optimum of Theorem 3.12 are proved in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) from Lean's three standard axioms alone (`propext`, `Classical.choice`, `Quot.sound`) and checked with `lake comparator` using `nanoda 0.4.32`. Explicitly outside the formalization (`7` rows) are the first-order sparse expansion in Theorem 3.4(2)(b), four existence/counterexample remarks in Theorems 3.5 and 3.11, the free-energy physics and sample splitting of Theorem 3.9, and the variance surrogate and scaling regimes of Theorem 3.12; Sections 4–5 statistical procedures and data analyses and Section 7 open questions and conjecture are not counted. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
