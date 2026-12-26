# Math Exposes How One RNA Shape Can Fake Several States

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-23)  
**Permanent record:** https://mathpreprints.org/IONAG.GUDQY  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25457067  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25327591

## Abstract

Single-molecule chemical probing of RNA (DMS-MaPseq and SHAPE-MaP) is widely used to detect alternative RNA conformations, but three effects can make one rigid structure look like several (variation of reagent dose between molecules, background errors masked by chemical adducts, and archival removal of reads with fewer than two mutations), and pairwise statistics cannot tell how much of each state is present. We prove that every rigid structure, under any dose distribution and any multiplicative reverse-transcription read-through, has a covariance matrix in an explicit doubly nonnegative cone, and we give strong-duality semidefinite tests calibrated over joint confidence boxes. An exact survival-ratio inversion removes arbitrarily correlated post-reverse-transcription background errors. At fixed dose, archival read filtering forces strictly negative covariances whenever at least three sites react, and leave-two-out conditioning restores nonnegativity. We also prove a Laplace-transform obstruction that separates local unfolding from dose variation, show that pairwise data cannot pin down a two-state population fraction, and give a scale-free third-order invariant that recovers the two-state occupancy at uniform dose up to relabeling, a rank-one sign test, and design rules for multi-reagent probing. In 100 hostile rigid-structure simulations the tests make no false calls, while standard two-component mixture fitting reports a spurious second state in all 40 cases tested. On public data they flag heterogeneity in all 11 treated adenine-riboswitch libraries analyzed and in HIV-1 RRE RNA in living T cells. Across 133 deep windows from five transcriptome-wide archives, leave-two-out conditioning cuts flagged windows from 123 to 34, of which 29 lie in one ATP-depleted human sample whose cause remains unresolved.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_rna-ensemble-shape-cone/tree/v2/lean (checked with lake comparator using nanoda 0.4.32; registered on Palomar at https://palomar-registry.org/entry?id=PALOMAR-2026-12-23-000134&version=1). All 86 compared statements (the read laws of Section 2, Theorems 3.1, 3.2, 3.4, 3.5, 3.7, 3.8, 3.9 and 3.12, Corollaries 3.10 and 3.11, and the containments of Remark 3.3) are proved using only Lean's three standard axioms, with no result of others assumed. Scope notes: in Theorem 3.5(1), the Poisson and diffuse asymptotic limits (`thm3_5_poisson_limit`, `thm3_5_diffuse_limit`) require strictly positive coordinates throughout (cases with zero nonfocal coordinates are omitted from those two limits); in Theorem 3.5(3), the general conditional covariance identity (`thm3_5_dose_identity`) takes positive event probability as a hypothesis and does not separately derive total-mass positivity for the full-event specialization (the main Theorem 3.1 containment and Theorem 3.2 calibration results are unaffected, with positive box half-width `z > 0` in Theorem 3.2(1)). How close the exponential surrogate in Theorem 3.12 is to the exact survival, Remark 3.6, the folding free energy in Theorem 3.9, the sentence on "no universal sign" in Corollary 3.10, and Sections 4 to 7 (procedures, simulations and data) are not formalized in Lean.

## Contents

- `paper/rna_ensemble_shape_cone_v2.pdf`: the paper (v2, 30 pages).
- `paper/rna_ensemble_shape_cone_v2.tex`: its LaTeX source.
- `paper/figures/fig1_controls_and_psd_separation.pdf, paper/figures/fig2_add_titration_and_q3.pdf, paper/figures/fig3_draco_l2o_spectrum.pdf, paper/figures/fig4_hiv1_rre_and_codesign.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (64 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-23 11:36:13 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981310** (`2026-12-23 13:40:58 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
