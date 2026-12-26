<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-23-000134](https://palomar-registry.org/entry?id=PALOMAR-2026-12-23-000134&version=1).**

The formalized main theorems are proved using only Lean's three standard axioms, with no external results assumed (scope exceptions listed below).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 23, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_rna-ensemble-shape-cone/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization: Math Exposes How One RNA Shape Can Fake Several States

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_rna-ensemble-shape-cone).

This folder proves the theorems, corollaries and the containment remark of Section 3 of the paper. The subject is single-molecule chemical probing of RNA: a read is a vector of mutation calls, and the question is what the covariances and third moments of the calls say about the number of shapes of the molecule.

- **Theorems 3.1 and 3.2.** A rigid RNA, under any dose law and any positive read-through probabilities, has a covariance matrix in a doubly nonnegative cone with variance caps. The semidefinite program for this cone has strong duality for positive caps and standard errors. If the confidence box covers the true values with probability $1-\alpha$, the test rejects a rigid RNA with probability at most $\alpha$. If a filter discards the fraction $\tau$ of the reads, each covariance of the kept reads differs from the original one divided by $1-\tau$ by at most $\tau(1+\tau)/(1-\tau)$.
- **Theorem 3.4.** Background errors that are independent of the chemistry among the surviving reads are removed exactly with a control library that has the same background law, whatever the correlations between them, on every set of sites that is free of background errors with positive probability. For errors that arise before reverse transcription there are explicit bounds.
- **Theorem 3.5.** At a fixed dose, keeping only reads with at least two mutations makes the covariance of any two different sites strictly negative if there are at least three sites and every rate is strictly between 0 and 1; the Poisson and diffuse asymptotic limits (`thm3_5_poisson_limit`, `thm3_5_diffuse_limit`) require strictly positive coordinates throughout (cases with zero nonfocal coordinates are omitted). Leaving the two sites out of the count restores nonnegative covariances for a rigid RNA under any dose law for every event of positive probability that does not look at the two sites (for the full-event specialization of the general conditional identity `thm3_5_dose_identity`, positive total mass is passed as a hypothesis rather than derived separately; the main Theorem 3.1 containment and Theorem 3.2 calibration results are unaffected).
- **Theorem 3.7.** If every adduct is read through, the zero-mutation probabilities of a rigid RNA are values of one Laplace transform. Then a positive covariance of one pair together with a zero covariance of another reactive pair is impossible.
- **Theorems 3.8 and 3.9, Corollaries 3.10 and 3.11.** Means and pair covariances do not determine the fraction of a two-state switch. At a uniform dose a ratio of third and second moments of three disjoint blocks determines it up to relabeling, if each block has a nonzero weighted contrast. A spread of the dose multiplies the ratio by a factor $\ge 1$ in the linear regime with mean-orthogonal weights. For a two-state switch at a uniform dose the product of the three bridges between disjoint blocks is nonnegative.
- **Theorem 3.12.** The leading variance and signal of the third-order statistic at small modification rates, the unique best rate for the resulting surrogate if the relative contrast is positive and the state fraction is not 1/2, and two scaling laws for larger probing panels.

**What is assumed.** No result of others and no custom axiom. In Theorem 3.5(1), the Poisson and diffuse limits require strictly positive coordinates throughout (omitting zero nonfocal-coordinate cases); in Theorem 3.5(3), `thm3_5_dose_identity` takes positive event probability as a hypothesis rather than deriving total-mass positivity for the full-event specialization; Theorem 3.2(1) uses positive box half-width `z > 0` (the main Theorem 3.1 containment and Theorem 3.2 calibration results are unaffected). [CLAIM_MAP.tsv](CLAIM_MAP.tsv) lists the hypotheses of every statement, and [AUDIT_NOTES.md](AUDIT_NOTES.md) explains where a condition of the paper had to be made precise.

All proofs use only Lean's three standard axioms. The one file with open proofs is `RnaConeChallenge.lean`. It states the compared theorems for an independent check with `lake comparator`. Start with [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
```

The last line must be `PASS Build, source scan and mapped declaration audit.` The script scans the sources, builds the library and `RnaConeSolution`, and compares the axiom reports of the declarations in `CLAIM_MAP.tsv` with `AUDIT.md`. It does not build `RnaConeChallenge`. The comparator checks that file separately.

The library depends on Mathlib only.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
