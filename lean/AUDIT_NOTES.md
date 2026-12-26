# Notes on scope

## Results of others

None is assumed. The theorems have no hypothesis that stands for a published result, and the library declares no axiom. The occupancy identity of Theorem 3.9 is known for binary tree models (Zwiernik and Smith). It is proved here.

## Conditions that are more precise than the print

1. **Theorem 3.5 (1).** `thm3_5_formula` asks that reads with at least two mutations have positive probability. A positive total rate is not enough for this: with one reactive site the event is impossible. The Poisson and diffuse limits (`thm3_5_poisson_limit`, `thm3_5_diffuse_limit`) require strictly positive coordinates throughout (cases with zero nonfocal coordinates are omitted).
2. **Theorem 3.5 (3), full-event specialization.** `thm3_5_dose_identity` states the general conditional identity for any event of positive probability that does not look at the two focal sites, taking positive event probability as a hypothesis; it does not separately derive positivity of total surviving mass for the full-event specialization (the main Theorem 3.1 containment and Theorem 3.2 calibration results are unaffected, with positive box half-width `z > 0` in Theorem 3.2(1)).
2. **Theorem 3.7 (2).** The pair with the zero covariance must be reactive (`thm3_7_exit`). Two sites that never react have the covariance 0 in every rigid RNA.
3. **Theorem 3.7 (3).** The last node of a finite grid must be at least $d_{\max}-\Delta d/2$ (`thm3_7_finite_grid`), and the same holds for the rates. Otherwise the largest dose is too far from the grid.
4. **Theorem 3.8.** The feasible fractions $w'$ are one closed interval around $w$ for the sign $+$, and its reflection $w'\mapsto 1-w'$ for the sign $-$ (`thm3_8_all_twins`). The label swap $w'=1-w$ lies in the second one.
5. **Theorem 3.12 (a).** The factor $\beta^3$ belongs to the product of the three block sizes, for example if each block grows by $\beta$. The signal-to-noise ratio carries the factor $e^{-\frac12(1-q)\Delta L\,\mu}$, and the read depth for the same ratio carries $e^{+(1-q)\Delta L\,\mu}$ (`thm3_12_fixed_rate`).
6. **Corollary 3.10.** The calibration of $\kappa_{\rm dose}$ needs three different sites that react and do not switch (`cor3_10_self_calibration`).
7. **Theorem 3.2 (1).** Read backwards, `thm3_2_on_coverage` gives the certificate: if $t^*(\mathbf u(\alpha))>z$, no $(p,C)$ of the box has a representation in $\mathcal F_{\rm DNN}(p)$.

## Conventions

- A weight that includes survival is not normalized. `condE`, `condCov` and `condCum3` divide by the total weight of the event.
- `thinRate q r` is $qr/(1-(1-q)r)$, the rate of a site among the surviving reads.
- `doseGiven ν W A` is the law of the dose given that the read lies in `A` and survives. For all reads it is the measure $\tilde\nu$ of Theorem 3.1, for $\{M_{-ij}\ge m_0\}$ it is $\tilde\nu_{ij}$ of Theorem 3.5.
- $O(\mu)$ means `=O[𝓝[>] 0]`, a bound by a constant times $\mu$ for all small $\mu>0$. The constant may depend on all other parameters.
- In Theorem 3.12 the fraction $w$ of the surviving reads is fixed. The fraction before reverse transcription is then a function of $\mu$, and `thm3_12_pre_fraction` proves that it exists, is unique and tends to $w$.
- `cThree` is $c_3(w,\delta_{\rm rel},\mathbf s)$. `thm3_12_c3_pos` says that it is positive. The two scaling theorems have its values for the two panels as positive parameters.
- `chernoffBound` has the three cases of the paper, `klBern` is the divergence of two Bernoulli laws.
- `plugCov` and `plugCum3` are the central moments of the empirical law with the divisor $n$. The mean "given the first reads" in `thm3_9_held_out` is a quotient of two sums over the second reads.
- The far pairs of a program are any finite set `P` of pairs $i<j$. The distance $\delta$ is not needed.

## Lean's default values

- A quotient with denominator 0 is 0. The theorems about conditional covariances assume an event of positive probability, or prove it (`thm3_5_inclusive_cap_boundary`), or their conditions on the rates imply it, or a strict sign excludes the value 0.
- `tStar` and `tStarFree` are infima of sets of real numbers, and the infimum of an empty set is 0 in Lean. With positive caps and standard errors the set is not empty and the infimum is attained (`thm3_2_attained`). In the statements on error probabilities the standard errors are positive, so $\Sigma=0$ is feasible.
- `uCap` is a supremum. If the clipped interval is empty, it is 0. This can happen only if an estimate lies outside $[0,1]$ by more than $z\sigma$, and then the box contains no vector of probabilities. The two error bounds count this case as a rejection, so they do not depend on the value 0.
- The measure of a set that is not measurable is its outer measure. The bounds of Theorem 3.2 hold in this sense without any condition on the estimators, except that the coverage event is measurable in `thm3_2_null_type_one`.
- The logarithms and divergences are used for arguments where they are defined. `klBern 1 μ` contains the term $0\cdot\log 0$, which is 0, as in the paper.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
