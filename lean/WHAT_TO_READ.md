# What to read

This guide explains what the Lean files prove about *Math Exposes How One RNA Shape Can Fake Several States* and where to look.

## The short version

1. All definitions that the statements use are in one file, `RnaCone/Defs.lean`. All statements are in `RnaCone/Paper/Statements.lean`, in the order of the paper.
2. The main statements are repeated in `RnaConeChallenge.lean`, after the definitions, with open proofs. The library proves them under the same names. To trust the compared statements, read this one file. Lean checks the rest.
3. Theorems 3.1, 3.2, 3.4, 3.5, 3.7, 3.8, 3.9 and 3.12, Corollaries 3.10 and 3.11 and the containment statements of Remark 3.3 are proved. Four remarks stand under "What is not here". 86 statements are compared. Seven more are proved in the library only. They are steps to compared theorems or more general forms of them, and `CLAIM_MAP.tsv` marks them with `no` in the last column.
4. No result of others is assumed, and there is no custom axiom. What is not here stands at the end of this guide.

## The model

A read is `x : Fin L → Bool`. A read law is a nonnegative weight on each read, and `condE`, `condCov` and `condCum3` are the mean, the covariance and the third central moment given an event.

- **Rigid RNA** (`survMass ν k q`): the dose has any probability law `ν` on $[0,\infty)$. Given the dose $d$ the adducts are independent with the probabilities $1-e^{-k_i d}$, and an adduct at site $i$ is read through with probability $q_i$. The weight of a read is its probability together with survival.
- **Fixed dose** (`prodBern p`): independent sites with the rates `p`.
- **Two-state switch** (`twoState w p1 p2`): the law of the surviving reads, with the fraction `w` of state 1. In Theorem 3.12 the switch starts before reverse transcription (`switchMass`), and `thm3_12_survivor_law` proves that its surviving reads have this form.
- **Observed calls** $Y=\max(X,E)$: `obsPreMass` with the background before reverse transcription, `obsPostMass` after it.

Given the dose or the state, these weights are products over the sites. `def2_1_read_laws` and `thm3_4_pre_law` derive them from independent adducts, an independent background with independent sites and read-through with probability $q_i$ for each called site.

Theorems 3.2 and 3.4 (1) and the consistency part of Theorem 3.9 are stated on an arbitrary probability space.

## The main theorems

| Paper | Lean | File in `RnaCone/Proofs` |
| --- | --- | --- |
| Theorem 3.1: containment | `thm3_1`, with the identity of its proof in `thm3_5_dose_identity` | `Containment`, `DoseGiven` |
| Theorem 3.2 (1): the program and its dual | `thm3_2_slater`, `thm3_2_attained`, `thm3_2_weak_duality`, `thm3_2_strong_duality` | `Program`, `WeakDuality`, `StrongDuality` |
| Theorem 3.2 (1): calibration | `thm3_2_caps`, `thm3_2_on_coverage`, `thm3_2_null_type_one`, `thm3_2_null_union_bound`, `thm3_2_universal_caps` | `Program`, `Links` |
| Theorem 3.2 (2): filtered reads | `thm3_2_tau_chem_le_obs`, `thm3_2_filter_bound` | `Program` |
| Remark 3.3 | `rem3_3_population`, `rem3_3_completion`, `rem3_3_free_eq_orth` | `Links`, `Orthant` |
| Theorem 3.4 (1): exact inversion | `thm3_4_survival_ratio`, `thm3_4_first`, `thm3_4_second`, `thm3_4_third`, `thm3_4_zero_signal` | `Background` |
| Theorem 3.4 (2): errors before reverse transcription | `thm3_4_pre_rt_independent`, `thm3_4_pre_law`, `thm3_4_tv_bound`, `thm3_4_first_order`, `thm3_4_cov_perturbation` | `Observed`, `Links`, `Coupling`, `FirstOrder`, `Perturbation` |
| Theorem 3.5 (1): negative bias | `thm3_5_formula`, `thm3_5_bracket`, `thm3_5_strict_neg`, `thm3_5_poisson_limit`, `thm3_5_diffuse_limit`, `thm3_5_three_equal_limit`, `thm3_5_two_sites`, `thm3_5_dose_spread_reverses` | `ReadTruncation`, `PoissonLimit`, `DiffuseLimit`, `FiniteCases`, `ExactExamples` |
| Theorem 3.5 (2): observability | `thm3_5_observable`, `thm3_5_decomposition` | `ReadTruncation` |
| Theorem 3.5 (3): leave two out | `thm3_5_dose_identity`, `thm3_5_l2o_general`, `thm3_5_l2o`, `thm3_5_dose_identity_observed`, `thm3_5_l2o_observed_pre`, `thm3_5_l2o_observed_post`, `thm3_5_dependent_background` | `DoseGiven`, `Containment`, `Observed`, `ExactExamples` |
| Theorem 3.5 (3): inclusive cap | `thm3_5_inclusive_cap`, `thm3_5_inclusive_cap_boundary`, `thm3_5_inclusive_cap_positive` | `InclusiveCap`, `ExactExamples` |
| Theorem 3.7 | `thm3_7_laplace`, `thm3_7_degenerate`, `thm3_7_frailty`, `thm3_7_isoreactivity`, `thm3_7_point_mass`, `thm3_7_member`, `thm3_7_exit`, `thm3_7_envelope`, `thm3_7_finite_grid`, `thm3_7_finite_rate_grid` | `Laplace`, `DoseFamily` |
| Theorem 3.8 | `thm3_8_twins`, `thm3_8_label_swap`, `thm3_8_cumulants`, `thm3_8_all_twins`, `thm3_8_no_contrast`, `thm3_8_not_identified` | `Switch`, `AllTwins` |
| Theorem 3.9 | `thm3_9_occupancy`, `thm3_9_held_out`, `thm3_9_consistent`, `thm3_9_ratio_consistent` | `Switch`, `HeldOut` |
| Corollary 3.10 | `cor3_10_kappa`, `cor3_10_gamma_orth`, `cor3_10_self_calibration` | `DoseLaw`, `Orthogonal`, `Calibration` |
| Corollary 3.11 | `cor3_11_bridge_sign`, `cor3_11_rigid_negative_bridge` | `Switch`, `ExactExamples` |
| Theorem 3.12: small rates | `thm3_12_survivor_law`, `thm3_12_thinning`, `thm3_12_pre_fraction`, `thm3_12_variance`, `thm3_12_snr`, `thm3_12_c3_pos`, `thm3_12_c3_composition` | `SurvivorLaw`, `BlockMoments`, `SparseRegime`, `FiniteCases`, `PanelDesign` |
| Theorem 3.12: the best rate | `thm3_12_tail`, `thm3_12_kl`, `thm3_12_trunc`, `thm3_12_trunc_boundary`, `thm3_12_design` | `TailBound`, `Design`, `PanelDesign` |
| Theorem 3.12: two scaling laws | `thm3_12_fixed_rate`, `thm3_12_saturated`, `thm3_12_block_balance` | `PanelDesign` |

`CLAIM_MAP.tsv` lists every claim with its Lean name and its conditions.

## Where the Lean proof differs from the paper

1. **Theorem 3.1.** The matrix $\Sigma$ is the full covariance matrix of the calls of the surviving reads. It is positive semidefinite with the diagonal $p_i(1-p_i)$, as in Remark 3.3. The entries off the diagonal are nonnegative by Chebyshev's inequality for the dose law of the surviving reads, as printed.
2. **Theorem 3.2 (1), strong duality.** Mathlib has no duality theorem for semidefinite programs. It is proved here with a separation of convex sets, and Slater's point gives the positive coefficient of the objective.
3. **Theorem 3.5 (1), the limits.** Explicit error bounds (`thm3_5_poisson_limit`, `thm3_5_diffuse_limit`) that are uniform over all strictly positive rate vectors (`p_i > 0` for every site; cases with zero nonfocal coordinates are omitted from those two limit statements). No limits are interchanged. In Theorem 3.5 (3), `thm3_5_dose_identity` takes positive event probability as a hypothesis and passes it through for the full-event specialization rather than deriving total-mass positivity separately (the main Theorem 3.1 containment and Theorem 3.2 calibration results are unaffected; Theorem 3.2(1) uses positive box half-width `z > 0`).
4. **Theorem 3.5 (3), the inclusive cap.** Inequalities between neighboring probabilities of the count are proved by induction over the sites. The strict log-concavity of the count is not used.
5. **The existence statements** (`thm3_5_dose_spread_reverses`, `thm3_5_inclusive_cap_positive`, `thm3_5_dependent_background`, `cor3_11_rigid_negative_bridge`). The proofs give examples with rational read weights. Lean's kernel computes the covariances exactly by summing over all reads.
6. **Corollary 3.10.** Instead of Hölder's inequality the nonnegative quantity $(D-r)^2(2D+r)$ with $r^2=E[D^2]$ is integrated. This also gives the case of equality.
7. **Theorem 3.12, the leading variance.** The moments of the blocks are computed exactly for the law of the surviving reads. The limit $\mu\to0$ is taken in the resulting rational functions of $\mu$.

## What is not here

- That the leave-two-out covariances of all pairs need not form one positive semidefinite matrix, because the dose law depends on the pair (Remark 3.6). The theorems are about each pair on its own.
- $|\Lambda_{\rm surv}|$ as a folding free energy (Theorem 3.9). This is an interpretation in physics.
- That the errors of the invariant have no universal sign outside the linear regime with mean-orthogonal weights (Corollary 3.10). `cor3_11_rigid_negative_bridge` shows one effect of a saturating response: the product of the bridges can be negative.
- How close the exponential surrogate $\tilde N_{\rm surv}$ is to the exact number of surviving reads (Theorem 3.12). The paper replaces one by the other and makes no claim about the error. The optimum and the scaling laws are statements about the surrogate. `thm3_12_snr` says that the surrogate ratio is the leading term of the true signal divided by the true standard deviation for $\tilde N_{\rm surv}$ reads.
- The procedures of Section 4, the data of Section 5 and the open questions.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
