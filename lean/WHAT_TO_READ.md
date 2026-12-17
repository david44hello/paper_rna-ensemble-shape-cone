# What to read

This folder proves in Lean 4, with Lean's mathematical library (Mathlib), the mathematical results of Section 3 of the paper on convex conic identifiability, background and truncation debiasing, and higher-order invariants for single-molecule RNA probing: Theorems 3.1, 3.2, 3.4, 3.5, 3.7, 3.8, 3.9 and 3.12, Corollaries 3.10 and 3.11, and Remark 3.3, with the exceptions listed under "Not formalized here". The definitions are in [RnaCone/Defs/Model.lean](RnaCone/Defs/Model.lean), [RnaCone/Defs/Program.lean](RnaCone/Defs/Program.lean), [RnaCone/Defs/Masking.lean](RnaCone/Defs/Masking.lean), [RnaCone/Defs/Extra.lean](RnaCone/Defs/Extra.lean) and [RnaCone/Defs/Dual.lean](RnaCone/Defs/Dual.lean); every statement is in [RnaCone/Paper/Statements.lean](RnaCone/Paper/Statements.lean), and [CLAIM_MAP.tsv](CLAIM_MAP.tsv) maps each printed claim to its theorem.

Every theorem below is proved from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). No other axiom, no cited result and no computer check is assumed. The calibration rows of Theorem 3.2 take, as printed, a representation of the true covariances in `F_DNN(p)` as a hypothesis; Theorem 3.1 proves that such a representation exists under the null model.

## Definitions

A read is a vector `x : Fin L → Bool` of mutation calls. Each model of the paper is written out as the law of a read, a nonnegative weight on each read, and every conditional mean, covariance and third central moment given an event (a set of reads) is computed from that law (`condE`, `condCov`, `condCum3`). Conditional quantities are read on events of positive mass, and the ratio formulas, such as (5)–(7), are stated where their denominators are positive.

- The single-structure null `H₀` of Definition 2.1 (`survMass ν k q`): the dose has any probability law `ν` on `[0, ∞)`; given the dose `d`, the adducts are independent with probabilities `1 − e^{−k_i d}`, and an adduct at site `i` is read through with probability `q_i ∈ (0, 1]`. Conditioning on read survival is conditioning on this law.
- Fixed dose (`prodBern p`): independent sites with rates `p_l`. The two-state switch of Theorems 3.8, 3.9 and Corollary 3.11 (`twoState w p1 p2`), and the linear-dose two-state law of Corollary 3.10 (`linDoseLaw`).
- Observed calls `Y = max(X, E)` with background errors independent across sites and independent of the dose and the adducts (and, after reverse transcription, of read survival), before or after reverse transcription (`obsPreMass`, `obsPostMass`), and the pre-RT coupling of Theorem 3.4(2): the product of the two survival-conditioned laws reweighted by `Ψ = ∏ q_l^{−x_l e_l}` (`preLaw`).
- Theorem 3.4(1) and Theorem 3.2 are stated on an arbitrary probability space; the chemical and background call vectors of Theorem 3.4(1) are independent as vectors, with any correlation inside each.
- The cones `K_DNN` and `F_DNN(u)` (`InKdnn`, `InFdnn`), the program value `t*(u)` of (2) (`tStar`, `tStarFree`) and its dual (`DualFeasible`, `dualValue`), the caps `u(α)` of (3) (`uCap`), the orthant statistic (`zOrth`), the Laplace transform of the dose (`laplace`), the Bernoulli divergence (`klBern`) and the surrogate SNR factor (`snrFactor`).

## Proved

- Theorem 3.1 (`thm3_1`): under `H₀` some `Σ ∈ F_DNN(p^chem)` has off-diagonal entries `C_ij^chem`.
- Theorem 3.2(1): weak and strong duality for (2), with the dual normalization `∑ σ_ij (w⁺_ij + w⁻_ij) = 1` at a positive optimum and the zero dual when `t*(u) = 0` (`thm3_2_weak_duality`, `thm3_2_strong_duality`); the Slater point (`thm3_2_slater`); the minimum of (2) is attained (`thm3_2_attained`); on the coverage event `t*(u(α)) ≤ z` (`thm3_2_on_coverage`); the familywise Type-I bound `α` (`thm3_2_type_one`); the union bound `α' + α₀` for caps held at another level (`thm3_2_union_bound`); the universal caps `1/4` and the cap-free cone (`thm3_2_universal_caps`). Theorem 3.2(2): `τ_chem ≤ τ_obs` (`thm3_2_tau_chem_le_obs`) and the read-filter bound (4) with the diagonal bound (`thm3_2_filter_bound`).
- Remark 3.3: over the cap-free cone the program value equals the orthant statistic (`rem3_3_free_eq_orth`), and the diagonally dominant completion lies in `K_DNN` (`rem3_3_completion`).
- Theorem 3.4(1): the survival-ratio inversion (5) and the first-, second- and third-order formulas (6), (7) (`thm3_4_survival_ratio`, `thm3_4_first`, `thm3_4_second`, `thm3_4_third`), and the vanishing without chemistry (`thm3_4_zero_signal`). Theorem 3.4(2): independent pre-RT errors keep Theorem 3.1 on the observed calls (`thm3_4_pre_rt_independent`); the total-variation bound (8) (`thm3_4_tv_bound`); the covariance bounds (9) and (10) (`thm3_4_cov_perturbation`).
- Theorem 3.5(1): the exact covariance under `M_all ≥ 2`, its bracket and its strict negativity for `L ≥ 3` sites with rates in `(0, 1)` (`thm3_5_formula`, `thm3_5_bracket`, `thm3_5_strict_neg`); the case `L = 2` (`thm3_5_two_sites`); the Poisson limit and its sign (`thm3_5_poisson_limit`), the diffuse small-rate asymptotic (`thm3_5_diffuse_limit`) and the limit `−1/9` for three equal rates (`thm3_5_three_equal_limit`). The limits are proved as uniform bounds over all positive rate vectors. Theorem 3.5(2): observability and the decomposition for `m₀ = 2` (`thm3_5_observable`, `thm3_5_decomposition`). Theorem 3.5(3): leave-two-out nonnegativity for the chemical calls, for any event that does not look at the focal sites (`thm3_5_l2o_general`, `thm3_5_l2o`), and for the observed calls before and after reverse transcription (`thm3_5_l2o_observed_pre`, `thm3_5_l2o_observed_post`); at fixed dose with rates in `(0, 1)`, an inclusive upper cap with `m₀ + 1 ≤ M_max < L` gives a strictly negative covariance, and the boundary `M_max = m₀` gives `0` (`thm3_5_inclusive_cap`, `thm3_5_inclusive_cap_boundary`).
- Theorem 3.7: when the zero-dose atom satisfies `ν{0} < 1`, the Laplace transform of the dose is continuous and strictly decreasing with limit `ν{0}` and a strictly decreasing inverse (`thm3_7_laplace`); the degenerate case (`thm3_7_degenerate`); the Laplace-frailty identity (`thm3_7_frailty`); isoreactivity monotonicity (`thm3_7_isoreactivity`); a product equality for one reactive pair forces a point mass and zero covariances (`thm3_7_point_mass`); the read-through envelope (`thm3_7_envelope`); the dose-grid and rate-grid bounds and the nearest node of a uniform grid (`thm3_7_dose_grid`, `thm3_7_rate_grid`, `thm3_7_uniform_grid`).
- Theorem 3.8: the twins have the same mean profile and off-diagonal covariances, for either sign (`thm3_8_twins`); the label swap (`thm3_8_label_swap`); for strictly interior profiles, on the positive branch, the twins are valid profiles for every `w'` in a non-degenerate interval around `w` (`thm3_8_interval`).
- Theorem 3.9 (`thm3_9_occupancy`): for disjoint blocks whose weights have nonzero projected contrasts `α_A, α_B, α_C`, the bridge product is positive, `Γ = (1 − 2w)²/(w(1 − w))`, and the inversion formulas for `max(w, 1 − w)` and `|ln(w/(1 − w))|`.
- Corollary 3.10: `κ_dose ≥ 1` with equality exactly for a constant dose (`cor3_10_kappa`); in the linear-dose law with mean-orthogonal weights and nonzero projected contrasts, the pooled moments, `Γ_orth = κ_dose Γ` and the log-odds bound (`cor3_10_gamma_orth`).
- Corollary 3.11 (`cor3_11_bridge_sign`): `Q_AB Q_AC Q_BC = w³(1 − w)³ α_A² α_B² α_C² ≥ 0` for any real weights.
- Theorem 3.12: `D_KL(a ‖ μ)` decreases strictly on `(0, a)` from `+∞` to `0` (`thm3_12_kl`); the truncation threshold and the equivalent constraint (`thm3_12_trunc`); the inclusive boundary `μ_trunc = τ^{1/L_act}` (`thm3_12_trunc_boundary`); the unique maximizer (15) of the surrogate SNR factor on `(0, m]` (`thm3_12_optimum`); `c₃ > 0` (`thm3_12_c3_pos`).

## Not formalized here

- Theorem 3.12, the variance expansion to order `O(μ)` and the two scaling regimes, which are statements about an asymptotic surrogate; the first-order sparse expansion of (8).
- Statements without a formalized example: caveat (ii) of Theorem 3.5(1), that coordinate independence alone does not suffice in Theorem 3.5(3)(b), that strong dose dispersion can give a positive covariance under an inclusive cap, and that nonlinear saturation can give a negative bridge product (Corollary 3.11).
- The interpretation of `|Λ_surv|` as a free energy and the sample-splitting statements of Theorem 3.9, the statistical procedures of Section 4 and the data analyses of Section 5.

## Where the Lean proof takes another route

- Theorem 3.1: `Σ` is the full covariance matrix of the calls given survival, which is positive semidefinite with diagonal `p_i(1 − p_i)` (the route of Remark 3.3); its off-diagonal entries are nonnegative by Chebyshev's inequality for the tilted dose law, as printed.
- Theorem 3.2(1), attainment: through nested nonempty compact sets.
- Theorem 3.2(1), strong duality: Lean's library has no duality theorem for semidefinite programs, so it is proved here directly: a Hahn–Banach separation of the set of achievable residuals (for `t ≥ 0` and positive semidefinite matrices) from the open negative orthant, with Slater's point forcing a positive coefficient on the objective.
- Theorem 3.4(2)(a): as for Theorem 3.1, `Σ` is the full covariance matrix of the observed calls.
- Theorem 3.5(1), the limits: explicit error bounds, uniform over all rate vectors, for `q₀` against `e^{−λ}`, for `q₁` against `λ q₀`, and for the retained mass and the single-deletion tails, followed by continuity of the quotient; no limits are interchanged.
- Theorem 3.5(1): the sums run over whole reads grouped by their exact set of mutated sites; strict negativity compares each product with the same product with one factor deleted.
- Theorem 3.5(3), inclusive cap: the needed inequalities between neighbouring probabilities of the count are proved by induction over the sites, with strictness from a positive product at the lower end, instead of strict log-concavity of the Poisson-binomial law.
- Theorem 3.7(2), point mass: the dose `d₀` with `e^{−k₁ d₀} = M_{j₁}` is chosen directly and a single nonnegative product is integrated.
- Corollary 3.10, `κ_dose ≥ 1`: the nonnegative quantity `(D − r)²(2D + r)` with `r² = E[D²]` is integrated instead of applying Hölder's inequality; this also gives the case of equality.
- Theorem 3.9: the log odds are inverted with the double-angle identity for the hyperbolic cosine.

## How the release was checked

All checks ran with Lean 4.35.0 and Mathlib 4.35.0 on the release's Lean files.

- The command of [README.md](README.md), `bash scripts/check.sh`, ran from an empty build directory. It builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for the 57 mapped theorems with [AUDIT.md](AUDIT.md). Every theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.
- Lean's kernel replay (`leanchecker`) re-checked every module that declares a theorem.
- The full export of the library's declarations was checked by seven runs of five independent checkers: Lean's own checker in default and paranoid mode, lean4lean, con-leche, con-ron, and NanoDa in two versions (the version bundled with the comparator, and NanoDa 0.4.32). All seven checker runs passed.
- `lake comparator`, in standard and paranoid mode with NanoDa 0.4.32 (see [../comparator/README.md](../comparator/README.md)), confirmed that each of the 57 theorems of `comparator/Challenge.lean` is proved in the library with exactly that statement and only the three standard axioms.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
