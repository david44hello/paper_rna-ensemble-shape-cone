# Kernel axiom audit

Lean reported dependencies for 57 distinct declarations in 58 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 10.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `RnaCone.cor3_10_gamma_orth` | 59 | `Classical.choice`, `Quot.sound`, `propext` |
| `RnaCone.cor3_10_kappa` | 58 | `Classical.choice`, `Quot.sound`, `propext` |
| `RnaCone.cor3_11_bridge_sign` | 60 | `Classical.choice`, `Quot.sound`, `propext` |
| `RnaCone.rem3_3_completion` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `RnaCone.rem3_3_free_eq_orth` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `RnaCone.thm3_1` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `RnaCone.thm3_12_c3_pos` | 66 | `Classical.choice`, `Quot.sound`, `propext` |
| `RnaCone.thm3_12_kl` | 62 | `Classical.choice`, `Quot.sound`, `propext` |
| `RnaCone.thm3_12_optimum` | 65 | `Classical.choice`, `Quot.sound`, `propext` |
| `RnaCone.thm3_12_trunc` | 63 | `Classical.choice`, `Quot.sound`, `propext` |
| `RnaCone.thm3_12_trunc_boundary` | 64 | `Classical.choice`, `Quot.sound`, `propext` |
| `RnaCone.thm3_2_attained` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `RnaCone.thm3_2_filter_bound` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `RnaCone.thm3_2_on_coverage` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `RnaCone.thm3_2_slater` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `RnaCone.thm3_2_strong_duality` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `RnaCone.thm3_2_tau_chem_le_obs` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `RnaCone.thm3_2_type_one` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `RnaCone.thm3_2_union_bound` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `RnaCone.thm3_2_universal_caps` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `RnaCone.thm3_2_weak_duality` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `RnaCone.thm3_4_cov_perturbation` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `RnaCone.thm3_4_first` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `RnaCone.thm3_4_pre_rt_independent` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `RnaCone.thm3_4_second` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `RnaCone.thm3_4_survival_ratio` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `RnaCone.thm3_4_third` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `RnaCone.thm3_4_tv_bound` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `RnaCone.thm3_4_zero_signal` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `RnaCone.thm3_5_bracket` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `RnaCone.thm3_5_decomposition` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `RnaCone.thm3_5_diffuse_limit` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `RnaCone.thm3_5_formula` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `RnaCone.thm3_5_inclusive_cap` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `RnaCone.thm3_5_inclusive_cap_boundary` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `RnaCone.thm3_5_l2o` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `RnaCone.thm3_5_l2o_general` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `RnaCone.thm3_5_l2o_observed_post` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `RnaCone.thm3_5_l2o_observed_pre` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `RnaCone.thm3_5_observable` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `RnaCone.thm3_5_poisson_limit` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `RnaCone.thm3_5_strict_neg` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `RnaCone.thm3_5_three_equal_limit` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `RnaCone.thm3_5_two_sites` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `RnaCone.thm3_7_degenerate` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `RnaCone.thm3_7_dose_grid` | 50 | `Classical.choice`, `Quot.sound`, `propext` |
| `RnaCone.thm3_7_envelope` | 49 | `Classical.choice`, `Quot.sound`, `propext` |
| `RnaCone.thm3_7_frailty` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `RnaCone.thm3_7_isoreactivity` | 46, 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `RnaCone.thm3_7_laplace` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `RnaCone.thm3_7_point_mass` | 47, 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `RnaCone.thm3_7_rate_grid` | 52 | `Classical.choice`, `Quot.sound`, `propext` |
| `RnaCone.thm3_7_uniform_grid` | 51 | `Classical.choice`, `Quot.sound`, `propext` |
| `RnaCone.thm3_8_interval` | 55 | `Classical.choice`, `Quot.sound`, `propext` |
| `RnaCone.thm3_8_label_swap` | 54 | `Classical.choice`, `Quot.sound`, `propext` |
| `RnaCone.thm3_8_twins` | 53 | `Classical.choice`, `Quot.sound`, `propext` |
| `RnaCone.thm3_9_occupancy` | 56 | `Classical.choice`, `Quot.sound`, `propext` |
