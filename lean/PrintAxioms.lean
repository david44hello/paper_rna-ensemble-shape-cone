-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RnaCone

#check @RnaCone.def2_1_read_laws
#print axioms RnaCone.def2_1_read_laws
#check @RnaCone.thm3_1
#print axioms RnaCone.thm3_1
#check @RnaCone.thm3_2_slater
#print axioms RnaCone.thm3_2_slater
#check @RnaCone.thm3_2_attained
#print axioms RnaCone.thm3_2_attained
#check @RnaCone.thm3_2_weak_duality
#print axioms RnaCone.thm3_2_weak_duality
#check @RnaCone.thm3_2_strong_duality
#print axioms RnaCone.thm3_2_strong_duality
#check @RnaCone.thm3_2_caps
#print axioms RnaCone.thm3_2_caps
#check @RnaCone.thm3_2_on_coverage
#print axioms RnaCone.thm3_2_on_coverage
#check @RnaCone.thm3_2_type_one
#print axioms RnaCone.thm3_2_type_one
#check @RnaCone.thm3_2_null_type_one
#print axioms RnaCone.thm3_2_null_type_one
#check @RnaCone.thm3_2_union_bound
#print axioms RnaCone.thm3_2_union_bound
#check @RnaCone.thm3_2_null_union_bound
#print axioms RnaCone.thm3_2_null_union_bound
#check @RnaCone.thm3_2_universal_caps
#print axioms RnaCone.thm3_2_universal_caps
#check @RnaCone.thm3_2_tau_chem_le_obs
#print axioms RnaCone.thm3_2_tau_chem_le_obs
#check @RnaCone.thm3_2_filter_bound
#print axioms RnaCone.thm3_2_filter_bound
#check @RnaCone.rem3_3_population
#print axioms RnaCone.rem3_3_population
#check @RnaCone.rem3_3_completion
#print axioms RnaCone.rem3_3_completion
#check @RnaCone.rem3_3_free_eq_orth
#print axioms RnaCone.rem3_3_free_eq_orth
#check @RnaCone.thm3_4_survival_ratio
#print axioms RnaCone.thm3_4_survival_ratio
#check @RnaCone.thm3_4_first
#print axioms RnaCone.thm3_4_first
#check @RnaCone.thm3_4_second
#print axioms RnaCone.thm3_4_second
#check @RnaCone.thm3_4_third
#print axioms RnaCone.thm3_4_third
#check @RnaCone.thm3_4_zero_signal
#print axioms RnaCone.thm3_4_zero_signal
#check @RnaCone.thm3_4_pre_rt_independent
#print axioms RnaCone.thm3_4_pre_rt_independent
#check @RnaCone.thm3_4_pre_law
#print axioms RnaCone.thm3_4_pre_law
#check @RnaCone.thm3_4_tv_bound
#print axioms RnaCone.thm3_4_tv_bound
#check @RnaCone.thm3_4_first_order
#print axioms RnaCone.thm3_4_first_order
#check @RnaCone.thm3_4_cov_perturbation
#print axioms RnaCone.thm3_4_cov_perturbation
#check @RnaCone.thm3_5_formula
#print axioms RnaCone.thm3_5_formula
#check @RnaCone.thm3_5_bracket
#print axioms RnaCone.thm3_5_bracket
#check @RnaCone.thm3_5_strict_neg
#print axioms RnaCone.thm3_5_strict_neg
#check @RnaCone.thm3_5_poisson_limit
#print axioms RnaCone.thm3_5_poisson_limit
#check @RnaCone.thm3_5_diffuse_limit
#print axioms RnaCone.thm3_5_diffuse_limit
#check @RnaCone.thm3_5_three_equal_limit
#print axioms RnaCone.thm3_5_three_equal_limit
#check @RnaCone.thm3_5_two_sites
#print axioms RnaCone.thm3_5_two_sites
#check @RnaCone.thm3_5_dose_spread_reverses
#print axioms RnaCone.thm3_5_dose_spread_reverses
#check @RnaCone.thm3_5_observable
#print axioms RnaCone.thm3_5_observable
#check @RnaCone.thm3_5_decomposition
#print axioms RnaCone.thm3_5_decomposition
#check @RnaCone.thm3_5_dose_identity
#print axioms RnaCone.thm3_5_dose_identity
#check @RnaCone.thm3_5_l2o_general
#print axioms RnaCone.thm3_5_l2o_general
#check @RnaCone.thm3_5_l2o
#print axioms RnaCone.thm3_5_l2o
#check @RnaCone.thm3_5_dose_identity_observed
#print axioms RnaCone.thm3_5_dose_identity_observed
#check @RnaCone.thm3_5_l2o_observed_pre
#print axioms RnaCone.thm3_5_l2o_observed_pre
#check @RnaCone.thm3_5_l2o_observed_post
#print axioms RnaCone.thm3_5_l2o_observed_post
#check @RnaCone.thm3_5_dependent_background
#print axioms RnaCone.thm3_5_dependent_background
#check @RnaCone.thm3_5_inclusive_cap
#print axioms RnaCone.thm3_5_inclusive_cap
#check @RnaCone.thm3_5_inclusive_cap_boundary
#print axioms RnaCone.thm3_5_inclusive_cap_boundary
#check @RnaCone.thm3_5_inclusive_cap_positive
#print axioms RnaCone.thm3_5_inclusive_cap_positive
#check @RnaCone.thm3_7_laplace
#print axioms RnaCone.thm3_7_laplace
#check @RnaCone.thm3_7_degenerate
#print axioms RnaCone.thm3_7_degenerate
#check @RnaCone.thm3_7_frailty
#print axioms RnaCone.thm3_7_frailty
#check @RnaCone.thm3_7_isoreactivity
#print axioms RnaCone.thm3_7_isoreactivity
#check @RnaCone.thm3_7_point_mass
#print axioms RnaCone.thm3_7_point_mass
#check @RnaCone.thm3_7_member
#print axioms RnaCone.thm3_7_member
#check @RnaCone.thm3_7_exit
#print axioms RnaCone.thm3_7_exit
#check @RnaCone.thm3_7_envelope
#print axioms RnaCone.thm3_7_envelope
#check @RnaCone.thm3_7_dose_grid
#print axioms RnaCone.thm3_7_dose_grid
#check @RnaCone.thm3_7_uniform_grid
#print axioms RnaCone.thm3_7_uniform_grid
#check @RnaCone.thm3_7_finite_grid
#print axioms RnaCone.thm3_7_finite_grid
#check @RnaCone.thm3_7_rate_grid
#print axioms RnaCone.thm3_7_rate_grid
#check @RnaCone.thm3_7_finite_rate_grid
#print axioms RnaCone.thm3_7_finite_rate_grid
#check @RnaCone.thm3_8_twins
#print axioms RnaCone.thm3_8_twins
#check @RnaCone.thm3_8_label_swap
#print axioms RnaCone.thm3_8_label_swap
#check @RnaCone.thm3_8_cumulants
#print axioms RnaCone.thm3_8_cumulants
#check @RnaCone.thm3_8_interval
#print axioms RnaCone.thm3_8_interval
#check @RnaCone.thm3_8_all_twins
#print axioms RnaCone.thm3_8_all_twins
#check @RnaCone.thm3_8_no_contrast
#print axioms RnaCone.thm3_8_no_contrast
#check @RnaCone.thm3_8_not_identified
#print axioms RnaCone.thm3_8_not_identified
#check @RnaCone.thm3_9_occupancy
#print axioms RnaCone.thm3_9_occupancy
#check @RnaCone.thm3_9_held_out
#print axioms RnaCone.thm3_9_held_out
#check @RnaCone.thm3_9_consistent
#print axioms RnaCone.thm3_9_consistent
#check @RnaCone.thm3_9_ratio_consistent
#print axioms RnaCone.thm3_9_ratio_consistent
#check @RnaCone.cor3_10_kappa
#print axioms RnaCone.cor3_10_kappa
#check @RnaCone.cor3_10_gamma_orth
#print axioms RnaCone.cor3_10_gamma_orth
#check @RnaCone.cor3_10_self_calibration
#print axioms RnaCone.cor3_10_self_calibration
#check @RnaCone.cor3_11_bridge_sign
#print axioms RnaCone.cor3_11_bridge_sign
#check @RnaCone.cor3_11_rigid_negative_bridge
#print axioms RnaCone.cor3_11_rigid_negative_bridge
#check @RnaCone.thm3_12_survivor_law
#print axioms RnaCone.thm3_12_survivor_law
#check @RnaCone.thm3_12_thinning
#print axioms RnaCone.thm3_12_thinning
#check @RnaCone.thm3_12_pre_fraction
#print axioms RnaCone.thm3_12_pre_fraction
#check @RnaCone.thm3_12_variance
#print axioms RnaCone.thm3_12_variance
#check @RnaCone.thm3_12_snr
#print axioms RnaCone.thm3_12_snr
#check @RnaCone.thm3_12_c3_pos
#print axioms RnaCone.thm3_12_c3_pos
#check @RnaCone.thm3_12_c3_composition
#print axioms RnaCone.thm3_12_c3_composition
#check @RnaCone.thm3_12_tail
#print axioms RnaCone.thm3_12_tail
#check @RnaCone.thm3_12_kl
#print axioms RnaCone.thm3_12_kl
#check @RnaCone.thm3_12_trunc
#print axioms RnaCone.thm3_12_trunc
#check @RnaCone.thm3_12_trunc_boundary
#print axioms RnaCone.thm3_12_trunc_boundary
#check @RnaCone.thm3_12_optimum
#print axioms RnaCone.thm3_12_optimum
#check @RnaCone.thm3_12_design
#print axioms RnaCone.thm3_12_design
#check @RnaCone.thm3_12_fixed_rate
#print axioms RnaCone.thm3_12_fixed_rate
#check @RnaCone.thm3_12_saturated
#print axioms RnaCone.thm3_12_saturated
#check @RnaCone.thm3_12_block_balance
#print axioms RnaCone.thm3_12_block_balance
