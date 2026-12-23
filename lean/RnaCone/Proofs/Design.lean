-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RnaCone.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Order.Filter.AtTopBot.Field
public import Mathlib.Topology.Order.LeftRightNhds

/-!
# Theorem 3.12: the Bernoulli KL divergence, the truncation level and the design optimum

Proofs of the rows `thm3_12_kl`, `thm3_12_trunc`, `thm3_12_trunc_boundary`, `thm3_12_optimum`.
-/

public section

namespace RnaCone

open Filter Topology

/-! ## The Bernoulli KL divergence on `(0, a)` -/

/-- On `(0, 1)` the divergence splits into logarithms (the `a = 1` case is `0 * _ = 0`). -/
lemma klBern_eq_logs {a μ : ℝ} (ha : 0 < a ∧ a ≤ 1) (hμ : 0 < μ) (hμ1 : μ < 1) :
    klBern a μ = a * Real.log a - a * Real.log μ +
      ((1 - a) * Real.log (1 - a) - (1 - a) * Real.log (1 - μ)) := by
  unfold klBern
  rw [Real.log_div ha.1.ne' hμ.ne']
  rcases ha.2.lt_or_eq with h | h
  · rw [Real.log_div (by linarith) (by linarith)]
    ring
  · subst h
    simp

/-- `y - x ≤ y (log y - log x)` for `0 < x < y` (from `log t ≤ t - 1`). -/
lemma log_gap_lower_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    y - x ≤ y * (Real.log y - Real.log x) := by
  have h1 := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hy.le
  have hy0 : y ≠ 0 := hy.ne'
  have h3 : y * (x / y - 1) = x - y := by field_simp
  nlinarith

/-- `(1 - y) (log (1 - x) - log (1 - y)) ≤ y - x` for `x, y < 1`. -/
lemma log_gap_upper_le {x y : ℝ} (hx : x < 1) (hy : y < 1) :
    (1 - y) * (Real.log (1 - x) - Real.log (1 - y)) ≤ y - x := by
  have hx1 : 0 < 1 - x := by linarith
  have hy1 : 0 < 1 - y := by linarith
  have h1 := Real.log_le_sub_one_of_pos (div_pos hx1 hy1)
  rw [Real.log_div hx1.ne' hy1.ne'] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hy1.le
  have hy0 : 1 - y ≠ 0 := hy1.ne'
  have h3 : (1 - y) * ((1 - x) / (1 - y) - 1) = y - x := by field_simp; ring
  nlinarith

lemma klBern_strictAntiOn {a : ℝ} (ha : 0 < a ∧ a ≤ 1) :
    StrictAntiOn (klBern a) (Set.Ioo 0 a) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := hx.1
  have hy0 : 0 < y := hy.1
  have hya : y < a := hy.2
  have hy1 : y < 1 := lt_of_lt_of_le hya ha.2
  have hx1 : x < 1 := lt_trans hxy hy1
  rw [klBern_eq_logs ha hx0 hx1, klBern_eq_logs ha hy0 hy1]
  have hA := log_gap_lower_le hx0 hy0
  have hB := log_gap_upper_le hx1 hy1
  have hA' := mul_le_mul_of_nonneg_left hA (mul_nonneg ha.1.le (by linarith : (0 : ℝ) ≤ 1 - y))
  have hB' := mul_le_mul_of_nonneg_left hB (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - a) hy0.le)
  have hpos : 0 < (y - x) * (a - y) := mul_pos (by linarith) (by linarith)
  have hP : 0 < y * (1 - y) := mul_pos hy0 (by linarith)
  have key : 0 < y * (1 - y) * (a * (Real.log y - Real.log x) -
      (1 - a) * (Real.log (1 - x) - Real.log (1 - y))) := by
    nlinarith
  have hQ : 0 < a * (Real.log y - Real.log x) -
      (1 - a) * (Real.log (1 - x) - Real.log (1 - y)) := by
    by_contra hneg
    have hneg' := not_lt.mp hneg
    nlinarith
  linarith

/-- The first summand of `klBern a` is continuous away from `μ = 0`. -/
lemma klBern_term1_continuousAt {a μ0 : ℝ} (ha : a ≠ 0) (hμ : μ0 ≠ 0) :
    ContinuousAt (fun μ => a * Real.log (a / μ)) μ0 := by
  apply ContinuousAt.mul continuousAt_const
  apply ContinuousAt.log
  · exact continuousAt_const.div continuousAt_id hμ
  · exact div_ne_zero ha hμ

/-- The second summand of `klBern a` is continuous away from `μ = 1`, and everywhere if `a = 1`. -/
lemma klBern_term2_continuousAt {a μ0 : ℝ} (h : a = 1 ∨ μ0 ≠ 1) :
    ContinuousAt (fun μ => (1 - a) * Real.log ((1 - a) / (1 - μ))) μ0 := by
  by_cases ha : a = 1
  · subst ha
    simp only [sub_self, zero_mul]
    exact continuousAt_const
  · have hμ : μ0 ≠ 1 := h.resolve_left ha
    apply ContinuousAt.mul continuousAt_const
    apply ContinuousAt.log
    · exact continuousAt_const.div (continuousAt_const.sub continuousAt_id)
        (sub_ne_zero.mpr (Ne.symm hμ))
    · exact div_ne_zero (sub_ne_zero.mpr (Ne.symm ha)) (sub_ne_zero.mpr (Ne.symm hμ))

lemma klBern_continuousAt {a μ0 : ℝ} (ha : a ≠ 0) (hμ : μ0 ≠ 0) (h : a = 1 ∨ μ0 ≠ 1) :
    ContinuousAt (klBern a) μ0 :=
  (klBern_term1_continuousAt ha hμ).add (klBern_term2_continuousAt h)

lemma klBern_self {a : ℝ} (ha : a ≠ 0) : klBern a a = 0 := by
  unfold klBern
  rw [div_self ha, Real.log_one, mul_zero, zero_add]
  rcases eq_or_ne a 1 with h | h
  · subst h
    simp
  · rw [div_self (sub_ne_zero.mpr (Ne.symm h)), Real.log_one, mul_zero]

theorem thm3_12_kl_proved (a : ℝ) (ha : 0 < a ∧ a ≤ 1) :
    StrictAntiOn (klBern a) (Set.Ioo 0 a) ∧ Tendsto (klBern a) (𝓝[>] 0) atTop ∧
      Tendsto (klBern a) (𝓝[<] a) (𝓝 0) := by
  refine ⟨klBern_strictAntiOn ha, ?_, ?_⟩
  · have hdiv : Tendsto (fun μ : ℝ => a / μ) (𝓝[>] 0) atTop := by
      simpa [div_eq_mul_inv] using (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop ha.1
    have h1 : Tendsto (fun μ => a * Real.log (a / μ)) (𝓝[>] 0) atTop :=
      (Real.tendsto_log_atTop.comp hdiv).const_mul_atTop ha.1
    have h2 : Tendsto (fun μ => (1 - a) * Real.log ((1 - a) / (1 - μ))) (𝓝[>] 0)
        (𝓝 ((1 - a) * Real.log ((1 - a) / (1 - 0)))) :=
      (klBern_term2_continuousAt (a := a) (μ0 := 0)
        (Or.inr zero_ne_one)).tendsto.mono_left nhdsWithin_le_nhds
    exact h1.atTop_add h2
  · have h := (klBern_continuousAt ha.1.ne' ha.1.ne' (eq_or_ne a 1)).tendsto
    rw [klBern_self ha.1.ne'] at h
    exact h.mono_left nhdsWithin_le_nhds

/-! ## The truncation level -/

theorem thm3_12_trunc_proved (a : ℝ) (ha : 0 < a ∧ a ≤ 1) (n : ℝ) (hn : 0 < n) (τ : ℝ)
    (hτ : 0 < τ ∧ τ < 1) :
    ∃! μt : ℝ, μt ∈ Set.Ioo 0 a ∧ n * klBern a μt = Real.log (1 / τ) ∧
      ∀ μ ∈ Set.Ioo 0 a, (Real.exp (-(n * klBern a μ)) ≤ τ ↔ μ ≤ μt) := by
  obtain ⟨hanti, hzero, hlim⟩ := thm3_12_kl_proved a ha
  have hlogτ : Real.log (1 / τ) = -Real.log τ := by rw [one_div, Real.log_inv]
  have hcpos : 0 < Real.log (1 / τ) := by
    rw [hlogτ]
    exact neg_pos.mpr (Real.log_neg hτ.1 hτ.2)
  set c := Real.log (1 / τ) with hc
  -- a point near `0` where `n K > c`
  have hev0 : ∀ᶠ μ in 𝓝[>] 0, c < n * klBern a μ ∧ μ ∈ Set.Ioo 0 a :=
    ((hzero.const_mul_atTop hn).eventually_gt_atTop c).and (Ioo_mem_nhdsGT ha.1)
  obtain ⟨x0, hx0K, hx0⟩ := hev0.exists
  -- a point near `a` where `n K < c`
  have hlimn : Tendsto (fun μ => n * klBern a μ) (𝓝[<] a) (𝓝 0) := by
    simpa using hlim.const_mul n
  have hev1 : ∀ᶠ μ in 𝓝[<] a, n * klBern a μ < c ∧ μ ∈ Set.Ioo 0 a :=
    (hlimn.eventually_lt_const hcpos).and (Ioo_mem_nhdsLT ha.1)
  obtain ⟨x1, hx1K, hx1⟩ := hev1.exists
  have hx01 : x0 < x1 := by
    by_contra hle
    have hle' : x1 ≤ x0 := not_lt.mp hle
    have := hanti.antitoneOn hx1 hx0 hle'
    nlinarith
  -- continuity on `[x0, x1] ⊆ (0, a) ⊆ (0, 1)`
  have hsub : Set.Icc x0 x1 ⊆ Set.Ioo 0 a := fun μ hμ =>
    ⟨lt_of_lt_of_le hx0.1 hμ.1, lt_of_le_of_lt hμ.2 hx1.2⟩
  have hcont : ContinuousOn (fun μ => n * klBern a μ) (Set.Icc x0 x1) := by
    intro μ hμ
    have hμ' := hsub hμ
    have hμ1 : μ < 1 := lt_of_lt_of_le hμ'.2 ha.2
    exact (continuousAt_const.mul
      (klBern_continuousAt ha.1.ne' hμ'.1.ne' (Or.inr hμ1.ne))).continuousWithinAt
  obtain ⟨μt, hμt, hfμt⟩ :=
    intermediate_value_Icc' hx01.le hcont ⟨hx1K.le, hx0K.le⟩
  have hmem : μt ∈ Set.Ioo 0 a := hsub hμt
  have hfμt' : n * klBern a μt = c := hfμt
  have key : ∀ μ ∈ Set.Ioo 0 a,
      (Real.exp (-(n * klBern a μ)) ≤ τ ↔ klBern a μt ≤ klBern a μ) := by
    intro μ _
    rw [← Real.le_log_iff_exp_le hτ.1]
    have hlog : Real.log τ = -c := by rw [hlogτ, neg_neg]
    rw [hlog]
    constructor
    · intro h
      have : n * klBern a μt ≤ n * klBern a μ := by linarith
      exact le_of_mul_le_mul_left this hn
    · intro h
      have := mul_le_mul_of_nonneg_left h hn.le
      linarith
  refine ⟨μt, ⟨hmem, hfμt', fun μ hμ => (key μ hμ).trans (hanti.le_iff_ge hmem hμ)⟩, ?_⟩
  rintro y ⟨hy, hyK, -⟩
  apply hanti.injOn hy hmem
  have : n * klBern a y = n * klBern a μt := by rw [hyK, hfμt']
  exact mul_left_cancel₀ hn.ne' this

/-! ## The inclusive boundary `ηL = L_act` -/

lemma klBern_one (μ : ℝ) : klBern 1 μ = -Real.log μ := by
  simp [klBern, Real.log_inv]

theorem thm3_12_trunc_boundary_proved (n : ℝ) (hn : 0 < n) (τ : ℝ) (hτ : 0 < τ ∧ τ < 1) :
    (∀ μ ∈ Set.Ioo (0 : ℝ) 1, Real.exp (-(n * klBern 1 μ)) = μ ^ n) ∧
      τ ^ (1 / n) ∈ Set.Ioo (0 : ℝ) 1 ∧ n * klBern 1 (τ ^ (1 / n)) = Real.log (1 / τ) := by
  refine ⟨?_, ⟨Real.rpow_pos_of_pos hτ.1 _, Real.rpow_lt_one hτ.1.le hτ.2 (by positivity)⟩, ?_⟩
  · intro μ hμ
    rw [klBern_one, Real.rpow_def_of_pos hμ.1]
    congr 1
    ring
  · rw [klBern_one, Real.log_rpow hτ.1]
    simp only [one_div, Real.log_inv]
    rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]

/-! ## The design optimum -/

lemma snrFactor_eq_exp {q Lact μ : ℝ} (hμ : 0 < μ) :
    snrFactor q Lact μ = Real.exp (Real.log μ * (3 / 2) + -(1 / 2 * (1 - q) * Lact * μ)) := by
  unfold snrFactor
  rw [Real.rpow_def_of_pos hμ, Real.exp_add]

/-- Strict form of `log t > 1 - 1/t`: `y - x < y (log y - log x)` for `0 < x < y`. -/
lemma log_gap_lower_lt {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    y - x < y * (Real.log y - Real.log x) := by
  have hy : 0 < y := hx.trans hxy
  have hne : x / y ≠ 1 := by
    rw [Ne, div_eq_one_iff_eq hy.ne']
    exact hxy.ne
  have h1 := Real.log_lt_sub_one_of_pos (div_pos hx hy) hne
  rw [Real.log_div hx.ne' hy.ne'] at h1
  have h2 := mul_lt_mul_of_pos_left h1 hy
  have hy0 : y ≠ 0 := hy.ne'
  have h3 : y * (x / y - 1) = x - y := by field_simp
  nlinarith

/-- Strict form of `log t < t - 1`: `x (log y - log x) < y - x` for `0 < x < y`. -/
lemma log_gap_upper_lt {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    x * (Real.log y - Real.log x) < y - x := by
  have hy : 0 < y := hx.trans hxy
  have hne : y / x ≠ 1 := by
    rw [Ne, div_eq_one_iff_eq hx.ne']
    exact hxy.ne'
  have h1 := Real.log_lt_sub_one_of_pos (div_pos hy hx) hne
  rw [Real.log_div hy.ne' hx.ne'] at h1
  have h2 := mul_lt_mul_of_pos_left h1 hx
  have hx0 : x ≠ 0 := hx.ne'
  have h3 : x * (y / x - 1) = y - x := by field_simp
  nlinarith

/-- The exponent `(3/2) log μ - (1/2)(1-q) L_act μ` increases strictly up to the peak. -/
lemma snr_phi_lt_of_le_peak {q Lact x y : ℝ} (hx : 0 < x) (hxy : x < y)
    (hy : y * ((1 - q) * Lact) ≤ 3) :
    Real.log x * (3 / 2) + -(1 / 2 * (1 - q) * Lact * x) <
      Real.log y * (3 / 2) + -(1 / 2 * (1 - q) * Lact * y) := by
  have hy0 : 0 < y := hx.trans hxy
  have hl := log_gap_lower_lt hx hxy
  have h1 : 0 ≤ (y - x) * (3 - y * ((1 - q) * Lact)) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 < y * (3 / 2 * (Real.log y - Real.log x) - 1 / 2 * (1 - q) * Lact * (y - x)) := by
    nlinarith
  have h3 : 0 < 3 / 2 * (Real.log y - Real.log x) - 1 / 2 * (1 - q) * Lact * (y - x) := by
    by_contra hneg
    have hneg' := not_lt.mp hneg
    nlinarith
  linarith

/-- ... and decreases strictly after it. -/
lemma snr_phi_lt_of_peak_le {q Lact x y : ℝ} (hx : 0 < x) (hxy : x < y)
    (hx3 : 3 ≤ x * ((1 - q) * Lact)) :
    Real.log y * (3 / 2) + -(1 / 2 * (1 - q) * Lact * y) <
      Real.log x * (3 / 2) + -(1 / 2 * (1 - q) * Lact * x) := by
  have hu := log_gap_upper_lt hx hxy
  have h1 : 0 ≤ (y - x) * (x * ((1 - q) * Lact) - 3) := mul_nonneg (by linarith) (by linarith)
  have h2 : x * (3 / 2 * (Real.log y - Real.log x) - 1 / 2 * (1 - q) * Lact * (y - x)) < 0 := by
    nlinarith
  have h3 : 3 / 2 * (Real.log y - Real.log x) - 1 / 2 * (1 - q) * Lact * (y - x) < 0 := by
    by_contra hneg
    have hneg' := not_lt.mp hneg
    nlinarith
  linarith

theorem thm3_12_optimum_proved (q Lact m : ℝ) (hq : 0 < q ∧ q < 1) (hL : 0 < Lact) (hm : 0 < m) :
    min (3 / ((1 - q) * Lact)) m ∈ Set.Ioc 0 m ∧
      ∀ μ ∈ Set.Ioc 0 m, μ ≠ min (3 / ((1 - q) * Lact)) m →
        snrFactor q Lact μ < snrFactor q Lact (min (3 / ((1 - q) * Lact)) m) := by
  have hK : 0 < (1 - q) * Lact := mul_pos (by linarith) hL
  have hM : 0 < 3 / ((1 - q) * Lact) := div_pos (by norm_num) hK
  have hMK : 3 / ((1 - q) * Lact) * ((1 - q) * Lact) = 3 := div_mul_cancel₀ 3 hK.ne'
  have hstar : 0 < min (3 / ((1 - q) * Lact)) m := lt_min hM hm
  refine ⟨⟨hstar, min_le_right _ _⟩, ?_⟩
  intro μ hμ hne
  rw [snrFactor_eq_exp hμ.1, snrFactor_eq_exp hstar, Real.exp_lt_exp]
  rcases le_total (3 / ((1 - q) * Lact)) m with hMm | hmM
  · rw [min_eq_left hMm] at hne ⊢
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact snr_phi_lt_of_le_peak hμ.1 hlt hMK.le
    · exact snr_phi_lt_of_peak_le hM hgt hMK.ge
  · rw [min_eq_right hmM] at hne ⊢
    have hlt : μ < m := lt_of_le_of_ne hμ.2 hne
    exact snr_phi_lt_of_le_peak hμ.1 hlt ((le_div_iff₀ hK).mp hmM)

theorem thm3_12_trunc_root_proved (a : ℝ) (ha : 0 < a ∧ a ≤ 1) (n : ℝ) (hn : 0 < n) (τ : ℝ) (hτ : 0 < τ ∧ τ < 1) :
    ∃ μt ∈ Set.Ioo 0 a, n * klBern a μt = Real.log (1 / τ) ∧ (∀ y ∈ Set.Ioo 0 a, n * klBern a y = Real.log (1 / τ) → y = μt) ∧
      ∀ μ ∈ Set.Ioo 0 a, (Real.exp (-(n * klBern a μ)) ≤ τ ↔ μ ≤ μt) := by
  obtain ⟨μt, ⟨h1, h2, h3⟩, -⟩ := thm3_12_trunc_proved a ha n hn τ hτ
  refine ⟨μt, h1, h2, fun y hy he => ?_, h3⟩
  exact (thm3_12_kl_proved a ha).1.injOn hy h1 (mul_left_cancel₀ hn.ne' (he.trans h2.symm))

end RnaCone
