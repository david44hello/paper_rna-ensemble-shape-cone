-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RnaCone.Defs
public import RnaCone.Proofs.Observed
public import Mathlib.Probability.Moments.Covariance
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Theorems 3.1 and 3.5(3): the read covariance is a covariance of two response curves under the dose law of the retained reads
-/

public section

namespace RnaCone

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {L : ℕ}

namespace ObsEngine

variable {up dn : Fin L → ℝ≥0 → ℝ}

/-- The identity behind (11), for every dose-mixed product law. -/
lemma covariance_identity (h : Hyp up dn) (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (i j : Fin L) (hij : i ≠ j)
    (A : Finset (Fin L → Bool)) (hAi : ∀ y, flipAt i y ∈ A ↔ y ∈ A) (hAj : ∀ y, flipAt j y ∈ A ↔ y ∈ A)
    (hpos : 0 < massOf (genMass ν up dn) A) :
    IsProbabilityMeasure (doseGiven ν (wt up dn) A) ∧
      condCov (genMass ν up dn) A i j =
        covariance (fun d => up i d / (up i d + dn i d)) (fun d => up j d / (up j d + dn j d)) (doseGiven ν (wt up dn) A) := by
  have hG (d : ℝ≥0) : phi up dn A (fun _ => 1) d = massOf (wt up dn d) A := by simp [phi, massOf]
  have hM : massOf (genMass ν up dn) A = ∫ d, massOf (wt up dn d) A ∂ν := by
    have := sum_eq_integral h ν A fun _ => 1
    simp only [one_mul, hG] at this
    exact this
  rw [hM] at hpos
  set M := ∫ d, massOf (wt up dn d) A ∂ν with hMdef
  have hG0 (d : ℝ≥0) : 0 ≤ massOf (wt up dn d) A := Finset.sum_nonneg fun y _ => wt_nonneg h d y
  have hGm : Measurable fun d => massOf (wt up dn d) A := Finset.measurable_sum _ fun y _ => wt_measurable h y
  have hGi : Integrable (fun d => massOf (wt up dn d) A) ν := integrable_finsetSum A fun y _ => wt_integrable h ν y
  have hdm : Measurable fun d => ENNReal.ofReal (massOf (wt up dn d) A / M) := (hGm.div_const M).ennreal_ofReal
  have hint (f : ℝ≥0 → ℝ) : ∫ d, f d ∂(doseGiven ν (wt up dn) A) = (∫ d, f d * massOf (wt up dn d) A ∂ν) / M := by
    rw [doseGiven, integral_withDensity_eq_integral_toReal_smul hdm (ae_of_all _ fun d => ENNReal.ofReal_lt_top), ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun d => ?_)
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (div_nonneg (hG0 d) hpos.le)]
    ring
  have hprob : IsProbabilityMeasure (doseGiven ν (wt up dn) A) := by
    refine ⟨?_⟩
    rw [doseGiven, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hGi.div_const M) (ae_of_all _ fun d => div_nonneg (hG0 d) hpos.le), integral_div,
      ← hMdef, div_self hpos.ne', ENNReal.ofReal_one]
  refine ⟨hprob, ?_⟩
  have hmem (l : Fin L) : MemLp (fun d => up l d / (up l d + dn l d)) 2 (doseGiven ν (wt up dn) A) := by
    refine MemLp.of_bound ((h.mu l).div ((h.mu l).add (h.md l))).aestronglyMeasurable 1 (ae_of_all _ fun d => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (h.u0 l d) (h.s0 l d).le), div_le_one (h.s0 l d)]
    linarith [h.d0 l d]
  have hFi (d) : phi up dn A (fun x => ind (x i)) d = up i d / (up i d + dn i d) * massOf (wt up dn d) A := by
    have hf := phi_flip up dn d i A hAi (fun _ => 1) (fun _ => rfl)
    simp only [mul_one, hG] at hf
    exact eq_ratio (h.s0 i d) hf
  have hFj (d) : phi up dn A (fun x => ind (x j)) d = up j d / (up j d + dn j d) * massOf (wt up dn d) A := by
    have hf := phi_flip up dn d j A hAj (fun _ => 1) (fun _ => rfl)
    simp only [mul_one, hG] at hf
    exact eq_ratio (h.s0 j d) hf
  have hFij (d) : phi up dn A (fun x => ind (x i) * ind (x j)) d =
      up i d / (up i d + dn i d) * (up j d / (up j d + dn j d)) * massOf (wt up dn d) A := by
    have hf := phi_flip up dn d i A hAi (fun x => ind (x j)) (fun y => by rw [flipAt_ne (Ne.symm hij)])
    rw [eq_ratio (h.s0 i d) hf, hFj d]
    ring
  rw [covariance_eq_sub (hmem i) (hmem j)]
  simp only [Pi.mul_apply, hint]
  unfold condCov condE
  rw [hM, sum_eq_integral h ν A, sum_eq_integral h ν A, sum_eq_integral h ν A]
  simp only [hFi, hFj, hFij]

end ObsEngine

open ObsEngine

theorem thm3_5_dose_identity_proved (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (k q : Fin L → ℝ) (hk : ∀ i, 0 ≤ k i)
    (hq : ∀ i, 0 < q i ∧ q i ≤ 1) (i j : Fin L) (hij : i ≠ j) (A : Finset (Fin L → Bool))
    (hA : ∀ x y : Fin L → Bool, (∀ l, l ≠ i → l ≠ j → x l = y l) → (x ∈ A ↔ y ∈ A)) (hpos : 0 < massOf (survMass ν k q) A) :
    IsProbabilityMeasure (doseGiven ν (survWeight k q) A) ∧
      condCov (survMass ν k q) A i j = covariance (fun d => thinRate (q i) (adductProb k i d))
        (fun d => thinRate (q j) (adductProb k j d)) (doseGiven ν (survWeight k q) A) := by
  have hW : survWeight k q = wt (preUp k q 0) (preDn k q 0) := by
    funext d x
    refine Finset.prod_congr rfl fun l _ => ?_
    simp [preUp, preDn, adductProb]
  have hS : survMass ν k q = genMass ν (preUp k q 0) (preDn k q 0) := by
    funext x
    rw [survMass, genMass, hW]
  have hr (l : Fin L) : (fun d => thinRate (q l) (adductProb k l d)) =
      fun d => preUp k q 0 l d / (preUp k q 0 l d + preDn k q 0 l d) := by
    funext d
    rw [thinRate, preUp, preDn, adductProb]
    simp only [Pi.zero_apply, sub_zero, one_mul]
    congr 1
    ring
  rw [hS] at hpos ⊢
  rw [hW, hr, hr]
  exact covariance_identity (pre_hyp k q 0 hk hq fun _ => ⟨le_rfl, zero_le_one⟩) ν i j hij A (flip_inv_i hA) (flip_inv_j hA) hpos

theorem thm3_5_dose_identity_observed_proved (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (k q e : Fin L → ℝ) (hk : ∀ i, 0 ≤ k i)
    (hq : ∀ i, 0 < q i ∧ q i ≤ 1) (he : ∀ i, 0 ≤ e i ∧ e i ≤ 1) (i j : Fin L) (hij : i ≠ j) (A : Finset (Fin L → Bool))
    (hA : ∀ x y : Fin L → Bool, (∀ l, l ≠ i → l ≠ j → x l = y l) → (x ∈ A ↔ y ∈ A)) :
    (0 < massOf (obsPreMass ν k q e) A →
      IsProbabilityMeasure (doseGiven ν (obsPreWeight k q e) A) ∧
        condCov (obsPreMass ν k q e) A i j =
          covariance (fun d : ℝ≥0 => thinRate (q i) (1 - (1 - e i) * Real.exp (-(k i * d))))
            (fun d : ℝ≥0 => thinRate (q j) (1 - (1 - e j) * Real.exp (-(k j * d)))) (doseGiven ν (obsPreWeight k q e) A)) ∧
    (0 < massOf (obsPostMass ν k q e) A →
      IsProbabilityMeasure (doseGiven ν (obsPostWeight k q e) A) ∧
        condCov (obsPostMass ν k q e) A i j =
          covariance (fun d => e i + (1 - e i) * thinRate (q i) (adductProb k i d))
            (fun d => e j + (1 - e j) * thinRate (q j) (adductProb k j d)) (doseGiven ν (obsPostWeight k q e) A)) := by
  constructor
  · intro hpos
    have hr (l : Fin L) : (fun d : ℝ≥0 => thinRate (q l) (1 - (1 - e l) * Real.exp (-(k l * d)))) =
        fun d => preUp k q e l d / (preUp k q e l d + preDn k q e l d) := by
      funext d
      rw [thinRate, preUp, preDn]
      congr 1
      ring
    rw [hr, hr]
    exact covariance_identity (pre_hyp k q e hk hq he) ν i j hij A (flip_inv_i hA) (flip_inv_j hA) hpos
  · intro hpos
    have hr (l : Fin L) : (fun d : ℝ≥0 => e l + (1 - e l) * thinRate (q l) (adductProb k l d)) =
        fun d => postUp k q e l d / (postUp k q e l d + postDn k q e l d) := by
      funext d
      have hs := (post_s0 k q e hk hq he l d).ne'
      have e1 : 1 - (1 - q l) * adductProb k l d = postUp k q e l d + postDn k q e l d := by rw [postUp, postDn]; ring
      rw [thinRate, e1, eq_div_iff hs, add_mul, mul_assoc, div_mul_cancel₀ _ hs, postUp, postDn]
      ring
    rw [hr, hr]
    exact covariance_identity (post_hyp k q e hk hq he) ν i j hij A (flip_inv_i hA) (flip_inv_j hA) hpos

end RnaCone
