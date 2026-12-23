-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RnaCone.Defs
public import RnaCone.Proofs.Laplace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Function.Floor

/-!
# Theorem 3.7: leaving the Laplace-frailty family, and a finite dose grid that reaches the largest dose
-/

public section

namespace RnaCone

open MeasureTheory
open scoped NNReal

variable {L : ℕ}

theorem thm3_7_member_proved (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (k : Fin L → ℝ) (hk : ∀ i, 0 ≤ k i) :
    InKdose (mChem ν k 1) := ⟨ν, k, inferInstance, hk, fun S => mChem_one_eq ν k hk S⟩

theorem thm3_7_exit_proved (M : Finset (Fin L) → ℝ) (i₁ i₂ j₁ j₂ : Fin L) (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂)
    (hA : M {i₁} * M {i₂} < M {i₁, i₂}) (h₁ : M {j₁} < 1) (h₂ : M {j₂} < 1) (hB : M {j₁, j₂} = M {j₁} * M {j₂}) :
    ¬ InKdose M := by
  rintro ⟨ν, k, _, hk, hM⟩
  simp only [hM, Finset.sum_singleton, Finset.sum_pair hi, Finset.sum_pair hj] at hA h₁ h₂ hB
  obtain ⟨d₀, rfl⟩ := point_mass_of_laplace ν (hk j₁) (hk j₂) h₁ h₂ hB
  have e (s : ℝ) : laplace (Measure.dirac d₀) s = Real.exp (-(s * d₀)) := by rw [laplace, integral_dirac]
  rw [e, e, e, ← Real.exp_add] at hA
  exact hA.ne (by congr 1; ring)

theorem thm3_7_finite_grid_proved (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (Δ dmax : ℝ) (hΔ : 0 < Δ)
    (hν : ∀ᵐ d : ℝ≥0 ∂ν, (d : ℝ) ≤ dmax) (N : ℕ) (hN : dmax ≤ (N + 1 / 2) * Δ) :
    ∃ ν' : Measure ℝ≥0, IsProbabilityMeasure ν' ∧ (∀ᵐ d : ℝ≥0 ∂ν', ∃ n : ℕ, n ≤ N ∧ (d : ℝ) = n * Δ) ∧
      ∀ k : ℝ, 0 ≤ k → |laplace ν k - laplace ν' k| ≤ k * Δ / 2 := by
  -- the nearest node, with the smaller one in the middle between two nodes
  let g : ℝ≥0 → ℝ≥0 := fun d => (⌈(d : ℝ) / Δ - 1 / 2⌉₊ : ℝ≥0) * Real.toNNReal Δ
  have hgc (d : ℝ≥0) : (g d : ℝ) = ⌈(d : ℝ) / Δ - 1 / 2⌉₊ * Δ := by
    simp only [g, NNReal.coe_mul, NNReal.coe_natCast, Real.coe_toNNReal _ hΔ.le]
  have hg : Measurable g := by
    have h : Measurable fun d : ℝ≥0 => (d : ℝ) / Δ - 1 / 2 := by fun_prop
    exact ((measurable_from_top (f := fun n : ℕ => (n : ℝ≥0))).comp h.nat_ceil).mul_const _
  have hdist (d : ℝ≥0) : |(g d : ℝ) - d| ≤ Δ / 2 := by
    have hx : (d : ℝ) = d / Δ * Δ := (div_mul_cancel₀ _ hΔ.ne').symm
    have h0 : 0 ≤ (d : ℝ) / Δ := div_nonneg d.2 hΔ.le
    have h1 := Nat.le_ceil ((d : ℝ) / Δ - 1 / 2)
    have h2 : (⌈(d : ℝ) / Δ - 1 / 2⌉₊ : ℝ) ≤ d / Δ + 1 / 2 := by
      rcases le_or_gt 0 ((d : ℝ) / Δ - 1 / 2) with h | h
      · linarith [Nat.ceil_lt_add_one h]
      · rw [Nat.ceil_eq_zero.mpr h.le]
        push_cast
        linarith
    rw [hgc, abs_le]
    constructor
    · nlinarith
    · nlinarith
  refine ⟨ν.map g, (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance, ?_, fun k hk => thm3_7_dose_grid_proved ν g hg Δ hdist k hk⟩
  have hS : MeasurableSet {d : ℝ≥0 | ∃ n : ℕ, n ≤ N ∧ (d : ℝ) = n * Δ} := by
    refine Set.Countable.measurableSet ((Set.countable_range fun n : ℕ => (n : ℝ≥0) * Real.toNNReal Δ).mono ?_)
    rintro d ⟨n, -, hn⟩
    refine ⟨n, NNReal.eq ?_⟩
    simp only [NNReal.coe_mul, NNReal.coe_natCast, Real.coe_toNNReal _ hΔ.le]
    exact hn.symm
  rw [ae_map_iff hg.aemeasurable hS]
  filter_upwards [hν] with d hd
  refine ⟨_, Nat.ceil_le.mpr ?_, hgc d⟩
  have := (div_le_iff₀ hΔ).mpr (hd.trans hN)
  linarith

theorem thm3_7_finite_rate_grid_proved (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (Δ kmin kmax : ℝ) (hΔ : 0 < Δ) (h0 : 0 ≤ kmin)
    (hρ : ∀ᵐ k ∂ρ, k ∈ Set.Icc kmin kmax) (N : ℕ) (hN : kmax ≤ kmin + (N + 1 / 2) * Δ) :
    ∃ ρ' : Measure ℝ, IsProbabilityMeasure ρ' ∧ (∀ᵐ k ∂ρ', ∃ n : ℕ, n ≤ N ∧ k = kmin + n * Δ) ∧
      ∀ d dmax : ℝ, 0 ≤ d → d ≤ dmax →
        |(∫ k, Real.exp (-(k * d)) ∂ρ) - ∫ k, Real.exp (-(k * d)) ∂ρ'| ≤ dmax * Δ / 2 := by
  let g : ℝ → ℝ := fun k => if kmin ≤ k then kmin + ⌈(k - kmin) / Δ - 1 / 2⌉₊ * Δ else k
  have hg : Measurable g := by
    have h : Measurable fun k : ℝ => (k - kmin) / Δ - 1 / 2 := by fun_prop
    exact Measurable.ite measurableSet_Ici
      ((((measurable_from_top (f := fun n : ℕ => (n : ℝ))).comp h.nat_ceil).mul_const _).const_add _) measurable_id
  have hdist (k : ℝ) : |g k - k| ≤ Δ / 2 := by
    by_cases hk : kmin ≤ k
    · have hx : k - kmin = (k - kmin) / Δ * Δ := (div_mul_cancel₀ _ hΔ.ne').symm
      have hq : 0 ≤ (k - kmin) / Δ := div_nonneg (sub_nonneg.mpr hk) hΔ.le
      have h1 := Nat.le_ceil ((k - kmin) / Δ - 1 / 2)
      have h2 : (⌈(k - kmin) / Δ - 1 / 2⌉₊ : ℝ) ≤ (k - kmin) / Δ + 1 / 2 := by
        rcases le_or_gt 0 ((k - kmin) / Δ - 1 / 2) with h | h
        · linarith [Nat.ceil_lt_add_one h]
        · rw [Nat.ceil_eq_zero.mpr h.le]
          push_cast
          linarith
      simp only [g, hk, ite_true]
      rw [abs_le]
      constructor <;> nlinarith
    · simp only [g, hk, ite_false, sub_self, abs_zero]
      exact (half_pos hΔ).le
  have hg0 (k : ℝ) (hk : 0 ≤ k) : 0 ≤ g k := by
    simp only [g]
    split_ifs
    · positivity
    · exact hk
  have hnn : ∀ᵐ k ∂ρ, 0 ≤ k := hρ.mono fun k hk => h0.trans hk.1
  refine ⟨ρ.map g, (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance, ?_, fun d dmax hd hdmax => ?_⟩
  · have hS : MeasurableSet {k : ℝ | ∃ n : ℕ, n ≤ N ∧ k = kmin + n * Δ} := by
      refine Set.Countable.measurableSet ((Set.countable_range fun n : ℕ => kmin + n * Δ).mono ?_)
      rintro k ⟨n, -, hn⟩
      exact ⟨n, hn.symm⟩
    rw [ae_map_iff hg.aemeasurable hS]
    filter_upwards [hρ] with k hk
    refine ⟨⌈(k - kmin) / Δ - 1 / 2⌉₊, Nat.ceil_le.mpr ?_, by simp only [g, hk.1, ite_true]⟩
    have : (k - kmin) / Δ ≤ N + 1 / 2 := (div_le_iff₀ hΔ).mpr (by linarith [hk.2])
    linarith
  · rw [integral_map hg.aemeasurable (by fun_prop : Continuous fun k : ℝ => Real.exp (-(k * d))).aestronglyMeasurable]
    exact thm3_7_rate_grid_proved ρ hnn g hg hg0 Δ hdist d dmax hd hdmax

end RnaCone
