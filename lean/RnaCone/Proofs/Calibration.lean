-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RnaCone.Proofs.DoseLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Corollary 3.10: the dose dispersion read off three sites that do not switch
-/

public section

namespace RnaCone

open MeasureTheory
open scoped NNReal

variable {L : ℕ}

theorem cor3_10_self_calibration_proved (ρ : Measure ℝ≥0) [IsProbabilityMeasure ρ]
    (h3 : Integrable (fun d : ℝ≥0 => (d : ℝ) ^ 3) ρ) (hpos : ∀ᵐ d ∂ρ, 0 < d) (w : ℝ) (kbar δ : Fin L → ℝ)
    (hrate : ∀ᵐ d : ℝ≥0 ∂ρ, ∀ i, 0 ≤ (kbar i + (1 - w) * δ i) * (d : ℝ) ∧ (kbar i + (1 - w) * δ i) * (d : ℝ) ≤ 1 ∧
      0 ≤ (kbar i - w * δ i) * (d : ℝ) ∧ (kbar i - w * δ i) * (d : ℝ) ≤ 1)
    (i j l : Fin L) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (hi : δ i = 0 ∧ kbar i ≠ 0) (hj : δ j = 0 ∧ kbar j ≠ 0)
    (hl : δ l = 0 ∧ kbar l ≠ 0) :
    let M := fun T : Finset (Fin L) => condE (linDoseLaw ρ w kbar δ) Finset.univ fun x => ∏ a ∈ T, ind (x a)
    M {i, j} / (M {i} * M {j}) = (∫ d, (d : ℝ) ^ 2 ∂ρ) / (∫ d, (d : ℝ) ∂ρ) ^ 2 ∧
      M {i, j, l} / (M {i} * M {j} * M {l}) = (∫ d, (d : ℝ) ^ 3 ∂ρ) / (∫ d, (d : ℝ) ∂ρ) ^ 3 ∧
      (M {i, j, l} / (M {i} * M {j} * M {l})) ^ 2 / (M {i, j} / (M {i} * M {j})) ^ 3 =
        (∫ d, (d : ℝ) ^ 3 ∂ρ) ^ 2 / (∫ d, (d : ℝ) ^ 2 ∂ρ) ^ 3 := by
  intro M
  have hp : ∀ᵐ d : ℝ≥0 ∂ρ, 0 < (d : ℝ) := hpos
  obtain ⟨-, h1p, h2p, -⟩ := Moments.lower_moments (D := fun d : ℝ≥0 => (d : ℝ)) NNReal.continuous_coe.measurable hp h3
  simp only [Moments.moment, pow_one] at h1p h2p
  have hx : ∀ᵐ d : ℝ≥0 ∂ρ, ∀ i, 0 ≤ (kbar i + (1 - w) * δ i) * (d : ℝ) ∧ (kbar i + (1 - w) * δ i) * d ≤ 1 :=
    hrate.mono fun d h i => ⟨(h i).1, (h i).2.1⟩
  have hy : ∀ᵐ d : ℝ≥0 ∂ρ, ∀ i, 0 ≤ (kbar i - w * δ i) * (d : ℝ) ∧ (kbar i - w * δ i) * d ≤ 1 :=
    hrate.mono fun d h i => (h i).2.2
  have hm := ReadMoments.mixed_moment w (fun i => kbar i + (1 - w) * δ i) (fun i => kbar i - w * δ i)
    (linDoseLaw ρ w kbar δ) (fun _ => rfl) hx hy
  have hmass : massOf (linDoseLaw ρ w kbar δ) Finset.univ = 1 := by simpa [massOf, Moments.mix] using hm ∅
  have hM (T : Finset (Fin L)) (hT : ∀ a ∈ T, δ a = 0) : M T = (∏ a ∈ T, kbar a) * ∫ d, (d : ℝ) ^ T.card ∂ρ := by
    change condE _ _ _ = _
    rw [condE, hmass, div_one, hm T, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun d => ?_)
    have e1 : ∏ a ∈ T, (kbar a + (1 - w) * δ a) * (d : ℝ) = (∏ a ∈ T, kbar a) * (d : ℝ) ^ T.card := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun a ha => by rw [hT a ha]; ring
    have e2 : ∏ a ∈ T, (kbar a - w * δ a) * (d : ℝ) = (∏ a ∈ T, kbar a) * (d : ℝ) ^ T.card := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun a ha => by rw [hT a ha]; ring
    simp only [e1, e2, Moments.mix]
    ring
  have m1 (a : Fin L) (ha : δ a = 0) : M {a} = kbar a * ∫ d, (d : ℝ) ∂ρ := by
    simpa using hM {a} (by simpa using ha)
  have m2 : M {i, j} = kbar i * kbar j * ∫ d, (d : ℝ) ^ 2 ∂ρ := by
    rw [hM {i, j} (by simp [hi.1, hj.1]), Finset.prod_pair hij, Finset.card_pair hij]
  have m3 : M {i, j, l} = kbar i * kbar j * kbar l * ∫ d, (d : ℝ) ^ 3 ∂ρ := by
    rw [hM {i, j, l} (by simp [hi.1, hj.1, hl.1]), Finset.card_eq_three.mpr ⟨i, j, l, hij, hil, hjl, rfl⟩]
    rw [Finset.prod_insert (by simp [hij, hil]), Finset.prod_pair hjl]
    ring
  rw [m1 i hi.1, m1 j hj.1, m1 l hl.1, m2, m3]
  have k1 := hi.2
  have k2 := hj.2
  have k3 := hl.2
  have a1 := h1p.ne'
  have a2 := h2p.ne'
  refine ⟨?_, ?_, ?_⟩ <;> field_simp

end RnaCone
