-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RnaCone.Proofs.ProductMoments
public import RnaCone.Proofs.Dispersion
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.Linarith

public section
namespace RnaCone
open MeasureTheory ReadMoments
open scoped NNReal
variable {L : ℕ}

theorem cor3_10_kappa_proved (ρ : Measure ℝ≥0) [IsProbabilityMeasure ρ]
    (h3 : Integrable (fun d : ℝ≥0 => (d : ℝ) ^ 3) ρ) (hpos : ∀ᵐ d ∂ρ, 0 < d) :
    1 ≤ (∫ d, (d : ℝ) ^ 3 ∂ρ) ^ 2 / (∫ d, (d : ℝ) ^ 2 ∂ρ) ^ 3 ∧
      ((∫ d, (d : ℝ) ^ 3 ∂ρ) ^ 2 / (∫ d, (d : ℝ) ^ 2 ∂ρ) ^ 3 = 1 ↔
        ∃ c : ℝ≥0, ∀ᵐ d ∂ρ, d = c) := by
  have hp : ∀ᵐ d : ℝ≥0 ∂ρ, 0 < (d : ℝ) := hpos
  obtain ⟨h, he⟩ := Moments.dispersion (D := fun d : ℝ≥0 => (d : ℝ)) NNReal.continuous_coe.measurable hp h3
  refine ⟨h, he.trans ⟨?_, ?_⟩⟩
  · rintro ⟨c, hc⟩
    obtain ⟨d, hd⟩ := hc.exists
    exact ⟨d, hc.mono fun _ hdc => NNReal.eq (hdc.trans hd.symm)⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, hc.mono fun d hd => congrArg (fun r : ℝ≥0 => (r : ℝ)) hd⟩

namespace ReadMoments
variable {ρ : Measure ℝ≥0} [IsProbabilityMeasure ρ]

lemma prod_integrable (x : Fin L → ℝ) (hx : ∀ᵐ d : ℝ≥0 ∂ρ, ∀ i, 0 ≤ x i * (d : ℝ) ∧ x i * d ≤ 1)
    (z : Fin L → Bool) :
    Integrable (fun d : ℝ≥0 => prodBern (fun i => x i * (d : ℝ)) z) ρ := by
  have hm : Measurable (fun d : ℝ≥0 => prodBern (fun i => x i * (d : ℝ)) z) := by
    apply Finset.measurable_prod
    intro i _
    cases hz : z i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
  filter_upwards [hx] with d hd
  have h (i : Fin L) : 0 ≤ (if z i then x i * (d : ℝ) else 1 - x i * d) ∧
      (if z i then x i * (d : ℝ) else 1 - x i * d) ≤ 1 := by
    split
    · exact hd i
    · exact ⟨sub_nonneg.mpr (hd i).2, sub_le_self _ (hd i).1⟩
  rw [Real.norm_eq_abs, prodBern, abs_of_nonneg (Finset.prod_nonneg fun i _ => (h i).1)]
  exact Finset.prod_le_one₀ (fun i _ => (h i).1) fun i _ => (h i).2

/-- Exchange the dose integral with the finite read sum, then factor each state separately. -/
lemma mixed_moment (w : ℝ) (x y : Fin L → ℝ) (u : (Fin L → Bool) → ℝ)
    (hu : ∀ z, u z = ∫ d : ℝ≥0,
      twoState w (fun i => x i * (d : ℝ)) (fun i => y i * (d : ℝ)) z ∂ρ)
    (hx : ∀ᵐ d : ℝ≥0 ∂ρ, ∀ i, 0 ≤ x i * (d : ℝ) ∧ x i * d ≤ 1)
    (hy : ∀ᵐ d : ℝ≥0 ∂ρ, ∀ i, 0 ≤ y i * (d : ℝ) ∧ y i * d ≤ 1)
    (S : Finset (Fin L)) :
    (∑ z, (∏ i ∈ S, ind (z i)) * u z) =
      ∫ d : ℝ≥0, Moments.mix w (∏ i ∈ S, x i * (d : ℝ)) (∏ i ∈ S, y i * (d : ℝ)) ∂ρ := by
  let F := fun (z : Fin L → Bool) (d : ℝ≥0) =>
    (∏ i ∈ S, ind (z i)) * twoState w (fun i => x i * (d : ℝ)) (fun i => y i * (d : ℝ)) z
  have hF (z) : Integrable (F z) ρ :=
    (((prod_integrable x hx z).const_mul w).fun_add
      ((prod_integrable y hy z).const_mul (1 - w))).const_mul _
  calc
    _ = ∑ z, ∫ d, F z d ∂ρ := by
      refine Finset.sum_congr rfl fun z _ => ?_
      dsimp only [F]
      rw [hu z, integral_const_mul]
    _ = ∫ d, ∑ z, F z d ∂ρ := (integral_finsetSum _ fun z _ => hF z).symm
    _ = _ := integral_congr_ae (ae_of_all _ fun d => twoState_moment w
      (fun i => x i * (d : ℝ)) (fun i => y i * (d : ℝ)) S)

lemma mixed_central (w : ℝ) (x y : Fin L → ℝ) (u : (Fin L → Bool) → ℝ)
    (hu : ∀ z, u z = ∫ d : ℝ≥0,
      twoState w (fun i => x i * (d : ℝ)) (fun i => y i * (d : ℝ)) z ∂ρ)
    (hx : ∀ᵐ d : ℝ≥0 ∂ρ, ∀ i, 0 ≤ x i * (d : ℝ) ∧ x i * d ≤ 1)
    (hy : ∀ᵐ d : ℝ≥0 ∂ρ, ∀ i, 0 ≤ y i * (d : ℝ) ∧ y i * d ≤ 1) :
    (∀ i, condE u Finset.univ (fun z => ind (z i)) =
      Moments.linearMean ρ (fun d : ℝ≥0 => (d : ℝ)) w x y i) ∧
    (∀ i j, i ≠ j → condCov u Finset.univ i j = Moments.linearCov ρ (fun d : ℝ≥0 => (d : ℝ)) w x y i j) ∧
    (∀ i j k, i ≠ j → i ≠ k → j ≠ k → condCum3 u Finset.univ i j k =
      Moments.linearCum ρ (fun d : ℝ≥0 => (d : ℝ)) w x y i j k) := by
  have h := mixed_moment w x y u hu hx hy
  have hm : massOf u Finset.univ = 1 := by simpa [massOf, Moments.mix] using h ∅
  have h1 : raw1 u = Moments.linearMean ρ (fun d : ℝ≥0 => (d : ℝ)) w x y := by
    funext i
    simpa [raw1, Moments.linearMean] using h {i}
  have h2 (i j) (hij : i ≠ j) : raw2 u i j = Moments.linearPair ρ (fun d : ℝ≥0 => (d : ℝ)) w x y i j := by
    simpa [raw2, Moments.linearPair, hij] using h {i,j}
  have h3 (i j k) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      raw3 u i j k = Moments.linearTriple ρ (fun d : ℝ≥0 => (d : ℝ)) w x y i j k := by
    simpa [raw3, Moments.linearTriple, hij, hik, hjk, mul_assoc] using h {i,j,k}
  refine ⟨fun i => ?_, fun i j hij => ?_, fun i j k hij hik hjk => ?_⟩
  · rw [mean_raw hm, h1]
  · rw [cov_raw hm, h1, Moments.cov2, h2 i j hij]
    rfl
  · rw [central_raw hm, h1, Moments.cum3, h3 i j k hij hik hjk,
      h2 i j hij, h2 i k hik, h2 j k hjk]
    rfl

end ReadMoments
end RnaCone
