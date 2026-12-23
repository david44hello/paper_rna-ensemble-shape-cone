-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RnaCone.Proofs.DoseLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
open MeasureTheory
open scoped NNReal
namespace RnaCone
variable {L : ℕ}

lemma orthogonal_quotient (w d₂ d₃ a b c : ℝ) (hw : 0 < w ∧ w < 1) (hd : 0 < d₂)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hk : 1 ≤ d₃^2 / d₂^3) :
    0 < w * (1-w) * d₂ * a * b * (w * (1-w) * d₂ * a * c) * (w * (1-w) * d₂ * b * c) ∧
    (w * (1-w) * (1-2*w) * d₃ * a * b * c)^2 /
      (w * (1-w) * d₂ * a * b * (w * (1-w) * d₂ * a * c) * (w * (1-w) * d₂ * b * c)) =
      d₃^2 / d₂^3 * ((1-2*w)^2 / (w*(1-w))) ∧
    |Real.log (w/(1-w))| ≤ 2 * Real.arsinh (Real.sqrt
      ((w * (1-w) * (1-2*w) * d₃ * a * b * c)^2 /
        (w * (1-w) * d₂ * a * b * (w * (1-w) * d₂ * a * c) * (w * (1-w) * d₂ * b * c))) / 2) := by
  have h0 := hw.1
  have h1 := sub_pos.mpr hw.2
  have hp : w * (1-w) * d₂ * a * b * (w * (1-w) * d₂ * a * c) * (w * (1-w) * d₂ * b * c) =
      w^3 * (1-w)^3 * d₂^3 * a^2 * b^2 * c^2 := by ring
  rw [hp]
  have he : (w * (1-w) * (1-2*w) * d₃ * a * b * c)^2 /
      (w^3 * (1-w)^3 * d₂^3 * a^2 * b^2 * c^2) =
      d₃^2 / d₂^3 * ((1-2*w)^2 / (w*(1-w))) := by field_simp
  refine ⟨by positivity, he, ?_⟩
  rw [he, Moments.log_odds w hw]
  have hg : 0 ≤ Moments.gamma w := div_nonneg (sq_nonneg _) (mul_pos h0 h1).le
  exact mul_le_mul_of_nonneg_left (Real.arsinh_le_arsinh.mpr
    (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (le_mul_of_one_le_left hg hk))
      (by norm_num))) (by norm_num)

set_option maxHeartbeats 800000 in
theorem cor3_10_gamma_orth_proved (ρ : Measure ℝ≥0) [IsProbabilityMeasure ρ]
    (h3 : Integrable (fun d : ℝ≥0 => (d : ℝ) ^ 3) ρ) (hpos : ∀ᵐ d ∂ρ, 0 < d)
    (w : ℝ) (hw : 0 < w ∧ w < 1) (kbar δ : Fin L → ℝ)
    (hrate : ∀ᵐ d : ℝ≥0 ∂ρ, ∀ i, 0 ≤ (kbar i + (1 - w) * δ i) * (d : ℝ) ∧
      (kbar i + (1 - w) * δ i) * (d : ℝ) ≤ 1 ∧
      0 ≤ (kbar i - w * δ i) * (d : ℝ) ∧ (kbar i - w * δ i) * (d : ℝ) ≤ 1)
    (A B C : Finset (Fin L)) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (wt : Fin L → ℝ)
    (horthA : ∑ i ∈ A, wt i * condE (linDoseLaw ρ w kbar δ) Finset.univ (fun x => ind (x i)) = 0)
    (horthB : ∑ i ∈ B, wt i * condE (linDoseLaw ρ w kbar δ) Finset.univ (fun x => ind (x i)) = 0)
    (horthC : ∑ i ∈ C, wt i * condE (linDoseLaw ρ w kbar δ) Finset.univ (fun x => ind (x i)) = 0)
    (hαA : ∑ i ∈ A, wt i * δ i ≠ 0) (hαB : ∑ i ∈ B, wt i * δ i ≠ 0)
    (hαC : ∑ i ∈ C, wt i * δ i ≠ 0) :
    pooled2 A B wt (condCov (linDoseLaw ρ w kbar δ) Finset.univ) =
        w * (1 - w) * (∫ d, (d : ℝ) ^ 2 ∂ρ) * (∑ i ∈ A, wt i * δ i) * (∑ i ∈ B, wt i * δ i) ∧
      pooled2 A C wt (condCov (linDoseLaw ρ w kbar δ) Finset.univ) =
        w * (1 - w) * (∫ d, (d : ℝ) ^ 2 ∂ρ) * (∑ i ∈ A, wt i * δ i) * (∑ i ∈ C, wt i * δ i) ∧
      pooled2 B C wt (condCov (linDoseLaw ρ w kbar δ) Finset.univ) =
        w * (1 - w) * (∫ d, (d : ℝ) ^ 2 ∂ρ) * (∑ i ∈ B, wt i * δ i) * (∑ i ∈ C, wt i * δ i) ∧
      pooled3 A B C wt (condCum3 (linDoseLaw ρ w kbar δ) Finset.univ) =
        w * (1 - w) * (1 - 2 * w) * (∫ d, (d : ℝ) ^ 3 ∂ρ) * (∑ i ∈ A, wt i * δ i) *
          (∑ i ∈ B, wt i * δ i) * (∑ i ∈ C, wt i * δ i) ∧
      0 < pooled2 A B wt (condCov (linDoseLaw ρ w kbar δ) Finset.univ) *
          pooled2 A C wt (condCov (linDoseLaw ρ w kbar δ) Finset.univ) *
          pooled2 B C wt (condCov (linDoseLaw ρ w kbar δ) Finset.univ) ∧
      pooled3 A B C wt (condCum3 (linDoseLaw ρ w kbar δ) Finset.univ) ^ 2 /
          (pooled2 A B wt (condCov (linDoseLaw ρ w kbar δ) Finset.univ) *
            pooled2 A C wt (condCov (linDoseLaw ρ w kbar δ) Finset.univ) *
            pooled2 B C wt (condCov (linDoseLaw ρ w kbar δ) Finset.univ)) =
        (∫ d, (d : ℝ) ^ 3 ∂ρ) ^ 2 / (∫ d, (d : ℝ) ^ 2 ∂ρ) ^ 3 *
          ((1 - 2 * w) ^ 2 / (w * (1 - w))) ∧
      |Real.log (w / (1 - w))| ≤ 2 * Real.arsinh (Real.sqrt
        (pooled3 A B C wt (condCum3 (linDoseLaw ρ w kbar δ) Finset.univ) ^ 2 /
          (pooled2 A B wt (condCov (linDoseLaw ρ w kbar δ) Finset.univ) *
            pooled2 A C wt (condCov (linDoseLaw ρ w kbar δ) Finset.univ) *
            pooled2 B C wt (condCov (linDoseLaw ρ w kbar δ) Finset.univ))) / 2) := by
  let x := fun i => kbar i + (1 - w) * δ i
  let y := fun i => kbar i - w * δ i
  let u := linDoseLaw ρ w kbar δ
  let D := fun d : ℝ≥0 => (d : ℝ)
  have hp : ∀ᵐ d ∂ρ, 0 < D d := hpos
  have hm : Measurable D := NNReal.continuous_coe.measurable
  obtain ⟨_, hd, hd₂, _⟩ := Moments.lower_moments hm hp h3
  have hxy : Moments.contrast x y = δ := by
    funext i
    dsimp only [Moments.contrast, x, y]
    ring
  obtain ⟨h1, h2, h3'⟩ := ReadMoments.mixed_central (ρ := ρ) w x y u (fun _ => rfl)
    (hrate.mono fun _ hd i => ⟨(hd i).1, (hd i).2.1⟩)
    (hrate.mono fun _ hd i => (hd i).2.2)
  have hm1 : (fun i => condE u Finset.univ (fun z => ind (z i))) =
      Moments.linearMean ρ D w x y := funext h1
  have horth (S : Finset (Fin L))
      (h : ∑ i ∈ S, wt i * condE u Finset.univ (fun z => ind (z i)) = 0) :
      Moments.proj S wt (Moments.linearMean ρ D w x y) = 0 := by rw [← hm1]; exact h
  have hp2 (A' B' : Finset (Fin L)) (hab : Disjoint A' B')
      (ha : Moments.proj A' wt (Moments.linearMean ρ D w x y) = 0)
      (hb : Moments.proj B' wt (Moments.linearMean ρ D w x y) = 0) :
      pooled2 A' B' wt (condCov (linDoseLaw ρ w kbar δ) Finset.univ) =
      w * (1-w) * Moments.moment ρ D 2 * Moments.proj A' wt δ * Moments.proj B' wt δ := by
    have e := Moments.linear_q2 ρ D w x y A' B' wt hd ha hb
    rw [hxy] at e
    refine Eq.trans ?_ e
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    exact congrArg (fun t => wt i * wt j * t) (h2 i j (fun h => Finset.disjoint_left.mp hab hi (h.symm ▸ hj)))
  have hA := horth A horthA
  have hB := horth B horthB
  have hC := horth C horthC
  have hp3 : pooled3 A B C wt (condCum3 (linDoseLaw ρ w kbar δ) Finset.univ) =
      w * (1-w) * (1 - 2*w) * Moments.moment ρ D 3 * Moments.proj A wt δ *
        Moments.proj B wt δ * Moments.proj C wt δ := by
    have e := Moments.linear_q3 ρ D w x y A B C wt hd hA hB hC
    rw [hxy] at e
    refine Eq.trans ?_ e
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj =>
      Finset.sum_congr rfl fun k hk => ?_
    exact congrArg (fun t => wt i * wt j * wt k * t) (h3' i j k
      (fun h => Finset.disjoint_left.mp hAB hi (h.symm ▸ hj))
      (fun h => Finset.disjoint_left.mp hAC hi (h.symm ▸ hk))
      (fun h => Finset.disjoint_left.mp hBC hj (h.symm ▸ hk)))
  rw [hp2 A B hAB hA hB, hp2 A C hAC hA hC, hp2 B C hBC hB hC, hp3]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  exact orthogonal_quotient w (Moments.moment ρ D 2) (Moments.moment ρ D 3)
    (Moments.proj A wt δ) (Moments.proj B wt δ) (Moments.proj C wt δ)
    hw hd₂ hαA hαB hαC (Moments.dispersion hm hp h3).1

end RnaCone
