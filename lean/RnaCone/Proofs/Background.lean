-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RnaCone.Defs.Masking
public import RnaCone.Proofs.MomentCore
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace RnaCone.Masking

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X E : Ω → ι → ℝ}

section Raw
variable (μ : Measure Ω) (X : Ω → ι → ℝ)
def second (μ : Measure Ω) (X : Ω → ι → ℝ) (i j : ι) : ℝ :=
  ∫ ω, X ω i * X ω j ∂μ

def third (μ : Measure Ω) (X : Ω → ι → ℝ) (i j k : ι) : ℝ :=
  ∫ ω, X ω i * X ω j * X ω k ∂μ

def covRaw (μ : Measure Ω) (X : Ω → ι → ℝ) :=
  Moments.cov2 (meanOf μ X) (second μ X)

def thirdCentral (μ : Measure Ω) (X : Ω → ι → ℝ) :=
  Moments.cum3 (meanOf μ X) (second μ X) (third μ X)


end Raw

omit [MeasurableSpace Ω] in
lemma mask_binary (hX : Binary X) (hE : Binary E) : Binary (mask X E) := by
  intro ω i
  rcases le_total (X ω i) (E ω i) with h | h
  · rw [mask, max_eq_right h]
    exact hE ω i
  · rw [mask, max_eq_left h]
    exact hX ω i

lemma mask_measurable (hx : Measurable X) (he : Measurable E) :
    Measurable (mask X E) :=
  measurable_pi_iff.mpr fun i =>
    (measurable_pi_iff.mp hx i).max (measurable_pi_iff.mp he i)

lemma zeros_factor (hX : Binary X) (hE : Binary E) (hx : Measurable X)
    (he : Measurable E) (hind : IndepFun X E μ) (S : Finset ι) :
    zeros μ (mask X E) S = zeros μ X S * zeros μ E S := by
  let f : (ι → ℝ) → ℝ := fun x => ∏ i ∈ S, (1 - x i)
  have hf : Measurable f := Finset.measurable_prod S fun i _ =>
    measurable_const.sub (measurable_pi_apply i)
  have hmul (ω : Ω) : ∏ i ∈ S, (1 - mask X E ω i) = f (X ω) * f (E ω) := by
    unfold f
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold mask
    rcases hX ω i with h | h <;> rcases hE ω i with g | g <;> norm_num [h, g]
  unfold zeros
  simp_rw [hmul]
  exact (hind.comp hf hf).integral_fun_mul_eq_mul_integral
    (hf.comp hx).aestronglyMeasurable (hf.comp he).aestronglyMeasurable

/-- All orders, without any independence requirement within either vector. -/
theorem survival_ratio (hX : Binary X) (hE : Binary E) (hx : Measurable X)
    (he : Measurable E) (hind : IndepFun X E μ) (S : Finset ι) (h : 0 < zeros μ E S) :
    zeros μ X S = zeros μ (mask X E) S / zeros μ E S := by
  rw [zeros_factor hX hE hx he hind S, mul_div_cancel_right₀ _ h.ne']

lemma binary_bound (hX : Binary X) (i : ι) : ∀ᵐ ω ∂μ, ‖X ω i‖ ≤ (1:ℝ) := by
  exact ae_of_all _ fun ω => by rcases hX ω i with h | h <;> simp [h]

variable [IsProbabilityMeasure μ]

lemma binary_int (hX : Binary X) (hx : Measurable X) (i : ι) :
    Integrable (fun ω => X ω i) μ :=
  Integrable.of_bound (measurable_pi_iff.mp hx i).aestronglyMeasurable 1 (binary_bound hX i)

lemma binary_pair_int (hX : Binary X) (hx : Measurable X) (i j : ι) :
    Integrable (fun ω => X ω i * X ω j) μ :=
  (binary_int hX hx i).mul_bdd (measurable_pi_iff.mp hx j).aestronglyMeasurable (binary_bound hX j)

lemma zeros_single (μ : Measure Ω) [IsProbabilityMeasure μ] (hX : Binary X)
    (hx : Measurable X) (i : ι) : zeros μ X {i} = 1 - meanOf μ X i := by
  simp only [zeros, Finset.prod_singleton, meanOf]
  rw [integral_sub (integrable_const _) (binary_int hX hx i), integral_const, probReal_univ, one_smul]

variable [DecidableEq ι]

lemma zeros_pair (μ : Measure Ω) [IsProbabilityMeasure μ] (hX : Binary X)
    (hx : Measurable X) (i j : ι) (hij : i ≠ j) :
    zeros μ X {i,j} = 1 - meanOf μ X i - meanOf μ X j + second μ X i j := by
  have hprod (ω : Ω) : (1 - X ω i) * (1 - X ω j) =
      1 - X ω i - X ω j + X ω i * X ω j := by ring
  simp only [zeros, Finset.prod_insert (by simpa using hij : i ∉ ({j} : Finset ι)),
    Finset.prod_singleton, hprod, meanOf, second]
  have hi := binary_int (μ := μ) hX hx i
  have hj := binary_int (μ := μ) hX hx j
  have hi' := (integrable_const (μ := μ) (1:ℝ)).sub' hi
  rw [integral_add (hi'.sub' hj) (binary_pair_int hX hx i j), integral_sub hi' hj,
    integral_sub (integrable_const _) hi, integral_const, probReal_univ, one_smul]

lemma zeros_triple (μ : Measure Ω) [IsProbabilityMeasure μ] (hX : Binary X)
    (hx : Measurable X) (i j k : ι) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    zeros μ X {i,j,k} = 1 - meanOf μ X i - meanOf μ X j - meanOf μ X k +
      second μ X i j + second μ X i k + second μ X j k - third μ X i j k := by
  have hprod (ω : Ω) : (1 - X ω i) * ((1 - X ω j) * (1 - X ω k)) =
      1 - X ω i - X ω j - X ω k + X ω i * X ω j + X ω i * X ω k +
        X ω j * X ω k - X ω i * X ω j * X ω k := by ring
  simp only [zeros, Finset.prod_insert (by simp [hij,hik] : i ∉ ({j,k} : Finset ι)),
    Finset.prod_insert (by simpa using hjk : j ∉ ({k} : Finset ι)), Finset.prod_singleton,
    hprod, meanOf, second, third]
  have hi := binary_int (μ := μ) hX hx i
  have hj := binary_int (μ := μ) hX hx j
  have hk := binary_int (μ := μ) hX hx k
  have hij' := binary_pair_int (μ := μ) hX hx i j
  have hik' := binary_pair_int (μ := μ) hX hx i k
  have hjk' := binary_pair_int (μ := μ) hX hx j k
  have hijk := hij'.mul_bdd (measurable_pi_iff.mp hx k).aestronglyMeasurable (binary_bound hX k)
  have h := (integrable_const (μ := μ) (1:ℝ)).sub' hi
  have h' := (h.sub' hj).sub' hk
  rw [integral_sub (((h'.fun_add hij').fun_add hik').fun_add hjk') hijk,
    integral_add ((h'.fun_add hij').fun_add hik') hjk', integral_add (h'.fun_add hij') hik',
    integral_add h' hij', integral_sub (h.sub' hj) hk, integral_sub h hj,
    integral_sub (integrable_const _) hi, integral_const, probReal_univ, one_smul]


omit [DecidableEq ι] in
theorem single_inversion (hX : Binary X) (hE : Binary E) (hx : Measurable X)
    (he : Measurable E) (hind : IndepFun X E μ) (i : ι) (hi : 0 < zeros μ E {i}) :
    meanOf μ X i = 1 - zeros μ X {i} ∧
    zeros μ X {i} = (1 - meanOf μ (mask X E) i) / (1 - meanOf μ E i) := by
  constructor
  · rw [zeros_single μ hX hx i, sub_sub_cancel]
  · rw [survival_ratio hX hE hx he hind _ hi,
      zeros_single μ (mask_binary hX hE) (mask_measurable hx he), zeros_single μ hE he]

theorem covariance_zeros (μ : Measure Ω) [IsProbabilityMeasure μ] (hX : Binary X)
    (hx : Measurable X) (i j : ι) (hij : i ≠ j) :
    covRaw μ X i j = zeros μ X {i,j} - zeros μ X {i} * zeros μ X {j} := by
  rw [covRaw, Moments.cov2, zeros_pair μ hX hx i j hij, zeros_single μ hX hx i,
    zeros_single μ hX hx j]
  ring

theorem pair_inversion (hX : Binary X) (hE : Binary E) (hx : Measurable X)
    (he : Measurable E) (hind : IndepFun X E μ) (i j : ι) (hij : i ≠ j)
    (hd : 0 < zeros μ E {i,j}) :
    covRaw μ X i j =
      (covRaw μ (mask X E) i j - zeros μ X {i} * zeros μ X {j} * covRaw μ E i j) /
        zeros μ E {i,j} := by
  rw [covariance_zeros μ hX hx i j hij, covariance_zeros μ (mask_binary hX hE)
    (mask_measurable hx he) i j hij, covariance_zeros μ hE he i j hij,
    zeros_factor hX hE hx he hind, zeros_factor hX hE hx he hind,
    zeros_factor hX hE hx he hind, eq_div_iff hd.ne']
  ring

theorem third_inversion (μ : Measure Ω) [IsProbabilityMeasure μ] (hX : Binary X)
    (hx : Measurable X) (i j k : ι) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    thirdCentral μ X i j k =
      - zeros μ X {i,j,k} + zeros μ X {i} * zeros μ X {j,k} +
        zeros μ X {j} * zeros μ X {i,k} + zeros μ X {k} * zeros μ X {i,j} -
        2 * zeros μ X {i} * zeros μ X {j} * zeros μ X {k} := by
  rw [thirdCentral, Moments.cum3, zeros_triple μ hX hx i j k hij hik hjk,
    zeros_pair μ hX hx j k hjk, zeros_pair μ hX hx i k hik, zeros_pair μ hX hx i j hij,
    zeros_single μ hX hx i, zeros_single μ hX hx j, zeros_single μ hX hx k]
  ring


omit [DecidableEq ι] in
lemma covariance_raw (μ : Measure Ω) [IsProbabilityMeasure μ] (hX : Binary X)
    (hx : Measurable X) (i j : ι) :
    covariance (fun ω => X ω i) (fun ω => X ω j) μ = covRaw μ X i j := by
  have hl (l : ι) : MemLp (fun ω => X ω l) 2 μ :=
    MemLp.of_bound (measurable_pi_iff.mp hx l).aestronglyMeasurable 1 (binary_bound hX l)
  rw [covariance_eq_sub (hl i) (hl j)]
  rfl

omit [DecidableEq ι] in
lemma central3_raw (μ : Measure Ω) [IsProbabilityMeasure μ] (hX : Binary X)
    (hx : Measurable X) (i j k : ι) :
    central3 μ X i j k = thirdCentral μ X i j k := by
  let a := meanOf μ X i
  let b := meanOf μ X j
  let c := meanOf μ X k
  have h (ω : Ω) : (X ω i - a) * (X ω j - b) * (X ω k - c) =
      X ω i * X ω j * X ω k - a * (X ω j * X ω k) - b * (X ω i * X ω k) -
      c * (X ω i * X ω j) + a*b*X ω k + a*c*X ω j + b*c*X ω i - a*b*c := by ring
  have h1 := binary_int (μ := μ) hX hx
  have h2 := binary_pair_int (μ := μ) hX hx
  have h3 := (h2 i j).mul_bdd (measurable_pi_iff.mp hx k).aestronglyMeasurable (binary_bound hX k)
  have h4 := h3.sub' ((h2 j k).const_mul a)
  have h5 := h4.sub' ((h2 i k).const_mul b)
  have h6 := h5.sub' ((h2 i j).const_mul c)
  have h7 := h6.fun_add ((h1 k).const_mul (a*b))
  have h8 := h7.fun_add ((h1 j).const_mul (a*c))
  have h9 := h8.fun_add ((h1 i).const_mul (b*c))
  change (∫ ω, (X ω i - a) * (X ω j - b) * (X ω k - c) ∂μ) = _
  simp_rw [h]
  rw [integral_sub h9 (integrable_const _), integral_add h8 ((h1 i).const_mul _),
    integral_add h7 ((h1 j).const_mul _), integral_add h6 ((h1 k).const_mul _),
    integral_sub h5 ((h2 i j).const_mul _), integral_sub h4 ((h2 i k).const_mul _),
    integral_sub h3 ((h2 j k).const_mul _), integral_const, probReal_univ, one_smul]
  simp only [integral_const_mul, thirdCentral, Moments.cum3, second, third, a, b, c, meanOf]
  ring

end RnaCone.Masking

namespace RnaCone
open Masking

theorem thm3_4_survival_ratio_proved {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X E : Ω → ι → ℝ) (hX : Binary X) (hE : Binary E)
    (hXm : Measurable X) (hEm : Measurable E) (hind : IndepFun X E μ) (S : Finset ι)
    (hS : 0 < zeros μ E S) :
    zeros μ X S = zeros μ (mask X E) S / zeros μ E S := by
  exact survival_ratio hX hE hXm hEm hind S hS

theorem thm3_4_first_proved {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X E : Ω → ι → ℝ) (hX : Binary X) (hE : Binary E)
    (hXm : Measurable X) (hEm : Measurable E) (hind : IndepFun X E μ) (i : ι)
    (hi : 0 < zeros μ E {i}) :
    meanOf μ X i = 1 - zeros μ X {i} ∧
      zeros μ X {i} = (1 - meanOf μ (mask X E) i) / (1 - meanOf μ E i) := by
  exact single_inversion hX hE hXm hEm hind i hi

theorem thm3_4_second_proved {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X E : Ω → ι → ℝ) (hX : Binary X) (hE : Binary E)
    (hXm : Measurable X) (hEm : Measurable E) (hind : IndepFun X E μ) (i j : ι) (hij : i ≠ j)
    (hd : 0 < zeros μ E {i, j}) :
    covariance (fun ω => X ω i) (fun ω => X ω j) μ =
        zeros μ X {i, j} - zeros μ X {i} * zeros μ X {j} ∧
      covariance (fun ω => X ω i) (fun ω => X ω j) μ =
        (covariance (fun ω => mask X E ω i) (fun ω => mask X E ω j) μ -
          zeros μ X {i} * zeros μ X {j} * covariance (fun ω => E ω i) (fun ω => E ω j) μ) /
          zeros μ E {i, j} := by
  rw [covariance_raw μ hX hXm i j, covariance_raw μ hE hEm i j,
    covariance_raw μ (mask_binary hX hE) (mask_measurable hXm hEm) i j]
  exact ⟨covariance_zeros μ hX hXm i j hij, pair_inversion hX hE hXm hEm hind i j hij hd⟩

theorem thm3_4_third_proved {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ι → ℝ) (hX : Binary X) (hXm : Measurable X)
    (i j k : ι) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    central3 μ X i j k =
      -zeros μ X {i, j, k} + zeros μ X {i} * zeros μ X {j, k} +
        zeros μ X {j} * zeros μ X {i, k} + zeros μ X {k} * zeros μ X {i, j} -
        2 * zeros μ X {i} * zeros μ X {j} * zeros μ X {k} := by
  rw [central3_raw μ hX hXm]
  exact third_inversion μ hX hXm i j k hij hik hjk

theorem thm3_4_zero_signal_proved {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ι → ℝ) (h : ∀ᵐ ω ∂μ, ∀ i, X ω i = 0) (S : Finset ι)
    (i j k : ι) :
    zeros μ X S = 1 ∧ meanOf μ X i = 0 ∧
      covariance (fun ω => X ω i) (fun ω => X ω j) μ = 0 ∧ central3 μ X i j k = 0 := by
  have h1 (l : ι) : meanOf μ X l = 0 := integral_eq_zero_of_ae (h.mono fun _ hw => hw l)
  have h0 : zeros μ X S = 1 := by
    calc
      _ = ∫ _ : Ω, (1:ℝ) ∂μ := integral_congr_ae (h.mono fun _ hw => by simp [hw])
      _ = 1 := by simp
  refine ⟨h0, h1 i, integral_eq_zero_of_ae ?_, integral_eq_zero_of_ae ?_⟩
  · filter_upwards [h] with ω hw
    change (X ω i - meanOf μ X i) * (X ω j - meanOf μ X j) = 0
    simp [hw, h1]
  · filter_upwards [h] with ω hw
    simp [hw, h1]

end RnaCone
