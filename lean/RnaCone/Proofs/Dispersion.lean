-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RnaCone.Proofs.MomentCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Filter
namespace RnaCone.Moments

variable {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (D : Ω → ℝ)

def moment (k : ℕ) : ℝ := ∫ ω, D ω ^ k ∂μ

def kappa : ℝ := moment μ D 3 ^ 2 / moment μ D 2 ^ 3

variable (w : ℝ) (x y : ι → ℝ)

def linearMean (i : ι) : ℝ :=
  ∫ ω, mix w (x i * D ω) (y i * D ω) ∂μ

def linearPair (i j : ι) : ℝ :=
  ∫ ω, mix w ((x i * D ω) * (x j * D ω)) ((y i * D ω) * (y j * D ω)) ∂μ

def linearTriple (i j k : ι) : ℝ :=
  ∫ ω, mix w ((x i * D ω) * (x j * D ω) * (x k * D ω))
    ((y i * D ω) * (y j * D ω) * (y k * D ω)) ∂μ

def linearCov := cov2 (linearMean μ D w x y) (linearPair μ D w x y)

def linearCum := cum3 (linearMean μ D w x y) (linearPair μ D w x y)
  (linearTriple μ D w x y)

end RnaCone.Moments

namespace RnaCone.Moments

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {D : Ω → ℝ}

lemma positive_integral {f : Ω → ℝ} (hf : ∀ᵐ ω ∂μ, 0 < f ω) (hi : Integrable f μ) :
    0 < ∫ ω, f ω ∂μ := by
  have hn : 0 ≤ᵐ[μ] f := hf.mono fun _ h => h.le
  refine lt_of_le_of_ne (integral_nonneg_of_ae hn) ?_
  intro hz
  obtain ⟨ω, hp, he⟩ := (hf.and ((integral_eq_zero_iff_of_nonneg_ae hn hi).mp hz.symm)).exists
  exact hp.ne' he

lemma lower_moments (hm : Measurable D) (hp : ∀ᵐ ω ∂μ, 0 < D ω)
    (hi : Integrable (fun ω => D ω ^ 3) μ) :
    Integrable (fun ω => D ω ^ 2) μ ∧ 0 < moment μ D 1 ∧
      0 < moment μ D 2 ∧ 0 < moment μ D 3 := by
  have h2 : Integrable (fun ω => D ω ^ 2) μ := by
    refine ((integrable_const (1:ℝ)).fun_add hi).mono_nonneg (hm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun _ => sq_nonneg _) ?_
    filter_upwards [hp] with ω h
    rcases le_total (D ω) 1 with hw | hw
    · nlinarith [pow_pos h 3]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hw) (sq_nonneg (D ω))]
  have h1 : Integrable D μ := by
    refine ((integrable_const (1:ℝ)).fun_add h2).mono_nonneg hm.aestronglyMeasurable
      (hp.mono fun _ h => h.le) (ae_of_all _ fun ω => ?_)
    nlinarith [sq_nonneg (D ω - 1)]
  exact ⟨h2, by simpa [moment] using positive_integral hp h1,
    positive_integral (hp.mono fun _ h => pow_pos h 2) h2,
    positive_integral (hp.mono fun _ h => pow_pos h 3) hi⟩

/-- The integrated difference from the tangent at the root mean square.
It vanishes exactly when the dose is constant almost surely. -/
theorem dispersion (hm : Measurable D) (hp : ∀ᵐ ω ∂μ, 0 < D ω)
    (hi : Integrable (fun ω => D ω ^ 3) μ) :
    1 ≤ kappa μ D ∧ (kappa μ D = 1 ↔ ∃ c : ℝ, ∀ᵐ ω ∂μ, D ω = c) := by
  obtain ⟨h2, _, h2p, h3p⟩ := lower_moments hm hp hi
  let r := Real.sqrt (moment μ D 2)
  have hr : 0 < r := Real.sqrt_pos.mpr h2p
  have hr2 : r ^ 2 = moment μ D 2 := Real.sq_sqrt h2p.le
  have hr6 : (r ^ 3) ^ 2 = moment μ D 2 ^ 3 := by rw [← hr2]; ring
  let gap := fun ω => 2 * D ω ^ 3 - (3*r) * D ω ^ 2 + r ^ 3
  have factor (ω : Ω) : gap ω = (D ω - r)^2 * (2 * D ω + r) := by unfold gap; ring
  have hn : 0 ≤ᵐ[μ] gap := by
    filter_upwards [hp] with ω hw
    change 0 ≤ gap ω
    rw [factor]
    positivity
  have hgap := (hi.const_mul 2).sub' (h2.const_mul (3*r))
  have hi' : Integrable gap μ := hgap.fun_add (integrable_const _)
  have he : (∫ ω, gap ω ∂μ) = 2 * (moment μ D 3 - r ^ 3) := by
    unfold gap
    rw [integral_add hgap (integrable_const _), integral_sub (hi.const_mul 2) (h2.const_mul (3*r)),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul]
    change 2 * moment μ D 3 - 3*r * moment μ D 2 + r ^ 3 = _
    rw [← hr2]
    ring
  have hle : r ^ 3 ≤ moment μ D 3 := by linarith only [integral_nonneg_of_ae hn, he]
  have hd := pow_pos h2p 3
  constructor
  · rw [kappa, one_le_div hd, ← hr6]
    exact (sq_le_sq₀ (pow_pos hr 3).le h3p.le).mpr hle
  constructor
  · intro h
    rw [kappa, div_eq_one_iff_eq hd.ne', ← hr6,
      sq_eq_sq₀ h3p.le (pow_pos hr 3).le] at h
    have hz := (integral_eq_zero_iff_of_nonneg_ae hn hi').mp (by rw [he, h]; ring)
    refine ⟨r, ?_⟩
    filter_upwards [hz, hp] with ω hw hw'
    change gap ω = 0 at hw
    rw [factor] at hw
    have hpos : 0 < 2 * D ω + r := by positivity
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hw).resolve_right hpos.ne'))
  · rintro ⟨c, hc⟩
    have hv (n : ℕ) : moment μ D n = c ^ n := by
      calc
        _ = ∫ _ : Ω, c ^ n ∂μ := integral_congr_ae (hc.mono fun _ h => by rw [h])
        _ = _ := by simp
    rw [kappa, div_eq_one_iff_eq hd.ne', hv, hv]
    ring

end RnaCone.Moments

namespace RnaCone.Moments

variable {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (D : Ω → ℝ)
variable (w : ℝ) (x y : ι → ℝ)

lemma linear_mean_eval (i : ι) :
    linearMean μ D w x y i = moment μ D 1 * mix w (x i) (y i) := by
  rw [linearMean, moment, ← integral_mul_const]
  apply integral_congr_ae
  exact ae_of_all _ fun ω => by unfold mix; ring

lemma linear_pair_eval (i j : ι) :
    linearPair μ D w x y i j = moment μ D 2 * mix w (x i * x j) (y i * y j) := by
  rw [linearPair, moment, ← integral_mul_const]
  apply integral_congr_ae
  exact ae_of_all _ fun ω => by unfold mix; ring

lemma linear_triple_eval (i j k : ι) :
    linearTriple μ D w x y i j k = moment μ D 3 * mix w (x i * x j * x k) (y i * y j * y k) := by
  rw [linearTriple, moment, ← integral_mul_const]
  apply integral_congr_ae
  exact ae_of_all _ fun ω => by unfold mix; ring

/-- Sum a form in a single two-state argument, with all other arguments fixed. -/
lemma project_linear (A : Finset ι) (weight : ι → ℝ) (F : ℝ → ℝ → ℝ)
    (h : ∀ a b, F a b = a * F 1 0 + b * F 0 1) :
    (∑ i ∈ A, weight i * F (x i) (y i)) = F (proj A weight x) (proj A weight y) := by
  rw [h (proj A weight x), proj, proj, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h (x i)]
  ring

lemma proj_zero (A : Finset ι) (weight : ι → ℝ) (hd : 0 < moment μ D 1)
    (ha : proj A weight (linearMean μ D w x y) = 0) :
    proj A weight x = (1-w) * proj A weight (contrast x y) ∧
    proj A weight y = -w * proj A weight (contrast x y) := by
  have h : mix w (proj A weight x) (proj A weight y) = 0 := by
    apply (mul_eq_zero.mp (show moment μ D 1 * mix w (proj A weight x) (proj A weight y) = 0 from ?_)).resolve_left hd.ne'
    rw [← ha, ← project_linear x y A weight (mix w) (by intros; unfold mix; ring),
      Finset.mul_sum, proj]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [linear_mean_eval]
    ring
  have d : proj A weight (contrast x y) = proj A weight x - proj A weight y := by
    simp [proj, contrast, mul_sub, Finset.sum_sub_distrib]
  rw [d]
  unfold mix at h
  constructor <;> linarith

lemma pooled_bilinear (A B : Finset ι) (weight : ι → ℝ) (F : ℝ → ℝ → ℝ → ℝ → ℝ)
    (h1 : ∀ a b c d, F a b c d = a * F 1 0 c d + b * F 0 1 c d)
    (h2 : ∀ a b c d, F a b c d = c * F a b 1 0 + d * F a b 0 1) :
    pooled2 A B weight (fun i j => F (x i) (y i) (x j) (y j)) =
      F (proj A weight x) (proj A weight y) (proj B weight x) (proj B weight y) := by
  rw [← project_linear x y A weight (fun a b => F a b (proj B weight x) (proj B weight y))
    (fun a b => h1 a b _ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← project_linear x y B weight (F (x i) (y i)) (h2 _ _), Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _

theorem linear_q2 (A B : Finset ι) (weight : ι → ℝ) (hd : 0 < moment μ D 1)
    (ha : proj A weight (linearMean μ D w x y) = 0)
    (hb : proj B weight (linearMean μ D w x y) = 0) :
    pooled2 A B weight (linearCov μ D w x y) =
      w * (1-w) * moment μ D 2 * proj A weight (contrast x y) * proj B weight (contrast x y) := by
  let F := fun a b c d => moment μ D 2 * mix w (a*c) (b*d) -
    moment μ D 1 * mix w a b * (moment μ D 1 * mix w c d)
  have h : linearCov μ D w x y = fun i j => F (x i) (y i) (x j) (y j) := by
    funext i j
    rw [linearCov, cov2, linear_pair_eval, linear_mean_eval, linear_mean_eval]
  obtain ⟨ha1, ha2⟩ := proj_zero μ D w x y A weight hd ha
  obtain ⟨hb1, hb2⟩ := proj_zero μ D w x y B weight hd hb
  rw [h, pooled_bilinear x y A B weight F (by intros; unfold F mix; ring)
    (by intros; unfold F mix; ring), ha1, ha2, hb1, hb2]
  unfold F mix
  ring


lemma pooled_trilinear (A B C : Finset ι) (weight : ι → ℝ)
    (F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (h1 : ∀ a b c d e f, F a b c d e f = a * F 1 0 c d e f + b * F 0 1 c d e f)
    (h2 : ∀ a b c d e f, F a b c d e f = c * F a b 1 0 e f + d * F a b 0 1 e f)
    (h3 : ∀ a b c d e f, F a b c d e f = e * F a b c d 1 0 + f * F a b c d 0 1) :
    pooled3 A B C weight (fun i j k => F (x i) (y i) (x j) (y j) (x k) (y k)) =
      F (proj A weight x) (proj A weight y) (proj B weight x) (proj B weight y)
        (proj C weight x) (proj C weight y) := by
  rw [← pooled_bilinear x y A B weight (fun a b c d => F a b c d (proj C weight x) (proj C weight y))
    (fun a b c d => h1 a b c d _ _) (fun a b c d => h2 a b c d _ _)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  rw [← project_linear x y C weight (F (x i) (y i) (x j) (y j)) (h3 _ _ _ _), Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _

set_option maxHeartbeats 800000 in
theorem linear_q3 (A B C : Finset ι) (weight : ι → ℝ) (hd : 0 < moment μ D 1)
    (ha : proj A weight (linearMean μ D w x y) = 0)
    (hb : proj B weight (linearMean μ D w x y) = 0)
    (hc : proj C weight (linearMean μ D w x y) = 0) :
    pooled3 A B C weight (linearCum μ D w x y) = w * (1-w) * (1-2*w) * moment μ D 3 *
      proj A weight (contrast x y) * proj B weight (contrast x y) * proj C weight (contrast x y) := by
  let F := fun a b c d e f => moment μ D 3 * mix w (a*c*e) (b*d*f) -
    moment μ D 1 * mix w a b * (moment μ D 2 * mix w (c*e) (d*f)) -
    moment μ D 1 * mix w c d * (moment μ D 2 * mix w (a*e) (b*f)) -
    moment μ D 1 * mix w e f * (moment μ D 2 * mix w (a*c) (b*d)) +
    2 * (moment μ D 1 * mix w a b) * (moment μ D 1 * mix w c d) * (moment μ D 1 * mix w e f)
  have h : linearCum μ D w x y = fun i j k => F (x i) (y i) (x j) (y j) (x k) (y k) := by
    funext i j k
    simp only [linearCum, cum3, linear_triple_eval, linear_pair_eval, linear_mean_eval, F]
  obtain ⟨ha1, ha2⟩ := proj_zero μ D w x y A weight hd ha
  obtain ⟨hb1, hb2⟩ := proj_zero μ D w x y B weight hd hb
  obtain ⟨hc1, hc2⟩ := proj_zero μ D w x y C weight hd hc
  rw [h, pooled_trilinear x y A B C weight F (by intros; unfold F mix; ring)
    (by intros; unfold F mix; ring) (by intros; unfold F mix; ring), ha1, ha2, hb1, hb2, hc1, hc2]
  have hzero (t : ℝ) : mix w ((1-w)*t) (-w*t) = 0 := by unfold mix; ring
  simp only [F, hzero, mul_zero, zero_mul, sub_zero, add_zero]
  unfold mix
  ring

end RnaCone.Moments
