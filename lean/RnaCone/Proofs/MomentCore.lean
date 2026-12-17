-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RnaCone.Defs.Model
public import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
open Filter Topology
namespace RnaCone.Moments

variable {ι : Type*}

/-- Two-point expectation with first state probability w. -/
def mix (w x y : ℝ) : ℝ := w * x + (1 - w) * y

def contrast (x y : ι → ℝ) (i : ι) : ℝ := x i - y i

/-- Covariance expressed in raw moments, for distinct coordinates. -/
def cov2 (m : ι → ℝ) (m2 : ι → ι → ℝ) (i j : ι) : ℝ := m2 i j - m i * m j

/-- Third central moment expressed in raw moments, for distinct coordinates. -/
def cum3 (m : ι → ℝ) (m2 : ι → ι → ℝ) (m3 : ι → ι → ι → ℝ)
    (i j k : ι) : ℝ :=
  m3 i j k - m i * m2 j k - m j * m2 i k - m k * m2 i j + 2 * m i * m j * m k

def mean (w : ℝ) (x y : ι → ℝ) (i : ι) : ℝ := mix w (x i) (y i)

/-- Conditional products give this off-diagonal raw moment. -/
def pair (w : ℝ) (x y : ι → ℝ) (i j : ι) : ℝ := mix w (x i * x j) (y i * y j)

/-- Conditional products give this raw moment for three distinct indices. -/
def triple (w : ℝ) (x y : ι → ℝ) (i j k : ι) : ℝ :=
  mix w (x i * x j * x k) (y i * y j * y k)

def cov (w : ℝ) (x y : ι → ℝ) := cov2 (mean w x y) (pair w x y)

def cumulant (w : ℝ) (x y : ι → ℝ) :=
  cum3 (mean w x y) (pair w x y) (triple w x y)

def scale (w v sign : ℝ) : ℝ := sign * Real.sqrt (w * (1 - w) / (v * (1 - v)))

def twinFirst (w v sign : ℝ) (x y : ι → ℝ) (i : ι) : ℝ :=
  mean w x y i + (1 - v) * (scale w v sign * contrast x y i)

def twinSecond (w v sign : ℝ) (x y : ι → ℝ) (i : ι) : ℝ :=
  mean w x y i - v * (scale w v sign * contrast x y i)

def proj (A : Finset ι) (weight d : ι → ℝ) : ℝ := ∑ i ∈ A, weight i * d i

def pooled2 (A B : Finset ι) (weight : ι → ℝ) (K : ι → ι → ℝ) : ℝ :=
  ∑ i ∈ A, ∑ j ∈ B, weight i * weight j * K i j

def pooled3 (A B C : Finset ι) (weight : ι → ℝ) (T : ι → ι → ι → ℝ) : ℝ :=
  ∑ i ∈ A, ∑ j ∈ B, ∑ k ∈ C, weight i * weight j * weight k * T i j k

def bridge (A B C : Finset ι) (weight : ι → ℝ) (K : ι → ι → ℝ) : ℝ :=
  pooled2 A B weight K * pooled2 A C weight K * pooled2 B C weight K

def ratio (A B C : Finset ι) (weight : ι → ℝ) (K : ι → ι → ℝ)
    (T : ι → ι → ι → ℝ) : ℝ := pooled3 A B C weight T ^ 2 / bridge A B C weight K

def gamma (w : ℝ) : ℝ := (1 - 2 * w) ^ 2 / (w * (1 - w))

end RnaCone.Moments

namespace RnaCone.Moments

variable {ι : Type*}

theorem cov_factor (w : ℝ) (x y : ι → ℝ) (i j : ι) :
    cov w x y i j = w * (1 - w) * contrast x y i * contrast x y j := by
  unfold cov cov2 mean pair mix contrast
  ring

theorem cumulant_factor (w : ℝ) (x y : ι → ℝ) (i j k : ι) :
    cumulant w x y i j k =
      w * (1 - w) * (1 - 2*w) * contrast x y i * contrast x y j * contrast x y k := by
  unfold cumulant cum3 mean pair triple mix contrast
  ring

lemma scale_sq {w v sign : ℝ} (hw : 0 < w ∧ w < 1) (hv : 0 < v ∧ v < 1)
    (hs : sign = 1 ∨ sign = -1) : v * (1 - v) * scale w v sign ^ 2 = w * (1 - w) := by
  have h1 := mul_pos hw.1 (sub_pos.mpr hw.2)
  have h2 := mul_pos hv.1 (sub_pos.mpr hv.2)
  have hs2 : sign ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  rw [scale, mul_pow, hs2, one_mul, Real.sq_sqrt (div_pos h1 h2).le,
    mul_div_cancel₀ _ h2.ne']

/-- Both choices of sign preserve all means and all off-diagonal covariances. -/
theorem gauge (w v sign : ℝ) (x y : ι → ℝ) (hw : 0 < w ∧ w < 1)
    (hv : 0 < v ∧ v < 1) (hs : sign = 1 ∨ sign = -1) :
    (∀ i, mean v (twinFirst w v sign x y) (twinSecond w v sign x y) i = mean w x y i) ∧
    (∀ i j, i ≠ j → cov v (twinFirst w v sign x y) (twinSecond w v sign x y) i j =
      cov w x y i j) := by
  have diff (i : ι) :
      contrast (twinFirst w v sign x y) (twinSecond w v sign x y) i =
        scale w v sign * contrast x y i := by
    rw [contrast, twinFirst, twinSecond]
    ring
  constructor
  · intro i
    rw [mean, mix, twinFirst, twinSecond]
    ring
  · intro i j _
    rw [cov_factor, cov_factor, diff, diff]
    linear_combination (contrast x y i * contrast x y j) * scale_sq hw hv hs

theorem label_swap (w : ℝ) (x y : ι → ℝ) (hw : 0 < w ∧ w < 1) :
    twinFirst w (1 - w) (-1) x y = y ∧ twinSecond w (1 - w) (-1) x y = x := by
  have hw' := mul_pos hw.1 (sub_pos.mpr hw.2)
  have h : scale w (1 - w) (-1) = -1 := by
    rw [scale, sub_sub_cancel, mul_comm (1 - w) w, div_self hw'.ne', Real.sqrt_one, mul_one]
  constructor <;> funext i <;> simp only [twinFirst, twinSecond, h, mean, mix, contrast] <;> ring

/-- Strict interior gives a closed interval of feasible alternatives on the positive branch. -/
theorem gauge_interval [Finite ι] (w : ℝ) (x y : ι → ℝ)
    (hw : 0 < w ∧ w < 1) (hx : ∀ i, 0 < x i ∧ x i < 1) (hy : ∀ i, 0 < y i ∧ y i < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v : ℝ, |v - w| ≤ ε →
      (0 < v ∧ v < 1) ∧ ∀ i, twinFirst w v 1 x y i ∈ Set.Ioo (0:ℝ) 1 ∧
        twinSecond w v 1 x y i ∈ Set.Ioo (0:ℝ) 1 := by
  have hn := (mul_pos hw.1 (sub_pos.mpr hw.2)).ne'
  have sc : ContinuousAt (fun v => scale w v 1) w := by
    unfold scale
    fun_prop (disch := exact hn)
  have hsc : scale w w 1 = 1 := by rw [scale, div_self hn, Real.sqrt_one, one_mul]
  have he : ∀ᶠ v in 𝓝 w, (0 < v ∧ v < 1) ∧ ∀ i, twinFirst w v 1 x y i ∈ Set.Ioo (0:ℝ) 1 ∧
      twinSecond w v 1 x y i ∈ Set.Ioo (0:ℝ) 1 := by
    refine (show ∀ᶠ v in 𝓝 w, 0 < v ∧ v < 1 from Ioo_mem_nhds hw.1 hw.2).and ?_
    rw [eventually_all]
    intro i
    have h1 : twinFirst w w 1 x y i = x i := by
      rw [twinFirst, hsc, mean, mix, contrast]
      ring
    have h2 : twinSecond w w 1 x y i = y i := by
      rw [twinSecond, hsc, mean, mix, contrast]
      ring
    have c1 : ContinuousAt (fun v => twinFirst w v 1 x y i) w := by
      unfold twinFirst
      fun_prop
    have c2 : ContinuousAt (fun v => twinSecond w v 1 x y i) w := by
      unfold twinSecond
      fun_prop
    exact (c1.eventually (isOpen_Ioo.eventually_mem (h1.symm ▸ hx i : twinFirst w w 1 x y i ∈ Set.Ioo (0:ℝ) 1))).and
      (c2.eventually (isOpen_Ioo.eventually_mem (h2.symm ▸ hy i : twinSecond w w 1 x y i ∈ Set.Ioo (0:ℝ) 1)))
  obtain ⟨ε, hε, hh⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp he
  exact ⟨ε, hε, fun v hv => hh (by rwa [Metric.mem_closedBall, Real.dist_eq])⟩

end RnaCone.Moments

namespace RnaCone.Moments

variable {ι : Type*}

lemma pair_sum (A B : Finset ι) (weight d e : ι → ℝ) (c : ℝ) :
    pooled2 A B weight (fun i j => c * d i * e j) =
      c * proj A weight d * proj B weight e := by
  unfold pooled2 proj
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

lemma triple_sum (A B C : Finset ι) (weight d e f : ι → ℝ) (c : ℝ) :
    pooled3 A B C weight (fun i j k => c * d i * e j * f k) =
      c * proj A weight d * proj B weight e * proj C weight f := by
  unfold pooled3 proj
  rw [Finset.mul_sum (s := A), Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum (s := B), Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma pooled2_cross {A B : Finset ι} (hab : Disjoint A B)
    (weight d : ι → ℝ) (K : ι → ι → ℝ) (c : ℝ)
    (hK : ∀ i j, i ≠ j → K i j = c * d i * d j) :
    pooled2 A B weight K = c * proj A weight d * proj B weight d := by
  rw [← pair_sum]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  rw [hK i j (fun h => Finset.disjoint_left.mp hab hi (h.symm ▸ hj))]

lemma pooled3_cross {A B C : Finset ι} (hab : Disjoint A B) (hac : Disjoint A C)
    (hbc : Disjoint B C) (weight d : ι → ℝ) (T : ι → ι → ι → ℝ) (c : ℝ)
    (hT : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → T i j k = c * d i * d j * d k) :
    pooled3 A B C weight T = c * proj A weight d * proj B weight d * proj C weight d := by
  rw [← triple_sum]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj =>
    Finset.sum_congr rfl fun k hk => ?_
  rw [hT i j k (fun h => Finset.disjoint_left.mp hab hi (h.symm ▸ hj))
    (fun h => Finset.disjoint_left.mp hac hi (h.symm ▸ hk))
    (fun h => Finset.disjoint_left.mp hbc hj (h.symm ▸ hk))]

/-- Disjoint blocks make the diagonal irrelevant. Negative product rules out
every positive rank-one factorization of the off-diagonal entries. -/
theorem bridge_sign (A B C : Finset ι) (weight d : ι → ℝ) (K : ι → ι → ℝ) (w : ℝ)
    (hw : 0 < w ∧ w < 1) (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C)
    (hK : ∀ i j, i ≠ j → K i j = w * (1 - w) * d i * d j) :
    bridge A B C weight K =
      w^3 * (1 - w)^3 * proj A weight d ^ 2 * proj B weight d ^ 2 * proj C weight d ^ 2 ∧
    0 ≤ bridge A B C weight K := by
  have h : bridge A B C weight K =
      w^3 * (1 - w)^3 * proj A weight d ^ 2 * proj B weight d ^ 2 * proj C weight d ^ 2 := by
    rw [bridge, pooled2_cross hab weight d K _ hK, pooled2_cross hac weight d K _ hK,
      pooled2_cross hbc weight d K _ hK]
    ring
  refine ⟨h, ?_⟩
  rw [h]
  have h0 := hw.1
  have h1 := sub_pos.mpr hw.2
  positivity

theorem major_fraction (w : ℝ) (hw : 0 < w ∧ w < 1) :
    max w (1-w) = (1 + Real.sqrt (gamma w / (gamma w + 4))) / 2 := by
  have h0 := hw.1
  have h1 := sub_pos.mpr hw.2
  have hp := mul_pos h0 h1
  have h : gamma w + 4 = 1 / (w * (1-w)) := by
    unfold gamma
    field_simp
    ring
  rw [h, gamma, div_div_div_cancel_right₀ hp.ne', div_one, Real.sqrt_sq_eq_abs]
  rcases le_total w (1-w) with hw' | hw'
  · rw [max_eq_right hw', abs_of_nonneg (by linarith : 0 ≤ 1 - 2*w)]
    ring
  · rw [max_eq_left hw', abs_of_nonpos (by linarith : 1 - 2*w ≤ 0)]
    ring

theorem log_odds (w : ℝ) (hw : 0 < w ∧ w < 1) :
    |Real.log (w / (1 - w))| = 2 * Real.arsinh (Real.sqrt (gamma w) / 2) := by
  have h0 := hw.1
  have h1 := sub_pos.mpr hw.2
  let x := |Real.log (w / (1 - w))| / 2
  have hx : 2 * x = |Real.log (w / (1 - w))| := by unfold x; ring
  have hcosh : Real.cosh (2*x) = 1 + gamma w / 2 := by
    rw [hx, Real.cosh_abs, Real.cosh_log (div_pos h0 h1), gamma]
    field_simp
    ring
  rw [Real.cosh_two_mul, Real.cosh_sq] at hcosh
  have hs : gamma w = (2 * Real.sinh x)^2 := by nlinarith only [hcosh]
  have hn : 0 ≤ Real.sinh x := Real.sinh_nonneg_iff.mpr (by unfold x; positivity)
  rw [hs, Real.sqrt_sq (by positivity), mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    Real.arsinh_sinh, hx]


/-- The scale-free invariant, including positivity of its denominator.
The tensors need agree with conditional products only at distinct indices. -/
theorem occupancy (A B C : Finset ι) (weight x y : ι → ℝ) (w : ℝ)
    (m2 : ι → ι → ℝ) (m3 : ι → ι → ι → ℝ)
    (hw : 0 < w ∧ w < 1) (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C)
    (h2 : ∀ i j, i ≠ j → m2 i j = pair w x y i j)
    (h3 : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → m3 i j k = triple w x y i j k)
    (ha : proj A weight (contrast x y) ≠ 0) (hb : proj B weight (contrast x y) ≠ 0)
    (hc : proj C weight (contrast x y) ≠ 0) :
    0 < bridge A B C weight (cov2 (mean w x y) m2) ∧
    ratio A B C weight (cov2 (mean w x y) m2) (cum3 (mean w x y) m2 m3) = gamma w ∧
    gamma w = 1 / (w * (1 - w)) - 4 ∧ 0 ≤ gamma w ∧
    max w (1-w) = (1 + Real.sqrt (gamma w / (gamma w + 4))) / 2 ∧
    |Real.log (w / (1 - w))| = 2 * Real.arsinh (Real.sqrt (gamma w) / 2) := by
  have hk : ∀ i j, i ≠ j → cov2 (mean w x y) m2 i j =
      w * (1 - w) * contrast x y i * contrast x y j := by
    intro i j hij
    rw [cov2, h2 i j hij]
    exact cov_factor w x y i j
  have ht : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → cum3 (mean w x y) m2 m3 i j k =
      w * (1 - w) * (1 - 2*w) * contrast x y i * contrast x y j * contrast x y k := by
    intro i j k hij hik hjk
    rw [cum3, h3 i j k hij hik hjk, h2 i j hij, h2 i k hik, h2 j k hjk]
    exact cumulant_factor w x y i j k
  have h0 := hw.1
  have h1 := sub_pos.mpr hw.2
  have hprod := (bridge_sign A B C weight (contrast x y) _ w hw hab hac hbc hk).1
  refine ⟨?_, ?_, ?_, ?_, major_fraction w hw, log_odds w hw⟩
  · rw [hprod]
    positivity
  · rw [ratio, hprod, pooled3_cross hab hac hbc weight (contrast x y) _ _ ht, gamma]
    field_simp
  · unfold gamma
    field_simp
    ring
  · exact div_nonneg (sq_nonneg _) (mul_pos h0 h1).le

end RnaCone.Moments
