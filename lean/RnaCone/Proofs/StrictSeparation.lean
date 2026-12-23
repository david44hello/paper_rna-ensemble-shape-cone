-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module


public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Field

/-! Separation for finitely many inequality constraints. The distinguished
coordinate is the objective residual. Strict feasibility of the other
coordinates permits normalization of the separating functional. -/

public section
namespace RnaCone.Duality
open Filter Topology Finset

lemma slope_nonneg {a b : ℝ} (h : ∀ t : ℝ, 0 ≤ t → 0 ≤ a + t*b) : 0 ≤ b := by
  by_contra! hb
  have ha : 0 ≤ a := by simpa using h 0 le_rfl
  have hz := h ((a + 1) / (-b)) (div_nonneg (by positivity) (neg_nonneg.mpr hb.le))
  rw [div_neg, neg_mul, div_mul_cancel₀ _ hb.ne] at hz
  linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma linear_coordinates (f : StrongDual ℝ (ι → ℝ)) (x : ι → ℝ) :
    f x = ∑ i, f (Pi.single i 1) * x i := by
  have hx : x = ∑ i, x i • (Pi.single i 1 : ι → ℝ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  calc
    f x = f (∑ i, x i • (Pi.single i 1 : ι → ℝ)) := congrArg f hx
    _ = _ := by simp [map_sum, map_smul, mul_comm]

lemma separate_residuals (K : Set (ι → ℝ)) (o : ι) (hK : Convex ℝ K)
    (hno : ∀ x ∈ K, ¬ ∀ i, x i < 0)
    (hstrict : ∃ y ∈ K, ∀ i, i ≠ o → y i < 0) :
    ∃ w : ι → ℝ, w o = 1 ∧ (∀ i, 0 ≤ w i) ∧ ∀ x ∈ K, 0 ≤ ∑ i, w i * x i := by
  let N : Set (ι → ℝ) := {x | ∀ i, x i < 0}
  have hn : Convex ℝ N := by
    intro x hx y hy a b ha hb hab i
    change a * x i + b * y i < 0
    have hu := mul_nonpos_of_nonneg_of_nonpos ha (hx i).le
    have hv := mul_nonpos_of_nonneg_of_nonpos hb (hy i).le
    rcases ha.eq_or_lt with ha' | ha'
    · exact add_neg_of_nonpos_of_neg hu (mul_neg_of_pos_of_neg (by linarith) (hy i))
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg ha' (hx i)) hv
  have hop : IsOpen N := by
    unfold N
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i) continuous_const
  obtain ⟨f, u, hneg, hpos⟩ := geometric_hahn_banach_open hn hop hK
    (Set.disjoint_left.mpr fun x hx h => hno x h hx)
  have hu : 0 ≤ u := by
    have hc : Continuous (fun t : ℝ => f (fun _ : ι => t)) :=
      f.continuous.comp (continuous_pi fun _ => continuous_id)
    have hl : Tendsto (fun t : ℝ => f (fun _ : ι => t)) (𝓝[<] 0) (𝓝 0) := by
      simpa only [show (fun _ : ι => (0:ℝ)) = 0 from rfl, map_zero] using (hc.continuousWithinAt (x := 0) (s := Set.Iio 0)).tendsto
    refine le_of_tendsto hl ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hneg _ (show (fun _ : ι => t) ∈ N from fun _ => ht)).le
  let e := fun i => (Pi.single i 1 : ι → ℝ)
  have hnon (i : ι) : 0 ≤ f (e i) := by
    let v : ι → ℝ := fun _ => -1
    apply slope_nonneg (a := u - f v)
    intro t ht
    have hmem : v - t • e i ∈ N := by
      intro j
      change -1 - t * e i j < 0
      have hj : 0 ≤ e i j := by simp [e, Pi.single_apply]; split <;> simp
      linarith [mul_nonneg ht hj]
    have hh := hneg _ hmem
    rw [map_sub, map_smul, smul_eq_mul] at hh
    linarith
  have ho : 0 < f (e o) := by
    obtain ⟨y, hy, hy'⟩ := hstrict
    have hmem : y - (y o + 1) • e o ∈ N := by
      intro i
      change y i - (y o + 1) * e o i < 0
      by_cases hi : i = o
      · subst i
        simp [e]
      · simpa [e, Pi.single_apply, hi] using hy' i hi
    have hh := (hneg _ hmem).trans_le (hpos y hy)
    rw [map_sub, map_smul, smul_eq_mul] at hh
    refine (hnon o).lt_of_ne ?_
    intro hz
    rw [← hz, mul_zero, sub_zero] at hh
    exact lt_irrefl _ hh
  refine ⟨fun i => f (e i) / f (e o), div_self ho.ne',
    fun i => div_nonneg (hnon i) ho.le, ?_⟩
  intro x hx
  simp_rw [div_mul_eq_mul_div, ← sum_div]
  unfold e
  exact div_nonneg (by rw [← linear_coordinates]; exact hu.trans (hpos x hx)) ho.le

end RnaCone.Duality
