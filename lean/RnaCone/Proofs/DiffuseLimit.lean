-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RnaCone.Proofs.PoissonLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
namespace RnaCone
open Finset
namespace Counts

lemma small_poisson (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
    |1 - (1 + r) * Real.exp (-r) - (1/2) * r^2| ≤ 2 * r^3 := by
  have h := Real.exp_bound (x := -r) (n := 3)
    (by rw [abs_neg, abs_of_pos hr]; exact hr1) (by decide)
  norm_num [sum_range_succ, Nat.factorial, abs_of_pos hr] at h
  have hr3 := pow_pos hr 3
  have hr4 := mul_le_of_le_one_right hr3.le hr1
  have hs : 0 ≤ 1 + r := by positivity
  obtain ⟨h1,h2⟩ := abs_le.mp h
  rw [abs_le]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left h1 hs,
    mul_le_mul_of_nonneg_left h2 hs, hr4, hr3]

lemma small_singleton (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
    |1 - Real.exp (-r) - r| ≤ r^2 := by
  have h := Real.abs_exp_sub_one_sub_id_le (x := -r) (by rwa [abs_neg, abs_of_pos hr])
  rw [← abs_neg, show -(1 - Real.exp (-r) - r) = Real.exp (-r) - 1 - -r by ring]
  rwa [neg_sq] at h

variable {L : ℕ} (p : Fin L → ℝ) (η r : ℝ) (he : 0 < η) (he1 : η ≤ 1)
    (hr : 0 < r) (hre : r ≤ η) (hs : ∑ l, p l = r)
    (hp : ∀ i, 0 < p i ∧ p i ≤ η*r)
include he he1 hr hre hs hp

lemma diffuse_mass :
    |massOf (prodBern p) (atLeast univ 2) / r^2 - 1/2| ≤ 5*η := by
  have hr1 := hre.trans he1
  have h := mass_error p (η*r) hp ((mul_le_of_le_one_right he.le hr1).trans he1) r hs
  rw [div_sub' (pow_pos hr 2).ne', abs_div, abs_of_pos (pow_pos hr 2),
    div_le_iff₀ (pow_pos hr 2)]
  refine (abs_sub_le _ (1-(1+r)*Real.exp (-r)) _).trans ?_
  rw [mul_comm (r^2) (1/2)]
  refine (add_le_add h (small_poisson r hr hr1)).trans ?_
  have h1 := mul_le_mul_of_nonneg_right hr1 (show 0 ≤ η*r^2 by positivity)
  have h2 := mul_le_mul_of_nonneg_right hre (sq_nonneg r)
  linarith only [h1,h2]

lemma diffuse_singleton (i : Fin L) :
    |massOf (prodBern p) (atLeast (univ.erase i) 1) / r - 1| ≤ 3*η := by
  have hr1 := hre.trans he1
  have h := one_site_error p (η*r) hp ((mul_le_of_le_one_right he.le hr1).trans he1) r hs i
  rw [div_sub' hr.ne', mul_one, abs_div, abs_of_pos hr, div_le_iff₀ hr]
  refine (abs_sub_le _ (1-Real.exp (-r)) _).trans ?_
  refine (add_le_add h (small_singleton r hr hr1)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hr1 (mul_pos he hr).le,
    mul_le_mul_of_nonneg_right hre hr.le]

end Counts
open Counts

/-- The estimates are uniform over the number of sites. Both small parameters
are controlled at once, so no exchange of successive limits is needed. -/
theorem thm3_5_diffuse_limit_proved (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ (n : ℕ) (p : Fin n → ℝ), (∀ l, 0 < p l) → ∑ l, p l ≤ η →
      (∀ l, p l ≤ η * ∑ m, p m) → ∀ i j : Fin n, i ≠ j →
        |condCov (prodBern p) (atLeast Finset.univ 2) i j * (∑ m, p m) ^ 2 / (p i * p j) + 2| ≤
          ε := by
  obtain ⟨δ,hδ,hclose⟩ := quotient_close (1/2) 1 1 ε (by norm_num) hε
  let η := min 1 (δ/6)
  have he : 0 < η := lt_min zero_lt_one (by positivity)
  have he1 : η ≤ 1 := min_le_left _ _
  have hd : η ≤ δ/6 := min_le_right _ _
  refine ⟨η, he, ?_⟩
  intro n p hp hre hs i j hij
  let r := ∑ l, p l
  have hr : 0 < r := sum_pos (fun l _ => hp l) ⟨i, mem_univ _⟩
  have hb (k) : 0 < p k ∧ p k ≤ η*r := ⟨hp k, hs k⟩
  have ha := diffuse_mass p η r he he1 hr hre rfl hb
  have hsite (k) := diffuse_singleton p η r he he1 hr hre rfl hb k
  have h5 : 5*η < δ := by linarith
  have h3 : 3*η < δ := by linarith
  obtain ⟨hm, h⟩ := hclose _ _ _ (ha.trans_lt h5) ((hsite i).trans_lt h3) ((hsite j).trans_lt h3)
  rw [scaled_cov p i j hij (hp i) (hp j) r hr hm]
  rw [show quotient (1/2) 1 1 = -2 by norm_num [quotient], sub_neg_eq_add] at h
  exact h

end RnaCone
