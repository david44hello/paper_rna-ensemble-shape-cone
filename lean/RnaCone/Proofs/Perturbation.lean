-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RnaCone.Proofs.Coupling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

public section
namespace RnaCone
open Finset
variable {L : ℕ}

namespace Coupling

lemma event_error (πX πE : (Fin L → Bool) → ℝ) (q : Fin L → ℝ)
    (hX : ∀ x, 0 ≤ πX x) (hX1 : ∑ x, πX x = 1) (hE : ∀ e, 0 ≤ πE e) (hE1 : ∑ e, πE e = 1)
    (hq : ∀ l, 0 < q l ∧ q l ≤ 1) (T : Finset (Fin L)) (h : 0 < lawZeros πE T) :
    |preZeros πX πE q T / lawZeros πE T - lawZeros πX T| ≤ tvPre πX πE q / lawZeros πE T := by
  let p := fun xe : (Fin L → Bool) × (Fin L → Bool) => πX xe.1 * πE xe.2
  have hp : ∑ xe, p xe = 1 := prod_mass πX πE hX1 hE1
  have hn : ∑ xe, preLaw πX πE q xe = 1 :=
    (tilt_bounds p (fun xe => psiCoupling q xe.1 xe.2)
      (fun xe => mul_nonneg (hX _) (hE _)) hp (fun xe => psi_lower q hq xe.1 xe.2)).1
  rw [div_sub' h.ne', abs_div, abs_of_pos h]
  refine div_le_div_of_nonneg_right ?_ h.le
  rw [mul_comm (lawZeros πE T), ← event_product]
  exact event_distance p (preLaw πX πE q) (hp.trans hn.symm)
    (fun xe => ∀ l ∈ T, xe.1 l = false ∧ xe.2 l = false)

lemma clip {x y e : ℝ} (hy : 0 ≤ y ∧ y ≤ 1) (he : |x-y| ≤ e) :
    |max 0 (min 1 x) - y| ≤ e ∧ |max 0 (min 1 x)| ≤ 1 := by
  rcases abs_le.mp he with ⟨h1, h2⟩
  rcases hy with ⟨h3, h4⟩
  constructor <;> rw [abs_le] <;> rw [max_def, min_def] <;> split_ifs <;>
    constructor <;> linarith

lemma product_error {x y a b e f : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (he : |x-a| ≤ e) (hf : |y-b| ≤ f) :
    |x*y - a*b| ≤ e + f + e*f ∧ |max 0 (min 1 x) * max 0 (min 1 y) - a*b| ≤ e + f := by
  have ha' : |a| ≤ 1 := by rw [abs_of_nonneg ha.1]; exact ha.2
  have hb' : |b| ≤ 1 := by rw [abs_of_nonneg hb.1]; exact hb.2
  have he' := (abs_nonneg _).trans he
  have hf' := (abs_nonneg _).trans hf
  constructor
  · rw [show x*y-a*b = (x-a)*b + (y-b)*a + (x-a)*(y-b) by ring]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_mul]
      exact (mul_le_mul he hb' (abs_nonneg _) he').trans_eq (mul_one _)
    · rw [abs_mul]
      exact (mul_le_mul hf ha' (abs_nonneg _) hf').trans_eq (mul_one _)
    · rw [abs_mul]
      exact mul_le_mul he hf (abs_nonneg _) he'
  · let u := max 0 (min 1 x)
    let v := max 0 (min 1 y)
    rw [show u*v - a*b = (u-a)*v + (v-b)*a by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_mul (clip ha he).1 (clip hb hf).2 (abs_nonneg _) he').trans_eq (mul_one _)
    · rw [abs_mul]
      exact (mul_le_mul (clip hb hf).1 ha' (abs_nonneg _) hf').trans_eq (mul_one _)

lemma covariance_error {z c u v a b r s t e : ℝ}
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) (he : 0 ≤ e)
    (hr : 0 < r) (hs : r ≤ s) (ht : r ≤ t)
    (hz : |z-c| ≤ e / r) (hu : |u-a| ≤ e / s) (hv : |v-b| ≤ e / t) :
    |(z-u*v) - (c-a*b)| ≤ e * (1/r + 1/s + 1/t) + e^2 / (s*t) ∧
    e * (1/r + 1/s + 1/t) + e^2 / (s*t) ≤ 3*e/r + e^2 / (s*t) ∧
    |(z-max 0 (min 1 u)*max 0 (min 1 v)) - (c-a*b)| ≤ e * (1/r + 1/s + 1/t) ∧
    e * (1/r + 1/s + 1/t) ≤ 3*e/r := by
  have h : e * (1/r + 1/s + 1/t) ≤ 3*e/r := by
    have h1 := div_le_div_of_nonneg_left he hr hs
    have h2 := div_le_div_of_nonneg_left he hr ht
    rw [show e * (1/r + 1/s + 1/t) = e/r + e/s + e/t by ring,
      show 3*e/r = e/r + e/r + e/r by ring]
    linarith
  obtain ⟨huv, hc⟩ := product_error ha hb hu hv
  refine ⟨?_, add_le_add_left h _, ?_, h⟩
  · rw [show (z-u*v) - (c-a*b) = (z-c)-(u*v-a*b) by ring]
    refine (abs_sub _ _).trans ((add_le_add hz huv).trans_eq ?_)
    rw [div_mul_div_comm, sq]
    ring
  · rw [show (z-max 0 (min 1 u)*max 0 (min 1 v)) - (c-a*b) =
        (z-c)-(max 0 (min 1 u)*max 0 (min 1 v)-a*b) by ring]
    exact (abs_sub _ _).trans ((add_le_add hz hc).trans_eq (by ring))

end Coupling
open Coupling

theorem thm3_4_cov_perturbation_proved (πX πE : (Fin L → Bool) → ℝ) (q : Fin L → ℝ)
    (hX : ∀ x, 0 ≤ πX x) (hX1 : ∑ x, πX x = 1) (hE : ∀ e, 0 ≤ πE e) (hE1 : ∑ e, πE e = 1)
    (hq : ∀ l, 0 < q l ∧ q l ≤ 1) (i j : Fin L) (hij : i ≠ j) (h00 : 0 < lawZeros πE {i, j}) :
    |(preZeros πX πE q {i, j} / lawZeros πE {i, j} -
          preZeros πX πE q {i} / lawZeros πE {i} * (preZeros πX πE q {j} / lawZeros πE {j})) -
        (lawZeros πX {i, j} - lawZeros πX {i} * lawZeros πX {j})| ≤
      tvPre πX πE q * (1 / lawZeros πE {i, j} + 1 / lawZeros πE {i} + 1 / lawZeros πE {j}) +
        tvPre πX πE q ^ 2 / (lawZeros πE {i} * lawZeros πE {j}) ∧
    tvPre πX πE q * (1 / lawZeros πE {i, j} + 1 / lawZeros πE {i} + 1 / lawZeros πE {j}) +
        tvPre πX πE q ^ 2 / (lawZeros πE {i} * lawZeros πE {j}) ≤
      3 * tvPre πX πE q / lawZeros πE {i, j} +
        tvPre πX πE q ^ 2 / (lawZeros πE {i} * lawZeros πE {j}) ∧
    |(preZeros πX πE q {i, j} / lawZeros πE {i, j} -
          max 0 (min 1 (preZeros πX πE q {i} / lawZeros πE {i})) *
            max 0 (min 1 (preZeros πX πE q {j} / lawZeros πE {j}))) -
        (lawZeros πX {i, j} - lawZeros πX {i} * lawZeros πX {j})| ≤
      tvPre πX πE q * (1 / lawZeros πE {i, j} + 1 / lawZeros πE {i} + 1 / lawZeros πE {j}) ∧
    tvPre πX πE q * (1 / lawZeros πE {i, j} + 1 / lawZeros πE {i} + 1 / lawZeros πE {j}) ≤
      3 * tvPre πX πE q / lawZeros πE {i, j} := by
  have hi : lawZeros πE {i,j} ≤ lawZeros πE {i} :=
    zeros_anti πE hE (by simp)
  have hj : lawZeros πE {i,j} ≤ lawZeros πE {j} :=
    zeros_anti πE hE (singleton_subset_iff.mpr (by rw [mem_insert, or_iff_right hij.symm]; simp))
  have htv : 0 ≤ tvPre πX πE q := sum_nonneg fun _ _ => le_max_left _ _
  have h := event_error πX πE q hX hX1 hE hE1 hq
  exact covariance_error (zeros_range πX hX hX1 {i}) (zeros_range πX hX hX1 {j})
    htv h00 hi hj (h {i,j} h00) (h {i} (h00.trans_le hi)) (h {j} (h00.trans_le hj))

end RnaCone
