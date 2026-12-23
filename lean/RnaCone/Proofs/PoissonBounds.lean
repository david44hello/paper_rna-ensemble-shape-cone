-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RnaCone.Proofs.ReadTruncation
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Uniform error bounds for the product law. They keep the dependence on
both the largest individual probability and the total mass explicit. -/

public section
namespace RnaCone.Counts
open Finset Truncation
variable {L : ℕ} (p : Fin L → ℝ) (η : ℝ)
variable (hp : ∀ i, 0 < p i ∧ p i ≤ η) (hη : η ≤ 1)

include hp hη

lemma qZero_bounds (S : Finset (Fin L)) : 0 ≤ qZero S p ∧ qZero S p ≤ 1 := by
  have hl (i : Fin L) (_ : i ∈ S) : 0 ≤ 1 - p i := sub_nonneg.mpr ((hp i).2.trans hη)
  exact ⟨prod_nonneg hl, prod_le_one₀ hl (fun i _ => sub_le_self _ (hp i).1.le)⟩

lemma qZero_delta (i : Fin L) :
    |qZero (univ.erase i) p - qZero univ p| ≤ η := by
  have h := qZero_bounds p η hp hη (univ.erase i)
  rw [qZero_erase p _ i (mem_univ i), show ∀ a b : ℝ, b - (1-a)*b = a*b by intros; ring]
  rw [abs_of_nonneg (mul_nonneg (hp i).1.le h.1)]
  exact (mul_le_of_le_one_right (hp i).1.le h.2).trans (hp i).2

/-- Replacing each factor by its exponential costs at most the sum of squares. -/
lemma qZero_error (S : Finset (Fin L)) :
    |qZero S p - Real.exp (-(∑ i ∈ S, p i))| ≤ η * (∑ i ∈ S, p i) := by
  induction S using Finset.induction_on with
  | empty => simp [qZero]
  | @insert i S hi ih =>
    have hx := (hp i).1
    have hx1 := (hp i).2.trans hη
    have hq := qZero_bounds p η hp hη S
    have he : |(1-p i) - Real.exp (-p i)| ≤ η * p i := by
      have h := Real.abs_exp_sub_one_sub_id_le (x := -p i) (by rwa [abs_neg, abs_of_pos hx])
      rw [abs_sub_comm, show Real.exp (-p i) - (1 - p i) = Real.exp (-p i) - 1 - -p i by ring]
      rw [neg_sq, sq] at h
      exact h.trans (mul_le_mul_of_nonneg_right (hp i).2 hx.le)
    have hu : |Real.exp (-p i)| ≤ 1 := by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx.le)
    rw [show qZero (insert i S) p = (1-p i) * qZero S p by
      rw [qZero, prod_insert hi]; rfl, sum_insert hi, neg_add, Real.exp_add, mul_add]
    rw [show (1-p i) * qZero S p - Real.exp (-p i) * Real.exp (-(∑ j ∈ S, p j)) =
      ((1-p i) - Real.exp (-p i)) * qZero S p + Real.exp (-p i) *
        (qZero S p - Real.exp (-(∑ j ∈ S, p j))) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg hq.1]
      exact (mul_le_of_le_one_right (abs_nonneg _) hq.2).trans he
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans ih

lemma qOne_error :
    |qOne univ p - (∑ i, p i) * qZero univ p| ≤ η * (∑ i, p i) := by
  rw [qOne, sum_mul, ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_pos (hp i).1, mul_comm η]
  exact mul_le_mul_of_nonneg_left (qZero_delta p η hp hη i) (hp i).1.le

lemma mass_error (lam : ℝ) (hs : ∑ i, p i = lam) :
    |massOf (prodBern p) (atLeast univ 2) - (1 - (1+lam) * Real.exp (-lam))| ≤
      (2+lam) * η * lam := by
  have hl : 0 ≤ lam := hs ▸ sum_nonneg fun i _ => (hp i).1.le
  have h0 := qZero_error p η hp hη univ
  have h1 := qOne_error p η hp hη
  rw [hs] at h0 h1
  rw [mass_tail, tail_two]
  obtain ⟨ha,hb⟩ := abs_le.mp h0
  obtain ⟨hc,hd⟩ := abs_le.mp h1
  have hpos : 0 ≤ 1 + lam := by positivity
  rw [abs_le]
  constructor <;> linarith only [hc,hd,mul_le_mul_of_nonneg_left ha hpos,
    mul_le_mul_of_nonneg_left hb hpos]

lemma one_site_error (lam : ℝ) (hs : ∑ i, p i = lam) (i : Fin L) :
    |massOf (prodBern p) (atLeast (univ.erase i) 1) - (1 - Real.exp (-lam))| ≤
      η * (1 + lam) := by
  have h0 := qZero_error p η hp hη univ
  rw [hs] at h0
  rw [mass_tail, tail_one, sub_sub_sub_cancel_left, abs_sub_comm, mul_add, mul_one]
  exact (abs_sub_le _ (qZero univ p) _).trans (add_le_add (qZero_delta p η hp hη i) h0)

end RnaCone.Counts
