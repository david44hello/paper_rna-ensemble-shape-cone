-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RnaCone.Defs.Extra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

public section
namespace RnaCone
open Finset
variable {L : ℕ}

namespace Coupling
variable {α : Type*} [Fintype α]

/-- Tilt a finite probability vector by factors bounded below by one. -/
lemma tilt_bounds (p f : α → ℝ) (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    (hf : ∀ a, 1 ≤ f a) :
    (∑ a, p a * f a / (∑ b, p b * f b)) = 1 ∧
    (∑ a, max 0 (p a - p a * f a / (∑ b, p b * f b))) ≤ 1 - 1 / (∑ b, p b * f b) ∧
    1 - 1 / (∑ b, p b * f b) ≤ ∑ a, p a * (f a - 1) := by
  let z := ∑ a, p a * f a
  have hz : 1 ≤ z :=
    hp1.symm.le.trans (sum_le_sum fun a _ => le_mul_of_one_le_right (hp a) (hf a))
  have hz' := lt_of_lt_of_le zero_lt_one hz
  refine ⟨?_, ?_, ?_⟩
  · rw [← Finset.sum_div]
    exact div_self hz'.ne'
  · calc
      _ ≤ ∑ a, (p a - p a / z) := by
        refine sum_le_sum fun a _ => max_le (sub_nonneg.mpr (div_le_self (hp a) hz)) ?_
        exact sub_le_sub_left (div_le_div_of_nonneg_right
          (le_mul_of_one_le_right (hp a) (hf a)) hz'.le) _
      _ = _ := by rw [sum_sub_distrib, ← Finset.sum_div, hp1]
  · simp_rw [mul_sub, mul_one]
    rw [sum_sub_distrib, hp1]
    change 1 - 1 / z ≤ z - 1
    field_simp
    nlinarith [sq_nonneg (z-1)]

lemma psi_lower (q : Fin L → ℝ) (hq : ∀ l, 0 < q l ∧ q l ≤ 1)
    (x e : Fin L → Bool) : 1 ≤ psiCoupling q x e := by
  apply Finset.one_le_prod₀
  intro i _
  split
  · exact (one_le_inv₀ (hq i).1).mpr (hq i).2
  · exact le_rfl

lemma psi_product (q : Fin L → ℝ) (hq : ∀ l, 0 < q l ∧ q l ≤ 1)
    (x e : Fin L → Bool) :
    psiCoupling q x e = ∏ l, (1 + (1 - q l) / q l * ind (x l) * ind (e l)) := by
  apply Finset.prod_congr rfl
  intro i _
  have h := (hq i).1
  cases x i <;> cases e i <;> simp [ind]
  field_simp
  ring

lemma prod_mass (πX πE : (Fin L → Bool) → ℝ) (hX1 : ∑ x, πX x = 1) (hE1 : ∑ e, πE e = 1) :
    (∑ xe : (Fin L → Bool) × (Fin L → Bool), πX xe.1 * πE xe.2) = 1 := by
  simp [Fintype.sum_prod_type, ← Finset.mul_sum, hX1, hE1]

lemma event_distance (p r : α → ℝ) (hm : ∑ a, p a = ∑ a, r a)
    (A : α → Prop) [DecidablePred A] :
    |(∑ a, if A a then r a else 0) - ∑ a, if A a then p a else 0| ≤
      ∑ a, max 0 (p a - r a) := by
  have hz : ∑ a, (p a - r a) = 0 := by rw [sum_sub_distrib, hm, sub_self]
  rw [← sum_sub_distrib, abs_le, neg_le]
  constructor
  · rw [← sum_neg_distrib]
    refine sum_le_sum fun a _ => ?_
    by_cases h : A a <;> simp [h]
  · have h : (∑ a, ((if A a then r a else 0) - if A a then p a else 0)) +
        (∑ a, (p a - r a)) ≤ ∑ a, max 0 (p a - r a) := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun a _ => ?_
      by_cases ha : A a <;> simp [ha]
    rwa [hz, add_zero] at h

lemma event_product (πX πE : (Fin L → Bool) → ℝ) (T : Finset (Fin L)) :
    (∑ xe : (Fin L → Bool) × (Fin L → Bool),
      if ∀ l ∈ T, xe.1 l = false ∧ xe.2 l = false then πX xe.1 * πE xe.2 else 0) =
      lawZeros πX T * lawZeros πE T := by
  rw [Fintype.sum_prod_type, lawZeros, lawZeros, Finset.sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun e _ => ?_
  simp only [forall_and, ite_and]
  split_ifs <;> simp

lemma zeros_range (π : (Fin L → Bool) → ℝ) (h : ∀ x, 0 ≤ π x)
    (h1 : ∑ x, π x = 1) (S : Finset (Fin L)) : 0 ≤ lawZeros π S ∧ lawZeros π S ≤ 1 := by
  constructor
  · exact sum_nonneg fun x _ => by split <;> simp [h]
  · refine le_trans (b := ∑ x, π x) (sum_le_sum fun x _ => ?_) h1.le
    split <;> simp [h]

lemma zeros_anti (π : (Fin L → Bool) → ℝ) (h : ∀ x, 0 ≤ π x)
    {S T : Finset (Fin L)} (hst : S ⊆ T) : lawZeros π T ≤ lawZeros π S := by
  refine sum_le_sum fun x _ => ?_
  split
  next ht => rw [ite_eq_left (fun l hl => ht l (hst hl))]
  next => split <;> simp [h]

end Coupling
open Coupling

theorem thm3_4_tv_bound_proved (πX πE : (Fin L → Bool) → ℝ) (q : Fin L → ℝ)
    (hX : ∀ x, 0 ≤ πX x) (hX1 : ∑ x, πX x = 1) (hE : ∀ e, 0 ≤ πE e) (hE1 : ∑ e, πE e = 1)
    (hq : ∀ l, 0 < q l ∧ q l ≤ 1) :
    tvPre πX πE q ≤ 1 - 1 / (∑ xe : (Fin L → Bool) × (Fin L → Bool),
        πX xe.1 * πE xe.2 * psiCoupling q xe.1 xe.2) ∧
      1 - 1 / (∑ xe : (Fin L → Bool) × (Fin L → Bool),
          πX xe.1 * πE xe.2 * psiCoupling q xe.1 xe.2) ≤
        ∑ xe : (Fin L → Bool) × (Fin L → Bool), πX xe.1 * πE xe.2 *
          ((∏ l, (1 + (1 - q l) / q l * ind (xe.1 l) * ind (xe.2 l))) - 1) := by
  have h := tilt_bounds (fun xe : (Fin L → Bool) × (Fin L → Bool) => πX xe.1 * πE xe.2)
    (fun xe => psiCoupling q xe.1 xe.2) (fun xe => mul_nonneg (hX xe.1) (hE xe.2))
    (prod_mass πX πE hX1 hE1) (fun xe => psi_lower q hq xe.1 xe.2)
  refine ⟨h.2.1, h.2.2.trans ?_⟩
  exact le_of_eq (sum_congr rfl fun xe _ => by rw [psi_product q hq])

end RnaCone
