-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RnaCone.Defs
public import RnaCone.Proofs.Coupling
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 3.4(2)(b): the first-order form of the overlap bound (8)

The product `∏ (1 + a_l X_l E_l) - 1` is expanded over the sets of overlapping sites. The sets with one site give the printed sum, and the
rest needs at least two adducts on one molecule.
-/

public section

namespace RnaCone

variable {L : ℕ}

private lemma prod_ind (x : Fin L → Bool) (T : Finset (Fin L)) : ∏ l ∈ T, ind (x l) = if ∀ l ∈ T, x l = true then 1 else 0 := by
  split_ifs with h
  · exact Finset.prod_eq_one fun l hl => by simp [ind, h l hl]
  · push Not at h
    obtain ⟨l, hl, hx⟩ := h
    exact Finset.prod_eq_zero hl (by simp [ind, hx])

private lemma lawOnes_eq (π : (Fin L → Bool) → ℝ) (T : Finset (Fin L)) : lawOnes π T = ∑ x, (∏ l ∈ T, ind (x l)) * π x :=
  Finset.sum_congr rfl fun x _ => by rw [prod_ind]; split_ifs <;> simp

private lemma lawOnes_nonneg (π : (Fin L → Bool) → ℝ) (h : ∀ x, 0 ≤ π x) (T : Finset (Fin L)) : 0 ≤ lawOnes π T :=
  Finset.sum_nonneg fun x _ => by split_ifs; exacts [h x, le_rfl]

private lemma hits_of_ones (x : Fin L → Bool) (T : Finset (Fin L)) (h : ∀ l ∈ T, x l = true) : T.card ≤ hits x Finset.univ :=
  Finset.card_le_card fun l hl => by simp [h l hl]

theorem thm3_4_first_order_proved (πX πE : (Fin L → Bool) → ℝ) (q : Fin L → ℝ) (hX : ∀ x, 0 ≤ πX x) (hX1 : ∑ x, πX x = 1)
    (hE : ∀ e, 0 ≤ πE e) (hE1 : ∑ e, πE e = 1) (hq : ∀ l, 0 < q l ∧ q l ≤ 1) :
    let B := ∑ xe : (Fin L → Bool) × (Fin L → Bool),
      πX xe.1 * πE xe.2 * ((∏ l, (1 + (1 - q l) / q l * ind (xe.1 l) * ind (xe.2 l))) - 1)
    B = (∑ l, (1 - q l) / q l * lawOnes πX {l} * lawOnes πE {l}) +
        ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin L) => 2 ≤ T.card),
          (∏ l ∈ T, (1 - q l) / q l) * lawOnes πX T * lawOnes πE T ∧
      (∑ l, (1 - q l) / q l * lawOnes πX {l} * lawOnes πE {l}) ≤ B ∧
      B - (∑ l, (1 - q l) / q l * lawOnes πX {l} * lawOnes πE {l}) ≤ (∏ l, (q l)⁻¹) * massOf πX (atLeast Finset.univ 2) := by
  classical
  intro B
  have ha (l) : 0 ≤ (1 - q l) / q l := div_nonneg (sub_nonneg.mpr (hq l).2) (hq l).1.le
  let F := fun T : Finset (Fin L) => (∏ l ∈ T, (1 - q l) / q l) * lawOnes πX T * lawOnes πE T
  have hF0 (T) : 0 ≤ F T :=
    mul_nonneg (mul_nonneg (Finset.prod_nonneg fun l _ => ha l) (lawOnes_nonneg πX hX T)) (lawOnes_nonneg πE hE T)
  -- the expansion over all sets of overlapping sites
  have hall : ∑ xe : (Fin L → Bool) × (Fin L → Bool), πX xe.1 * πE xe.2 *
      (∏ l, (1 + (1 - q l) / q l * ind (xe.1 l) * ind (xe.2 l))) = ∑ T : Finset (Fin L), F T := by
    simp_rw [Finset.prod_one_add, Finset.powerset_univ, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    simp only [F]
    rw [lawOnes_eq, lawOnes_eq, mul_assoc, Finset.sum_mul_sum, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    ring
  have hempty : F ∅ = 1 := by simp [F, lawOnes, hX1, hE1]
  have hB : B = ∑ T : Finset (Fin L), F T - 1 := by
    rw [← hall]
    simp only [B, mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [Fintype.sum_prod_type (fun xe : (Fin L → Bool) × (Fin L → Bool) => πX xe.1 * πE xe.2)]
    simp only [← Finset.mul_sum, hE1, mul_one, hX1]
  have hsplit : ∑ T : Finset (Fin L), F T = 1 + (∑ l, F {l}) + ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin L) => 2 ≤ T.card), F T := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun T : Finset (Fin L) => 2 ≤ T.card), add_comm]
    congr 1
    have e : (Finset.univ.filter fun T : Finset (Fin L) => ¬ 2 ≤ T.card) =
        insert ∅ (Finset.univ.image fun l : Fin L => ({l} : Finset (Fin L))) := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, Finset.mem_insert, Finset.mem_image]
      constructor
      · intro h
        rcases Nat.lt_succ_iff.mp h |>.lt_or_eq with h | h
        · exact Or.inl (Finset.card_eq_zero.mp (Nat.lt_one_iff.mp h))
        · obtain ⟨l, hl⟩ := Finset.card_eq_one.mp h
          exact Or.inr ⟨l, hl.symm⟩
      · rintro (rfl | ⟨l, rfl⟩) <;> simp
    rw [e, Finset.sum_insert (by simp), Finset.sum_image fun a _ b _ h => Finset.singleton_injective h, hempty]
  have hone (l) : F {l} = (1 - q l) / q l * lawOnes πX {l} * lawOnes πE {l} := by simp [F]
  simp only [hone] at hsplit
  have hEq : B = (∑ l, (1 - q l) / q l * lawOnes πX {l} * lawOnes πE {l}) +
      ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin L) => 2 ≤ T.card), F T := by rw [hB, hsplit]; ring
  refine ⟨hEq, ?_, ?_⟩
  · rw [hEq]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun T _ => hF0 T)
  · rw [hEq, add_sub_cancel_left]
    -- each set with two sites needs two adducts
    have hX2 (T : Finset (Fin L)) (hT : 2 ≤ T.card) : lawOnes πX T ≤ massOf πX (atLeast Finset.univ 2) := by
      rw [massOf, atLeast, Finset.sum_filter]
      refine Finset.sum_le_sum fun x _ => ?_
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact absurd (hT.trans (hits_of_ones x T h1)) h2
      · exact hX x
      · exact le_rfl
    have hEle (T : Finset (Fin L)) : lawOnes πE T ≤ 1 := by
      rw [← hE1]
      exact Finset.sum_le_sum fun x _ => by split_ifs; exacts [le_rfl, hE x]
    have hm : 0 ≤ massOf πX (atLeast Finset.univ 2) := Finset.sum_nonneg fun x _ => hX x
    have hprod : ∏ l, (q l)⁻¹ = ∑ T : Finset (Fin L), ∏ l ∈ T, (1 - q l) / q l := by
      rw [← Finset.powerset_univ, ← Finset.prod_one_add]
      exact Finset.prod_congr rfl fun l _ => by have := (hq l).1.ne'; field_simp; ring
    rw [hprod, Finset.sum_mul]
    refine (Finset.sum_le_sum fun T hT => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun T _ _ =>
      mul_nonneg (Finset.prod_nonneg fun l _ => ha l) hm)
    have h0 : 0 ≤ ∏ l ∈ T, (1 - q l) / q l := Finset.prod_nonneg fun l _ => ha l
    calc F T ≤ (∏ l ∈ T, (1 - q l) / q l) * lawOnes πX T * 1 :=
          mul_le_mul_of_nonneg_left (hEle T) (mul_nonneg h0 (lawOnes_nonneg πX hX T))
      _ ≤ _ := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left (hX2 T (Finset.mem_filter.mp hT).2) h0

end RnaCone
