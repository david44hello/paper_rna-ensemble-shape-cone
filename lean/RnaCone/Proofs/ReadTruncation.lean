-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RnaCone.Proofs.ProductMoments
public import RnaCone.Proofs.CountLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section
namespace RnaCone
open Finset Truncation ReadMoments
variable {L : ℕ}

lemma hits_erase_one (x : Fin L → Bool) (S : Finset (Fin L)) (i : Fin L) (hi : i ∈ S) :
    hits x S = hits x (S.erase i) + (if x i then 1 else 0) := by
  have h : hits x (insert i (S.erase i)) =
      hits x (S.erase i) + (if x i then 1 else 0) := by
    have hnot : i ∉ S.erase i := notMem_erase _ _
    generalize S.erase i = T at hnot ⊢
    cases hx : x i <;> simp [hits, Finset.filter_insert, hx, hnot]
  rwa [Finset.insert_erase hi] at h

lemma hits_split (x : Fin L → Bool) (i j : Fin L) (hij : i ≠ j) :
    hits x univ = hits x ((univ.erase i).erase j) + hits x {i,j} := by
  rw [hits_erase_one x univ i (mem_univ _),
    hits_erase_one x _ j (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)]
  have h : hits x {i,j} = (if x j then 1 else 0) + (if x i then 1 else 0) := by
    cases hi : x i <;> cases hj : x j <;> simp [hits, filter_insert, filter_singleton, hi, hj, hij]
  rw [h, add_assoc]

lemma retained_joint (p : Fin L → ℝ) (i j : Fin L) (hij : i ≠ j) :
    (∑ x ∈ atLeast univ 2, ind (x i) * ind (x j) * prodBern p x) = p i * p j := by
  have h : (∑ x, ind (x i) * ind (x j) * prodBern p x) = p i * p j := by
    simpa [hij] using prodBern_moment p {i,j}
  refine Eq.trans (sum_subset (subset_univ _) ?_) h
  intro x _ hn
  by_cases hi : x i = true
  · by_cases hj : x j = true
    · exfalso
      apply hn
      simp [atLeast, hits_split x i j hij, show hits x {i,j} = 2 by
        simp [hits, filter_insert, filter_singleton, hi, hj, hij]]
    · simp [ind, hj]
  · simp [ind, hi]

lemma retained_single (p : Fin L → ℝ) (i : Fin L) :
    (∑ x ∈ atLeast univ 2, ind (x i) * prodBern p x) =
      p i * massOf (prodBern p) (atLeast (univ.erase i) 1) := by
  have h : (∑ x, ind (x i) * prodBern p x) = p i := by
    simpa using prodBern_moment p {i}
  have hsub : (∑ x ∈ atLeast univ 2, ind (x i) * prodBern p x) =
      (∑ x, ind (x i) * prodBern p x) - mass univ p {i} := by
    rw [← restricted_hits p univ {i} (subset_univ _), ← sum_sub_distrib, atLeast, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    let S := univ.filter fun l => x l = true
    have hi : i ∈ S ↔ x i = true := by simp [S]
    have hh : hits x univ = S.card := rfl
    change (if 2 ≤ hits x univ then _ else _) = _ - (if S = {i} then _ else _)
    rw [hh]
    by_cases he : S = {i}
    · have hx := hi.mp (he.symm ▸ mem_singleton_self i)
      simp [he, hx, ind]
    · by_cases hc : 2 ≤ S.card
      · simp [hc, he]
      · have hx : x i ≠ true := by
          intro ha
          have his := hi.mpr ha
          have hpos := Finset.card_pos.mpr (show S.Nonempty from ⟨i, his⟩)
          obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (show S.card = 1 by omega)
          rw [hj, mem_singleton] at his
          exact he (his.symm ▸ hj)
        simp [ind, hx, he]
  rw [hsub, h, mass_tail, tail_one]
  simp [mass, qZero, sdiff_singleton_eq_erase, mul_sub]

theorem thm3_5_formula_proved (p : Fin L → ℝ) (i j : Fin L) (hij : i ≠ j)
    (hpos : 0 < massOf (prodBern p) (atLeast Finset.univ 2)) :
    condCov (prodBern p) (atLeast Finset.univ 2) i j =
      p i * p j / massOf (prodBern p) (atLeast Finset.univ 2) ^ 2 *
        (massOf (prodBern p) (atLeast Finset.univ 2) -
          massOf (prodBern p) (atLeast (Finset.univ.erase i) 1) *
            massOf (prodBern p) (atLeast (Finset.univ.erase j) 1)) := by
  rw [condCov, condE, condE, condE, retained_joint p i j hij, retained_single p i, retained_single p j]
  field_simp

lemma qZero_erase (p : Fin L → ℝ) (T : Finset (Fin L)) (i : Fin L) (hi : i ∈ T) :
    qZero T p = (1 - p i) * qZero (T.erase i) p :=
  (Finset.mul_prod_erase T (fun j => 1 - p j) hi).symm

lemma qOne_erase (p : Fin L → ℝ) (T : Finset (Fin L)) (i : Fin L) (hi : i ∈ T) :
    qOne T p = p i * qZero (T.erase i) p + (1 - p i) * qOne (T.erase i) p := by
  simpa only [Finset.insert_erase hi] using qOne_insert p (T.erase i) i (Finset.notMem_erase _ _)

lemma retained_mass (p : Fin L → ℝ) (i j : Fin L) (hij : i ≠ j) :
    massOf (prodBern p) (atLeast univ 2) = retained ((univ.erase i).erase j) p (p i) (p j) := by
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm, mem_univ _⟩
  rw [mass_tail, tail_two, qZero_erase p univ i (mem_univ _), qOne_erase p univ i (mem_univ _),
    qZero_erase p _ j hj, qOne_erase p _ j hj, retained, tail_zero, tail_one, tail_two]
  ring

theorem thm3_5_bracket_proved (p : Fin L → ℝ) (i j : Fin L) (hij : i ≠ j) :
    massOf (prodBern p) (atLeast Finset.univ 2) -
        massOf (prodBern p) (atLeast (Finset.univ.erase i) 1) *
          massOf (prodBern p) (atLeast (Finset.univ.erase j) 1) =
      (1 - p i) * (1 - p j) *
        ((∏ l ∈ (Finset.univ.erase i).erase j, (1 - p l)) *
            (1 - ∏ l ∈ (Finset.univ.erase i).erase j, (1 - p l)) -
          ∑ l ∈ (Finset.univ.erase i).erase j,
            p l * ∏ m ∈ ((Finset.univ.erase i).erase j).erase l, (1 - p m)) := by
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm, mem_univ _⟩
  have hi : i ∈ univ.erase j := mem_erase.mpr ⟨hij, mem_univ _⟩
  rw [retained_mass p i j hij, mass_tail, mass_tail, tail_one, tail_one,
    qZero_erase p _ j hj, qZero_erase p _ i hi, Finset.erase_right_comm (a := j) (b := i)]
  exact cut_bracket _ _ _ _


theorem thm3_5_strict_neg_proved (hL : 3 ≤ L) (p : Fin L → ℝ) (hp : ∀ l, 0 < p l ∧ p l < 1)
    (i j : Fin L) (hij : i ≠ j) :
    condCov (prodBern p) (atLeast Finset.univ 2) i j < 0 := by
  let T := (univ.erase i).erase j
  have ht : T.Nonempty := by
    rw [← Finset.card_pos, show T = (univ.erase i).erase j from rfl,
      card_erase_of_mem (mem_erase.mpr ⟨hij.symm, mem_univ j⟩), card_erase_of_mem (mem_univ i),
      card_univ, Fintype.card_fin]
    omega
  have hr : 0 < massOf (prodBern p) (atLeast univ 2) := by
    rw [retained_mass p i j hij]
    exact retained_pos T p ⟨(hp i).1, (hp i).2.le⟩ ⟨(hp j).1, (hp j).2.le⟩
      fun l _ => ⟨(hp l).1.le, (hp l).2.le⟩
  rw [thm3_5_formula_proved p i j hij hr, thm3_5_bracket_proved p i j hij]
  exact mul_neg_of_pos_of_neg (div_pos (mul_pos (hp i).1 (hp j).1) (pow_pos hr 2))
    (mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr (hp i).2) (sub_pos.mpr (hp j).2))
      (sub_neg.mpr (bracket_neg T p ht fun l _ => hp l)))

theorem thm3_5_two_sites_proved (p : Fin 2 → ℝ) (hp : ∀ l, 0 < p l ∧ p l ≤ 1) :
    condCov (prodBern p) (atLeast Finset.univ 2) 0 1 = 0 := by
  have hr : 0 < massOf (prodBern p) (atLeast univ 2) := by
    rw [retained_mass p 0 1 (by decide)]
    exact retained_pos _ p (hp 0) (hp 1) fun l _ => ⟨(hp l).1.le, (hp l).2⟩
  rw [thm3_5_formula_proved p 0 1 (by decide) hr, thm3_5_bracket_proved p 0 1 (by decide)]
  have h : ((univ : Finset (Fin 2)).erase 0).erase 1 = ∅ := by decide
  simp [h]

theorem thm3_5_observable_proved (i j : Fin L) (m₀ : ℕ) :
    atLeast ((Finset.univ.erase i).erase j) m₀ ⊆ atLeast Finset.univ m₀ := by
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _, ((mem_filter.mp hx).2).trans ?_⟩
  exact card_le_card (filter_subset_filter _ (subset_univ _))

theorem thm3_5_decomposition_proved (i j : Fin L) (hij : i ≠ j) :
    atLeast ((Finset.univ.erase i).erase j) 2 =
        atLeast Finset.univ 4 ∪
          (Finset.univ.filter fun x => hits x Finset.univ = 3 ∧ hits x {i, j} ≤ 1) ∪
          (Finset.univ.filter fun x => hits x Finset.univ = 2 ∧ x i = false ∧ x j = false) ∧
      Disjoint (atLeast Finset.univ 4)
        (Finset.univ.filter fun x => hits x Finset.univ = 3 ∧ hits x {i, j} ≤ 1) ∧
      Disjoint (atLeast Finset.univ 4 ∪
          (Finset.univ.filter fun x => hits x Finset.univ = 3 ∧ hits x {i, j} ≤ 1))
        (Finset.univ.filter fun x => hits x Finset.univ = 2 ∧ x i = false ∧ x j = false) := by
  constructor
  · ext x
    simp only [atLeast, mem_filter, mem_univ, true_and, mem_union, hits_split x i j hij]
    have h : hits x {i,j} = (if x j then 1 else 0) + (if x i then 1 else 0) := by
      cases hi : x i <;> cases hj : x j <;> simp [hits, filter_insert, filter_singleton, hi, hj, hij]
    rw [h]
    cases hi : x i <;> cases hj : x j <;> simp <;> omega
  · simp only [atLeast, disjoint_left, mem_filter, mem_univ, true_and, mem_union]
    constructor <;> intro x hx hy <;> omega

end RnaCone
