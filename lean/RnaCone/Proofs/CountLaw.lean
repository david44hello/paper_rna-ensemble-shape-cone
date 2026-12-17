-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RnaCone.Defs.Model
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace RnaCone.Truncation

variable {ι : Type*} [DecidableEq ι]

/-- Probability of exactly the hit set `u ⊆ s` on the remaining coordinates. -/
def mass (s : Finset ι) (p : ι → ℝ) (u : Finset ι) : ℝ :=
  (∏ i ∈ u, p i) * ∏ i ∈ s \ u, (1 - p i)

/-- Probability of at least `k` hits on the remaining coordinates. -/
def tail (s : Finset ι) (p : ι → ℝ) (k : ℕ) : ℝ :=
  ∑ u ∈ s.powerset with k ≤ u.card, mass s p u

def qZero (s : Finset ι) (p : ι → ℝ) : ℝ := ∏ i ∈ s, (1 - p i)

def qOne (s : Finset ι) (p : ι → ℝ) : ℝ :=
  ∑ i ∈ s, p i * ∏ j ∈ s.erase i, (1 - p j)

/-- Probability of at least two hits in all, summing the four focal cells. -/
def retained (s : Finset ι) (p : ι → ℝ) (a b : ℝ) : ℝ :=
  a * b * tail s p 0 + a * (1 - b) * tail s p 1 +
  (1 - a) * b * tail s p 1 + (1 - a) * (1 - b) * tail s p 2


variable {L : ℕ}

/-- Probability of seeing exactly U on T, with all other sites unrestricted. -/
lemma restricted_hits (r : Fin L → ℝ) (T U : Finset (Fin L)) (hu : U ⊆ T) :
    (∑ x : Fin L → Bool, if T.filter (fun l => x l = true) = U then prodBern r x else 0) =
      mass T r U := by
  let f (l : Fin L) (b : Bool) : ℝ :=
    if l ∈ T → (b = true ↔ l ∈ U) then (if b then r l else 1 - r l) else 0
  have hi (x : Fin L → Bool) :
      (if T.filter (fun l => x l = true) = U then prodBern r x else 0) = ∏ l, f l (x l) := by
    have he : T.filter (fun l => x l = true) = U ↔ ∀ l ∈ T, (x l = true ↔ l ∈ U) := by
      constructor
      · intro h l hl
        rw [← h, Finset.mem_filter, and_iff_right hl]
      · intro h
        ext l
        rw [Finset.mem_filter]
        exact ⟨fun ⟨hl, hx⟩ => (h l hl).mp hx, fun hl => ⟨hu hl, (h l (hu hl)).mpr hl⟩⟩
    split
    next h =>
      refine Finset.prod_congr rfl fun l _ => ?_
      dsimp only [f]
      rw [ite_eq_left (he.mp h l)]
    next h =>
      obtain ⟨l, hl⟩ := not_forall.mp (mt he.mpr h)
      exact (Finset.prod_eq_zero (Finset.mem_univ l) (show f l (x l) = 0 by simp [f, hl])).symm
  have hf (l : Fin L) : (∑ b, f l b) =
      (if l ∈ U then r l else 1) * (if l ∈ T \ U then 1 - r l else 1) := by
    by_cases h : l ∈ U
    · simp [f, h, hu h]
    · by_cases ht : l ∈ T <;> simp [f, h, ht]
  simp_rw [hi]
  rw [← Fintype.prod_sum f]
  simp only [hf, Finset.prod_mul_distrib, Fintype.prod_ite_mem, mass]

lemma mass_tail (r : Fin L → ℝ) (T : Finset (Fin L)) (k : ℕ) :
    massOf (prodBern r) (atLeast T k) = tail T r k := by
  let g := fun x : Fin L → Bool => T.filter fun l => x l = true
  have hg : ∀ x ∈ atLeast T k, g x ∈ T.powerset.filter (fun u => k ≤ u.card) := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
      (Finset.mem_filter.mp hx).2⟩
  rw [massOf, ← Finset.sum_fiberwise_of_maps_to (g := g) hg]
  apply Finset.sum_congr rfl
  intro U hU
  obtain ⟨hu, hk⟩ := Finset.mem_filter.mp hU
  rw [← restricted_hits r T U (Finset.mem_powerset.mp hu)]
  have hfilter : (atLeast T k).filter (fun x => g x = U) =
      Finset.univ.filter (fun x => g x = U) := by
    ext x
    simp only [atLeast, Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_iff_right_of_imp fun h => (show k ≤ (g x).card by rw [h]; exact hk)
  rw [hfilter, Finset.sum_filter]

lemma qOne_insert (r : Fin L → ℝ) (T : Finset (Fin L)) (i : Fin L) (hi : i ∉ T) :
    qOne (insert i T) r = r i * qZero T r + (1 - r i) * qOne T r := by
  unfold qOne qZero
  rw [Finset.sum_insert hi, Finset.erase_insert hi, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hji : j ≠ i := fun h => hi (h ▸ hj)
  rw [Finset.erase_insert_of_ne hji.symm, Finset.prod_insert (fun h => hi (Finset.mem_erase.mp h).2)]
  ring

end RnaCone.Truncation

namespace RnaCone.Truncation

variable {ι : Type*} [DecidableEq ι] (s : Finset ι) (p : ι → ℝ)

lemma tail_zero : tail s p 0 = 1 := by
  unfold tail mass
  simp only [Nat.zero_le, Finset.filter_true]
  rw [← Finset.prod_add p (fun i => 1 - p i) s]
  simp

lemma tail_split (k : ℕ) :
    tail s p k = (∑ u ∈ s.powersetCard k, mass s p u) + tail s p (k + 1) := by
  have card : s.powersetCard k = s.powerset.filter (fun u => u.card = k) := by
    ext u
    simp [Finset.mem_powersetCard]
  rw [card, tail, tail, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rcases lt_trichotomy u.card k with h | h | h
  · simp [h.ne, h.not_ge, show ¬ k + 1 ≤ u.card by omega]
  · simp [h]
  · simp [h.ne', h.le, show k + 1 ≤ u.card from h]

lemma tail_one : tail s p 1 = 1 - qZero s p := by
  have h := tail_split s p 0
  rw [tail_zero] at h
  simpa [mass, qZero] using (eq_sub_of_add_eq' h.symm)

lemma tail_two : tail s p 2 = 1 - qZero s p - qOne s p := by
  have h := tail_split s p 1
  rw [tail_one, Finset.powersetCard_one, Finset.sum_map] at h
  simpa [mass, qOne, Finset.sdiff_singleton_eq_erase] using (eq_sub_of_add_eq' h.symm)

lemma tail_nonneg (hp : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1) (k : ℕ) :
    0 ≤ tail s p k := by
  apply Finset.sum_nonneg
  intro u hu
  have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hu).1
  exact mul_nonneg (Finset.prod_nonneg fun i hi => (hp i (hsub hi)).1)
    (Finset.prod_nonneg fun i hi => sub_nonneg.mpr (hp i (Finset.mem_sdiff.mp hi).1).2)

lemma retained_pos {a b : ℝ} (ha : 0 < a ∧ a ≤ 1) (hb : 0 < b ∧ b ≤ 1)
    (hp : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1) :
    0 < retained s p a b := by
  rw [retained, tail_zero, mul_one]
  have h1 := tail_nonneg s p hp 1
  have h2 := tail_nonneg s p hp 2
  have ha' := sub_nonneg.mpr ha.2
  have hb' := sub_nonneg.mpr hb.2
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos ha.1 hb.1)
      (mul_nonneg (mul_nonneg ha.1.le hb') h1))
      (mul_nonneg (mul_nonneg ha' hb.1.le) h1))
    (mul_nonneg (mul_nonneg ha' hb') h2)

lemma union_bound (hp : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1) :
    1 - qZero s p ≤ ∑ i ∈ s, p i := by
  unfold qZero
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    have ht : ∀ j ∈ t, 0 ≤ p j ∧ p j ≤ 1 :=
      fun j hj => hp j (Finset.mem_insert_of_mem hj)
    obtain ⟨hi0, hi1⟩ := hp i (Finset.mem_insert_self _ _)
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    nlinarith only [mul_le_mul_of_nonneg_left (ih ht) (sub_nonneg.mpr hi1),
      mul_nonneg hi0 (Finset.sum_nonneg fun j hj => (ht j hj).1)]

/-- Strictness comes from deleting one factor strictly between zero and one. -/
lemma bracket_neg (hs : s.Nonempty) (hp : ∀ i ∈ s, 0 < p i ∧ p i < 1) :
    qZero s p * (1 - qZero s p) < qOne s p := by
  have hq : 0 < qZero s p := Finset.prod_pos fun i hi => sub_pos.mpr (hp i hi).2
  have h := union_bound s p fun i hi => ⟨(hp i hi).1.le, (hp i hi).2.le⟩
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left h hq.le) ?_
  rw [Finset.mul_sum, qOne]
  refine Finset.sum_lt_sum_of_nonempty hs fun i hi => ?_
  rw [mul_comm (qZero s p)]
  apply mul_lt_mul_of_pos_left _ (hp i hi).1
  unfold qZero
  rw [← s.prod_erase_mul (fun j => 1 - p j) hi]
  exact mul_lt_of_lt_one_right
    (Finset.prod_pos fun j hj => sub_pos.mpr (hp j (Finset.mem_erase.mp hj).2).2)
    (sub_lt_self _ (hp i hi).1)

theorem cut_bracket (a b : ℝ) :
    retained s p a b - (1 - (1 - b) * qZero s p) * (1 - (1 - a) * qZero s p) =
      (1 - a) * (1 - b) * (qZero s p * (1 - qZero s p) - qOne s p) := by
  rw [retained, tail_zero, tail_one, tail_two]
  ring

end RnaCone.Truncation
