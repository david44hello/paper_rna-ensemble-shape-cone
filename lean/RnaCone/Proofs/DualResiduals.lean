-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module


public import RnaCone.Proofs.WeakDuality
public import RnaCone.Proofs.StrictSeparation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Separate the affine residual image from the strict negative orthant,
keeping positive semidefiniteness and the nonnegative scalar in the domain. -/

@[expose] public section
noncomputable section
namespace RnaCone.Duality
open Finset

variable {L : ℕ}
variable (P : Pairs L) (Chat sig : Entries L) (u : Fin L → ℝ)

/-- Objective, entrywise positivity, diagonal caps, then the two box inequalities. -/
abbrev Index (P : Pairs L) :=
  Option ((Fin L × Fin L) ⊕ Fin L ⊕ (↥P ⊕ ↥P))

def residual (t : ℝ) (S : Mat L) : Index P → ℝ
  | none => t - tStar P Chat sig u
  | some (.inl ij) => -S ij.1 ij.2
  | some (.inr (.inl i)) => S i i - u i
  | some (.inr (.inr (.inl ij))) =>
      S ij.val.1 ij.val.2 - Chat ij.val.1 ij.val.2 - t * sig ij.val.1 ij.val.2
  | some (.inr (.inr (.inr ij))) =>
      Chat ij.val.1 ij.val.2 - S ij.val.1 ij.val.2 - t * sig ij.val.1 ij.val.2

def imageSet : Set (Index P → ℝ) :=
  {y | ∃ t : ℝ, 0 ≤ t ∧ ∃ S : Mat L, S.PosSemidef ∧ y = residual P Chat sig u t S}

lemma convex_imageSet : Convex ℝ (imageSet P Chat sig u) := by
  rintro _ ⟨t, ht, S, hS, rfl⟩ _ ⟨t', ht', S', hS', rfl⟩ a b ha hb hab
  refine ⟨a*t + b*t', add_nonneg (mul_nonneg ha ht) (mul_nonneg hb ht'),
    a • S + b • S', (hS.smul ha).add (hS'.smul hb), ?_⟩
  funext k
  cases k with
  | none =>
    simp only [Pi.add_apply, Pi.smul_apply, residual, smul_eq_mul]
    linarith only [congrArg (fun z => z * tStar P Chat sig u) hab]
  | some k =>
    rcases k with ij | i | ij | ij <;>
      simp only [Pi.add_apply, Pi.smul_apply, residual, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    · ring
    · linarith only [congrArg (fun z => z * u i) hab]
    · linarith only [congrArg (fun z => z * Chat ij.val.1 ij.val.2) hab]
    · linarith only [congrArg (fun z => z * Chat ij.val.1 ij.val.2) hab]

lemma no_improvement : ∀ x ∈ imageSet P Chat sig u, ¬ ∀ k, x k < 0 := by
  rintro _ ⟨t, ht, S, hS, rfl⟩ hn
  have hlt : t - tStar P Chat sig u < 0 := hn none
  apply (sub_neg.mp hlt).not_ge
  refine tStar_le_of_feasible P Chat sig u t ht S ⟨⟨hS, ?_⟩, ?_⟩ ?_
  · intro i j
    exact (neg_neg_iff_pos.mp (show -S i j < 0 from hn (some (.inl (i,j))))).le
  · intro i
    exact (sub_neg.mp (show S i i - u i < 0 from hn (some (.inr (.inl i))))).le
  · intro ij hij
    have h1 : S ij.1 ij.2 - Chat ij.1 ij.2 - t * sig ij.1 ij.2 < 0 :=
      hn (some (.inr (.inr (.inl ⟨ij,hij⟩))))
    have h2 : Chat ij.1 ij.2 - S ij.1 ij.2 - t * sig ij.1 ij.2 < 0 :=
      hn (some (.inr (.inr (.inr ⟨ij,hij⟩))))
    rw [abs_le]
    constructor <;> linarith

lemma small_slater (hu : ∀ i, 0 < u i) (T : Finset (Fin L)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ T, 2*ε < u i := by
  induction T using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert i T _ ih =>
    obtain ⟨ε, he, he'⟩ := ih
    refine ⟨min ε (u i / 3), lt_min he (by linarith [hu i]), ?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · linarith [min_le_right ε (u j / 3), hu j]
    · linarith [min_le_left ε (u i / 3), he' j hj]

lemma slater_residuals (hu : ∀ i, 0 < u i) (hsig : ∀ ij ∈ P, 0 < sig ij.1 ij.2) :
    ∃ y ∈ imageSet P Chat sig u, ∀ k, k ≠ none → y k < 0 := by
  obtain ⟨ε, he, hc⟩ := small_slater u hu univ
  let S : Mat L := slaterPoint ε
  obtain ⟨hS, hs, hd⟩ := thm3_2_slater_proved u ε he (fun i => hc i (mem_univ i))
  let err := fun ij : Fin L × Fin L => |S ij.1 ij.2 - Chat ij.1 ij.2| / sig ij.1 ij.2
  let t := (∑ ij ∈ P, err ij) + 1
  have hnon : ∀ ij ∈ P, 0 ≤ err ij :=
    fun ij hij => div_nonneg (abs_nonneg _) (hsig ij hij).le
  have ht : 0 ≤ t := add_nonneg (sum_nonneg hnon) zero_le_one
  have hb (ij : ↥P) :
      |S ij.val.1 ij.val.2 - Chat ij.val.1 ij.val.2| < t * sig ij.val.1 ij.val.2 := by
    apply (div_lt_iff₀ (hsig ij.val ij.property)).mp
    exact (single_le_sum hnon ij.property).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  refine ⟨residual P Chat sig u t S, ⟨t, ht, S, hS.posSemidef, rfl⟩, ?_⟩
  rintro (_ | k) hk
  · exact (hk rfl).elim
  rcases k with ij | i | ij | ij <;> simp only [residual]
  · exact neg_neg_of_pos (hs ij.1 ij.2)
  · exact sub_neg.mpr (hd i)
  · exact sub_neg.mpr (abs_lt.mp (hb ij)).2
  · linarith only [(abs_lt.mp (hb ij)).1]

lemma multiplier (hu : ∀ i, 0 < u i) (hsig : ∀ ij ∈ P, 0 < sig ij.1 ij.2) :
    ∃ w : Index P → ℝ, w none = 1 ∧ (∀ k, 0 ≤ w k) ∧
      ∀ t : ℝ, 0 ≤ t → ∀ S : Mat L, S.PosSemidef →
        0 ≤ ∑ k, w k * residual P Chat sig u t S k := by
  classical
  obtain ⟨w, ho, hw, h⟩ := separate_residuals (imageSet P Chat sig u) none
    (convex_imageSet P Chat sig u) (no_improvement P Chat sig u)
    (slater_residuals P Chat sig u hu hsig)
  exact ⟨w, ho, hw, fun t ht S hS => h _ ⟨t, ht, S, hS, rfl⟩⟩

end RnaCone.Duality
