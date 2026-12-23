-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module


public import RnaCone.Proofs.DualResiduals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The functional separating the residuals gives multipliers with the
paper's signs. Collect its constant, scalar and matrix coefficients. -/

@[expose] public section
noncomputable section
namespace RnaCone.Duality
open Finset
variable {L : ℕ} (P : Pairs L) (Chat sig : Entries L) (u : Fin L → ℝ)

def extendWeight (v : ↥P → ℝ) : Entries L :=
  fun i j => if h : (i,j) ∈ P then v ⟨(i,j),h⟩ else 0

lemma extendWeight_mem (v : ↥P → ℝ) (ij : Fin L × Fin L) (h : ij ∈ P) :
    extendWeight P v ij.1 ij.2 = v ⟨ij,h⟩ := by
  rcases ij with ⟨i,j⟩
  simp [extendWeight,h]

lemma extendWeight_sum (v : ↥P → ℝ) (g : Fin L × Fin L → ℝ) :
    (∑ ij : ↥P, v ij * g ij.val) = ∑ ij ∈ P, extendWeight P v ij.1 ij.2 * g ij := by
  rw [← Finset.sum_coe_sort P]
  exact sum_congr rfl fun ij _ => by rw [extendWeight_mem P v ij.val ij.property]

def lagrangian (A : Mat L) (lam : Fin L → ℝ) (wp wm : Entries L) (t : ℝ) (S : Mat L) : ℝ :=
  (t - tStar P Chat sig u) +
    (-test S A + ((∑ i, lam i * (S i i - u i)) +
    ((∑ ij ∈ P, wp ij.1 ij.2 * (S ij.1 ij.2 - Chat ij.1 ij.2 - t * sig ij.1 ij.2)) +
      ∑ ij ∈ P, wm ij.1 ij.2 * (Chat ij.1 ij.2 - S ij.1 ij.2 - t * sig ij.1 ij.2))))

lemma lagrangian_nonneg (hu : ∀ i, 0 < u i) (hsig : ∀ ij ∈ P, 0 < sig ij.1 ij.2) :
    ∃ (A : Mat L) (lam : Fin L → ℝ) (wp wm : Entries L),
      (∀ i j, 0 ≤ A i j) ∧ (∀ i, 0 ≤ lam i) ∧
      (∀ ij ∈ P, 0 ≤ wp ij.1 ij.2 ∧ 0 ≤ wm ij.1 ij.2) ∧
      ∀ t : ℝ, 0 ≤ t → ∀ S : Mat L, S.PosSemidef →
        0 ≤ lagrangian P Chat sig u A lam wp wm t S := by
  obtain ⟨w, ho, hw, h⟩ := multiplier P Chat sig u hu hsig
  let A : Mat L := Matrix.of fun i j => w (some (.inl (i,j)))
  let lam := fun i => w (some (.inr (.inl i)))
  let v := fun ij => w (some (.inr (.inr (.inl ij))))
  let z := fun ij => w (some (.inr (.inr (.inr ij))))
  refine ⟨A, lam, extendWeight P v, extendWeight P z, fun i j => hw _, fun i => hw _, ?_, ?_⟩
  · intro ij hij
    rw [extendWeight_mem P v ij hij, extendWeight_mem P z ij hij]
    exact ⟨hw _, hw _⟩
  · intro t ht S hS
    have hh := h t ht S hS
    simp only [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type, residual,
      ho, one_mul, mul_neg, sum_neg_distrib] at hh
    unfold lagrangian
    rw [← extendWeight_sum P v (fun ij => S ij.1 ij.2 - Chat ij.1 ij.2 - t * sig ij.1 ij.2),
      ← extendWeight_sum P z (fun ij => Chat ij.1 ij.2 - S ij.1 ij.2 - t * sig ij.1 ij.2)]
    exact hh

def slackMatrix (A : Mat L) (lam : Fin L → ℝ) (wp wm : Entries L) : Mat L :=
  Matrix.diagonal lam - symPart A - adjustment P wp wm

lemma slack_sym (A : Mat L) (lam : Fin L → ℝ) (wp wm : Entries L) :
    (slackMatrix P A lam wp wm).IsHermitian :=
  ((Matrix.isHermitian_diagonal lam).sub (symPart_sym A)).sub (adjustment_sym P wp wm)

lemma stationarity (A : Mat L) (lam : Fin L → ℝ) (wp wm : Entries L) :
    slackMatrix P A lam wp wm + symPart A - Matrix.diagonal lam + adjustment P wp wm = 0 := by
  unfold slackMatrix
  abel

lemma box_terms (wp wm : Entries L) (t : ℝ) (S : Mat L) :
    (∑ ij ∈ P, wp ij.1 ij.2 * (S ij.1 ij.2 - Chat ij.1 ij.2 - t * sig ij.1 ij.2)) +
        (∑ ij ∈ P, wm ij.1 ij.2 * (Chat ij.1 ij.2 - S ij.1 ij.2 - t * sig ij.1 ij.2)) =
      (∑ ij ∈ P, (wm ij.1 ij.2 - wp ij.1 ij.2) * Chat ij.1 ij.2) -
        (∑ ij ∈ P, (wm ij.1 ij.2 - wp ij.1 ij.2) * S ij.1 ij.2) - t * cost P sig wp wm := by
  rw [cost, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun ij _ => by ring

lemma lagrangian_eq (A : Mat L) (lam : Fin L → ℝ) (wp wm : Entries L)
    (t : ℝ) (S : Mat L) (hS : S.PosSemidef) :
    lagrangian P Chat sig u A lam wp wm t S =
      dualValue P Chat u lam wp wm - tStar P Chat sig u +
        t * (1 - cost P sig wp wm) + test S (slackMatrix P A lam wp wm) := by
  rw [lagrangian, box_terms, slackMatrix, map_sub, map_sub, test_diag,
    test_symPart hS, test_adjustment hS, dualValue]
  simp only [mul_sub, sum_sub_distrib]
  ring

end RnaCone.Duality
