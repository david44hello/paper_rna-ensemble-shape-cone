-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module


public import RnaCone.Defs.Dual
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The Frobenius pairing on real matrices, and the self-duality of the
positive semidefinite cone in the symmetric subspace. -/

@[expose] public section
noncomputable section
namespace RnaCone.Duality
open Finset
variable {L : ℕ}

abbrev Mat (L : ℕ) := Matrix (Fin L) (Fin L) ℝ
abbrev Entries (L : ℕ) := Fin L → Fin L → ℝ
abbrev Pairs (L : ℕ) := Finset (Fin L × Fin L)

def test (S : Mat L) : Mat L →ₗ[ℝ] ℝ where
  toFun A := ∑ i, ∑ j, A i j * S i j
  map_add' A B := by simp only [Matrix.add_apply, add_mul, sum_add_distrib]
  map_smul' a A := by simp only [RingHom.id_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc, mul_sum]

lemma test_eval (S A : Mat L) : test S A = ∑ i, ∑ j, A i j * S i j := rfl

lemma test_nonneg {Y S : Mat L} (hY : Y.PosSemidef) (hS : S.PosSemidef) : 0 ≤ test S Y := by
  have h := (hY.hadamard hS).dotProduct_mulVec_nonneg (fun _ => (1:ℝ))
  simpa [test_eval, dotProduct, Matrix.mulVec] using h

lemma psd_of_test {Y : Mat L} (hy : Y.IsHermitian)
    (ht : ∀ S : Mat L, S.PosSemidef → 0 ≤ test S Y) : Y.PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hy
  intro x
  have h := ht _ (Matrix.posSemidef_vecMulVec_self_star x)
  simp only [test_eval, Matrix.vecMulVec_apply, star_trivial] at h
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, mul_sum]
  refine h.trans_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
  ring

lemma test_scale (S A : Mat L) (b : ℝ) : test (b • S) A = b * test S A := by
  simp only [test_eval, Matrix.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma test_diag (S : Mat L) (lam : Fin L → ℝ) :
    test S (Matrix.diagonal lam) = ∑ i, lam i * S i i := by
  simp [test_eval, Matrix.diagonal_apply, ite_mul]

lemma test_unit (S : Mat L) (i j : Fin L) :
    test S (symUnit i j) = S i j + S j i := by
  simp [test_eval, symUnit, add_mul, ite_mul, ite_and, sum_add_distrib, sum_ite_irrel]

/-- Symmetrizing entrywise multipliers does not change their pairing against a
symmetric test matrix. -/
def symPart (A : Mat L) : Mat L := Matrix.of fun i j => (A i j + A j i) / 2

lemma symPart_sym (A : Mat L) : (symPart A).IsHermitian := by
  unfold Matrix.IsHermitian
  ext i j
  simp [symPart, add_comm]

lemma symPart_nonneg {A : Mat L} (ha : ∀ i j, 0 ≤ A i j) (i j : Fin L) :
    0 ≤ symPart A i j :=
  div_nonneg (add_nonneg (ha i j) (ha j i)) (by norm_num)

lemma test_symPart {S : Mat L} (hS : S.PosSemidef) (A : Mat L) :
    test S (symPart A) = test S A := by
  have hs (i j) : S j i = S i j := by simpa using hS.isHermitian.apply i j
  have he : (∑ i, ∑ j, A j i * S i j) = test S A := by
    rw [sum_comm, test_eval]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs]
  have h : test S (symPart A) = (test S A + ∑ i, ∑ j, A j i * S i j) / 2 := by
    simp only [test_eval, ← sum_add_distrib, sum_div]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [symPart, Matrix.of_apply]
    ring
  rw [h, he]
  ring

def adjustment (P : Pairs L) (wp wm : Entries L) : Mat L :=
  (1/2 : ℝ) • ∑ ij ∈ P, (wm ij.1 ij.2 - wp ij.1 ij.2) • symUnit ij.1 ij.2

lemma adjustment_sym (P : Pairs L) (wp wm : Entries L) :
    (adjustment P wp wm).IsHermitian := by
  apply Matrix.IsHermitian.smul _ (by simp [IsSelfAdjoint])
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  refine sum_congr rfl fun ij _ => ?_
  ext i j
  simp [symUnit, and_comm, add_comm]

lemma test_adjustment {S : Mat L} (hS : S.PosSemidef) (P : Pairs L) (wp wm : Entries L) :
    test S (adjustment P wp wm) = ∑ ij ∈ P, (wm ij.1 ij.2 - wp ij.1 ij.2) * S ij.1 ij.2 := by
  rw [adjustment, map_smul, map_sum, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun ij _ => ?_
  have hs : S ij.2 ij.1 = S ij.1 ij.2 := by simpa using hS.isHermitian.apply ij.1 ij.2
  rw [map_smul, smul_eq_mul, test_unit, hs]
  ring

end RnaCone.Duality
