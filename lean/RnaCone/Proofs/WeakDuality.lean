-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module


public import RnaCone.Proofs.DualPairing
public import RnaCone.Proofs.Program
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace RnaCone
open Finset
variable {L : ℕ}

namespace Duality

def cost (P : Pairs L) (sig wp wm : Entries L) : ℝ :=
  ∑ ij ∈ P, sig ij.1 ij.2 * (wp ij.1 ij.2 + wm ij.1 ij.2)

/-- Testing stationarity against a feasible matrix, and retaining the multiplier
of the scalar objective, gives a bound sharp enough to force saturation. -/
lemma weak_scaled (P : Pairs L) (Chat sig : Entries L) (u : Fin L → ℝ)
    (hu : ∀ i, 0 < u i) (hsig : ∀ ij ∈ P, 0 < sig ij.1 ij.2)
    (Y W : Mat L) (lam : Fin L → ℝ) (wp wm : Entries L)
    (hfeas : DualFeasible P sig Y W lam wp wm) :
    dualValue P Chat u lam wp wm ≤ tStar P Chat sig u * cost P sig wp wm := by
  obtain ⟨_, S, ⟨⟨hS,hent⟩,hdiag⟩, hbox⟩ := thm3_2_attained_proved P Chat sig u hu hsig
  obtain ⟨hy, hw, hl, hpm, _, hstat⟩ := hfeas
  change Y + W - Matrix.diagonal lam + adjustment P wp wm = 0 at hstat
  have hs := congrArg (test S) hstat
  rw [map_add, map_sub, map_add, test_diag, test_adjustment hS, map_zero] at hs
  have hyS := test_nonneg hy hS
  have hwS : 0 ≤ test S W := by
    rw [test_eval]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (hw i j) (hent i j)
  have hd : (∑ i, lam i * S i i) ≤ ∑ i, lam i * u i :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hdiag i) (hl i)
  have hb :
      (∑ ij ∈ P, (wm ij.1 ij.2 - wp ij.1 ij.2) * Chat ij.1 ij.2) -
        (∑ ij ∈ P, (wm ij.1 ij.2 - wp ij.1 ij.2) * S ij.1 ij.2) ≤
        tStar P Chat sig u * cost P sig wp wm := by
    rw [← sum_sub_distrib, cost, mul_sum]
    apply sum_le_sum
    intro ij hij
    obtain ⟨hp,hm⟩ := hpm ij hij
    obtain ⟨hlow,hhigh⟩ := abs_le.mp (hbox ij hij)
    linarith only [mul_le_mul_of_nonneg_left hlow hm, mul_le_mul_of_nonneg_left hhigh hp]
  unfold dualValue
  linarith only [hs, hyS, hwS, hd, hb]

lemma saturation (P : Pairs L) (Chat sig : Entries L) (u : Fin L → ℝ)
    (hu : ∀ i, 0 < u i) (hsig : ∀ ij ∈ P, 0 < sig ij.1 ij.2)
    (Y W : Mat L) (lam : Fin L → ℝ) (wp wm : Entries L)
    (hfeas : DualFeasible P sig Y W lam wp wm)
    (he : dualValue P Chat u lam wp wm = tStar P Chat sig u) (ht : 0 < tStar P Chat sig u) :
    cost P sig wp wm = 1 := by
  have h := weak_scaled P Chat sig u hu hsig Y W lam wp wm hfeas
  rw [he] at h
  apply le_antisymm hfeas.2.2.2.2.1
  exact (le_of_mul_le_mul_left (by rwa [mul_one] : tStar P Chat sig u * 1 ≤ _) ht)

lemma at_zero (P : Pairs L) (Chat sig : Entries L) (u : Fin L → ℝ)
    (hz : tStar P Chat sig u = 0) :
    DualFeasible P sig 0 0 0 0 0 ∧ dualValue P Chat u 0 0 0 = tStar P Chat sig u := by
  simp [DualFeasible, dualValue, hz, Matrix.PosSemidef.zero]

end Duality

theorem thm3_2_weak_duality_proved (P : Finset (Fin L × Fin L)) (Chat sig : Fin L → Fin L → ℝ)
    (u : Fin L → ℝ) (hu : ∀ i, 0 < u i) (hsig : ∀ ij ∈ P, 0 < sig ij.1 ij.2)
    (hP : ∀ ij ∈ P, ij.1 < ij.2) (Y W : Matrix (Fin L) (Fin L) ℝ) (lam : Fin L → ℝ)
    (wp wm : Fin L → Fin L → ℝ) (hfeas : DualFeasible P sig Y W lam wp wm) :
    dualValue P Chat u lam wp wm ≤ tStar P Chat sig u := by
  apply (Duality.weak_scaled P Chat sig u hu hsig Y W lam wp wm hfeas).trans
  exact mul_le_of_le_one_right (thm3_2_attained_proved P Chat sig u hu hsig).1 hfeas.2.2.2.2.1

end RnaCone
