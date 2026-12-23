-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module


public import RnaCone.Proofs.Lagrangian

/-! Nonnegativity on the whole primal cone controls each homogeneous
coefficient separately. The value at the origin gives the reverse inequality. -/

public section
namespace RnaCone
open Duality
variable {L : ℕ}

namespace Duality

lemma dual_attained (P : Pairs L) (Chat sig : Entries L) (u : Fin L → ℝ)
    (hu : ∀ i, 0 < u i) (hsig : ∀ ij ∈ P, 0 < sig ij.1 ij.2)
    (hP : ∀ ij ∈ P, ij.1 < ij.2) :
    ∃ (Y W : Mat L) (lam : Fin L → ℝ) (wp wm : Entries L),
      DualFeasible P sig Y W lam wp wm ∧ dualValue P Chat u lam wp wm = tStar P Chat sig u := by
  obtain ⟨A, lam, wp, wm, ha, hl, hpm, h⟩ := lagrangian_nonneg P Chat sig u hu hsig
  let Y := slackMatrix P A lam wp wm
  let b := dualValue P Chat u lam wp wm - tStar P Chat sig u
  have bound (t : ℝ) (ht : 0 ≤ t) (S : Mat L) (hS : S.PosSemidef) :
      0 ≤ b + t * (1 - cost P sig wp wm) + test S Y :=
    (h t ht S hS).trans_eq (lagrangian_eq P Chat sig u A lam wp wm t S hS)
  have scalar (t : ℝ) (ht : 0 ≤ t) : 0 ≤ b + t * (1 - cost P sig wp wm) := by
    simpa [test_eval] using bound t ht 0 Matrix.PosSemidef.zero
  have hc : cost P sig wp wm ≤ 1 := sub_nonneg.mp (slope_nonneg scalar)
  have hb : tStar P Chat sig u ≤ dualValue P Chat u lam wp wm := by
    apply sub_nonneg.mp
    simpa only [zero_mul, add_zero] using scalar 0 le_rfl
  have hy : Y.PosSemidef := by
    apply psd_of_test (slack_sym P A lam wp wm)
    intro S hS
    apply slope_nonneg (a := b)
    intro t ht
    simpa only [zero_mul, add_zero, test_scale] using bound 0 le_rfl (t • S) (hS.smul ht)
  have hf : DualFeasible P sig Y (symPart A) lam wp wm :=
    ⟨hy, symPart_nonneg ha, hl, hpm, hc, stationarity P A lam wp wm⟩
  exact ⟨Y, symPart A, lam, wp, wm, hf, le_antisymm
    (thm3_2_weak_duality_proved P Chat sig u hu hsig hP Y (symPart A) lam wp wm hf) hb⟩

end Duality

theorem thm3_2_strong_duality_proved (P : Finset (Fin L × Fin L)) (Chat sig : Fin L → Fin L → ℝ)
    (u : Fin L → ℝ) (hu : ∀ i, 0 < u i) (hsig : ∀ ij ∈ P, 0 < sig ij.1 ij.2)
    (hP : ∀ ij ∈ P, ij.1 < ij.2) :
    (∃ (Y W : Matrix (Fin L) (Fin L) ℝ) (lam : Fin L → ℝ) (wp wm : Fin L → Fin L → ℝ),
        DualFeasible P sig Y W lam wp wm ∧ dualValue P Chat u lam wp wm = tStar P Chat sig u) ∧
      (∀ (Y W : Matrix (Fin L) (Fin L) ℝ) (lam : Fin L → ℝ) (wp wm : Fin L → Fin L → ℝ),
        DualFeasible P sig Y W lam wp wm → dualValue P Chat u lam wp wm = tStar P Chat sig u →
          0 < tStar P Chat sig u →
            ∑ ij ∈ P, sig ij.1 ij.2 * (wp ij.1 ij.2 + wm ij.1 ij.2) = 1) ∧
      (tStar P Chat sig u = 0 →
        DualFeasible P sig 0 0 0 0 0 ∧ dualValue P Chat u 0 0 0 = tStar P Chat sig u) := by
  exact ⟨dual_attained P Chat sig u hu hsig hP, saturation P Chat sig u hu hsig,
    at_zero P Chat sig u⟩

end RnaCone
