-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RnaCone.Defs.Program

/-!
# The dual of the minimum-violation program (paper, Theorem 3.2(1))

The multipliers are `Y ⪰ 0` for `Σ ⪰ 0`, `W ≥ 0` for `Σ_ij ≥ 0`, `λ ≥ 0` for `Σ_ii ≤ u_i`, and
`w⁺, w⁻ ≥ 0` for `Σ_ij - Ĉ_ij ≤ t σ_ij` and `Ĉ_ij - Σ_ij ≤ t σ_ij` on the far pairs.
-/

@[expose] public section

namespace RnaCone

variable {L : ℕ}

/-- The symmetric unit matrix `E_ij + E_ji`. -/
def symUnit (i j : Fin L) : Matrix (Fin L) (Fin L) ℝ :=
  Matrix.of fun a b => (if a = i ∧ b = j then 1 else 0) + (if a = j ∧ b = i then 1 else 0)

/-- Dual feasibility for (2): the sign conditions, `∑ σ_ij (w⁺_ij + w⁻_ij) ≤ 1`, and
`Y + W - diag(λ) + (1/2) ∑ (w⁻_ij - w⁺_ij)(E_ij + E_ji) = 0`. -/
def DualFeasible (P : Finset (Fin L × Fin L)) (sig : Fin L → Fin L → ℝ)
    (Y W : Matrix (Fin L) (Fin L) ℝ) (lam : Fin L → ℝ) (wp wm : Fin L → Fin L → ℝ) : Prop :=
  Y.PosSemidef ∧ (∀ i j, 0 ≤ W i j) ∧ (∀ i, 0 ≤ lam i) ∧
    (∀ ij ∈ P, 0 ≤ wp ij.1 ij.2 ∧ 0 ≤ wm ij.1 ij.2) ∧
    ∑ ij ∈ P, sig ij.1 ij.2 * (wp ij.1 ij.2 + wm ij.1 ij.2) ≤ 1 ∧
    Y + W - Matrix.diagonal lam +
      (1 / 2 : ℝ) • ∑ ij ∈ P, (wm ij.1 ij.2 - wp ij.1 ij.2) • symUnit ij.1 ij.2 = 0

/-- The dual objective `∑ (w⁻_ij - w⁺_ij) Ĉ_ij - ∑ λ_i u_i`. -/
def dualValue (P : Finset (Fin L × Fin L)) (Chat : Fin L → Fin L → ℝ) (u lam : Fin L → ℝ)
    (wp wm : Fin L → Fin L → ℝ) : ℝ :=
  ∑ ij ∈ P, (wm ij.1 ij.2 - wp ij.1 ij.2) * Chat ij.1 ij.2 - ∑ i, lam i * u i

end RnaCone
