-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RnaCone.Defs.Model
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The conic test program, the Laplace transform of the dose, and the design surrogate
(paper, Theorems 3.2, 3.7 and 3.12)
-/

@[expose] public section

namespace RnaCone

open MeasureTheory
open scoped NNReal

variable {L : ℕ}

/-- The minimum-violation program (2): the least `t ≥ 0` such that some `Σ ∈ F_DNN(u)` is
within `t σ_ij` of `Ĉ_ij` on every far pair `(i, j) ∈ P`. -/
noncomputable def tStar (P : Finset (Fin L × Fin L)) (Chat sig : Fin L → Fin L → ℝ)
    (u : Fin L → ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ ∃ S : Matrix (Fin L) (Fin L) ℝ, InFdnn u S ∧
    ∀ ij ∈ P, |S ij.1 ij.2 - Chat ij.1 ij.2| ≤ t * sig ij.1 ij.2}

/-- The same program over the cap-free cone `K_DNN` (`u_i = ∞`). -/
noncomputable def tStarFree (P : Finset (Fin L × Fin L)) (Chat sig : Fin L → Fin L → ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ ∃ S : Matrix (Fin L) (Fin L) ℝ, InKdnn S ∧
    ∀ ij ∈ P, |S ij.1 ij.2 - Chat ij.1 ij.2| ≤ t * sig ij.1 ij.2}

/-- The simultaneous upper confidence caps (3): the largest `p (1 - p)` over the clipped
interval `[p̂_i - z σ_{p,i}, p̂_i + z σ_{p,i}] ∩ [0, 1]`. -/
noncomputable def uCap (phat sp : Fin L → ℝ) (z : ℝ) (i : Fin L) : ℝ :=
  sSup ((fun p : ℝ => p * (1 - p)) '' (Set.Icc (phat i - z * sp i) (phat i + z * sp i) ∩ Set.Icc 0 1))

/-- The Slater point `ε I + ε 1 1ᵀ` of the proof of Theorem 3.2. -/
def slaterPoint (ε : ℝ) : Matrix (Fin L) (Fin L) ℝ :=
  ε • (1 : Matrix (Fin L) (Fin L) ℝ) + ε • Matrix.of fun _ _ => 1

/-- The Laplace transform `𝓛_ν(s) = ∫ e^{-s d} dν(d)` of a dose law `ν` on `[0, ∞)`. -/
noncomputable def laplace (ν : Measure ℝ≥0) (s : ℝ) : ℝ := ∫ d, Real.exp (-(s * d)) ∂ν

/-- The Bernoulli Kullback-Leibler divergence `D_KL(a ‖ μ)`. -/
noncomputable def klBern (a μ : ℝ) : ℝ :=
  a * Real.log (a / μ) + (1 - a) * Real.log ((1 - a) / (1 - μ))

/-- The `μ`-dependent factor `μ^{3/2} exp(-(1/2)(1 - q) L_act μ)` of the surrogate SNR. -/
noncomputable def snrFactor (q Lact μ : ℝ) : ℝ :=
  μ ^ (3 / 2 : ℝ) * Real.exp (-(1 / 2 * (1 - q) * Lact * μ))

end RnaCone
