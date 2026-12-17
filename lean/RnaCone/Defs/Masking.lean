-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance

/-!
# Multiplicative masking of background errors (paper, Theorem 3.4(1))

All moments are taken under one probability law `μ`, the law of the surviving reads. The
chemical calls `X` and the background calls `E` are `0/1`-valued vectors; the observed call is
`Y_i = max(X_i, E_i)`.
-/

@[expose] public section

namespace RnaCone

open MeasureTheory

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- Every call is `0` or `1`. -/
def Binary (X : Ω → ι → ℝ) : Prop := ∀ ω i, X ω i = 0 ∨ X ω i = 1

/-- The observed call `Y_i = max(X_i, E_i)`. -/
def mask (X E : Ω → ι → ℝ) (ω : Ω) (i : ι) : ℝ := max (X ω i) (E ω i)

/-- `P_{0⋯0}(S) = E[∏_{i ∈ S} (1 - X_i)]`, the probability of no call on `S`. -/
noncomputable def zeros (μ : Measure Ω) (X : Ω → ι → ℝ) (S : Finset ι) : ℝ :=
  ∫ ω, ∏ i ∈ S, (1 - X ω i) ∂μ

/-- The mean `E[X_i]`. -/
noncomputable def meanOf (μ : Measure Ω) (X : Ω → ι → ℝ) (i : ι) : ℝ := ∫ ω, X ω i ∂μ

/-- The third central moment `E[(X_i - E X_i)(X_j - E X_j)(X_k - E X_k)]`. -/
noncomputable def central3 (μ : Measure Ω) (X : Ω → ι → ℝ) (i j k : ι) : ℝ :=
  ∫ ω, (X ω i - meanOf μ X i) * (X ω j - meanOf μ X j) * (X ω k - meanOf μ X k) ∂μ

end RnaCone
