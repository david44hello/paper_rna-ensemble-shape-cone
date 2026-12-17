-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RnaCone.Defs.Program

/-!
# Observed-call laws, the pre-RT coupling, the orthant statistic and the design constant
(paper, Theorems 3.4(2), 3.5(3)(b) and 3.12, Remark 3.3)
-/

@[expose] public section

namespace RnaCone

open MeasureTheory
open scoped NNReal

variable {L : ℕ}

/-- Pre-RT regime of Theorem 3.5(3)(b): `P(Y = y, S = 1 | D = d)` for the observed call
`Y_l = max(X_l, E_l)`, background `E_l ∼ Bern(e_l)` independent across sites and of `(D, X)`,
and survival `P(S = 1 | Y) = ∏ q_l ^ Y_l`. -/
noncomputable def obsPreWeight (k q e : Fin L → ℝ) (d : ℝ≥0) (y : Fin L → Bool) : ℝ :=
  ∏ l, if y l then q l * (1 - (1 - e l) * Real.exp (-(k l * d)))
    else (1 - e l) * Real.exp (-(k l * d))

/-- Post-RT regime of Theorem 3.5(3)(b): survival `P(S = 1 | X) = ∏ q_l ^ X_l` and the
background `E_l ∼ Bern(e_l)`, independent across sites, independent of `(D, X, S)`. -/
noncomputable def obsPostWeight (k q e : Fin L → ℝ) (d : ℝ≥0) (y : Fin L → Bool) : ℝ :=
  ∏ l, if y l then q l * adductProb k l d + (1 - adductProb k l d) * e l
    else (1 - adductProb k l d) * (1 - e l)

/-- `P(Y = y, S = 1)` in the pre-RT regime. -/
noncomputable def obsPreMass (ν : Measure ℝ≥0) (k q e : Fin L → ℝ) (y : Fin L → Bool) : ℝ :=
  ∫ d, obsPreWeight k q e d y ∂ν

/-- `P(Y = y, S = 1)` in the post-RT regime. -/
noncomputable def obsPostMass (ν : Measure ℝ≥0) (k q e : Fin L → ℝ) (y : Fin L → Bool) : ℝ :=
  ∫ d, obsPostWeight k q e d y ∂ν

/-- `Ψ(x, e) = ∏ q_l ^ (-x_l e_l)` of Theorem 3.4(2). -/
noncomputable def psiCoupling (q : Fin L → ℝ) (x e : Fin L → Bool) : ℝ :=
  ∏ l, if x l && e l then (q l)⁻¹ else 1

/-- The pre-RT joint law of `(X, E)` given survival of the treated read: the independent law
`πX ⊗ πE` (each already conditioned on its own survival) reweighted by `Ψ / E_ind[Ψ]`. -/
noncomputable def preLaw (πX πE : (Fin L → Bool) → ℝ) (q : Fin L → ℝ)
    (xe : (Fin L → Bool) × (Fin L → Bool)) : ℝ :=
  πX xe.1 * πE xe.2 * psiCoupling q xe.1 xe.2 /
    ∑ xe' : (Fin L → Bool) × (Fin L → Bool), πX xe'.1 * πE xe'.2 * psiCoupling q xe'.1 xe'.2

/-- The total-variation distance between the pre-RT law and the independent law. -/
noncomputable def tvPre (πX πE : (Fin L → Bool) → ℝ) (q : Fin L → ℝ) : ℝ :=
  ∑ xe : (Fin L → Bool) × (Fin L → Bool), max 0 (πX xe.1 * πE xe.2 - preLaw πX πE q xe)

/-- `P(no observed call on the site set T)` under the pre-RT law, `Y = max(X, E)`. -/
noncomputable def preZeros (πX πE : (Fin L → Bool) → ℝ) (q : Fin L → ℝ) (T : Finset (Fin L)) :
    ℝ :=
  ∑ xe : (Fin L → Bool) × (Fin L → Bool),
    (if ∀ l ∈ T, xe.1 l = false ∧ xe.2 l = false then preLaw πX πE q xe else 0)

/-- `P(no call on the site set T)` under a read law `π`. -/
def lawZeros (π : (Fin L → Bool) → ℝ) (T : Finset (Fin L)) : ℝ :=
  ∑ x, (if ∀ l ∈ T, x l = false then π x else 0)

/-- The orthant statistic `Z_orth = max_{(i,j) ∈ P} max(0, -Ĉ_ij / σ_ij)` (`0` for empty `P`). -/
noncomputable def zOrth (P : Finset (Fin L × Fin L)) (Chat sig : Fin L → Fin L → ℝ) : ℝ :=
  P.fold max 0 fun ij => max 0 (-(Chat ij.1 ij.2) / sig ij.1 ij.2)

/-- The constant `c₃(w, δ_rel, s)` of Theorem 3.12 for blocks `A, B, C` and contrast signs `s`. -/
noncomputable def cThree (w δ : ℝ) (s : Fin L → ℝ) (A B C : Finset (Fin L)) : ℝ :=
  (w * (∑ i ∈ A, (1 + s i * (1 - w) * δ)) * (∑ i ∈ B, (1 + s i * (1 - w) * δ)) *
      (∑ i ∈ C, (1 + s i * (1 - w) * δ)) +
    (1 - w) * (∑ i ∈ A, (1 - s i * w * δ)) * (∑ i ∈ B, (1 - s i * w * δ)) *
      (∑ i ∈ C, (1 - s i * w * δ))) / (A.card * B.card * C.card)

end RnaCone
