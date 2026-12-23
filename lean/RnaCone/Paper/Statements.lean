-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RnaCone.Defs
public import RnaCone.Proofs.AllTwins
public import RnaCone.Proofs.Background
public import RnaCone.Proofs.BernoulliSplit
public import RnaCone.Proofs.BlockMoments
public import RnaCone.Proofs.Calibration
public import RnaCone.Proofs.Containment
public import RnaCone.Proofs.CountConcavity
public import RnaCone.Proofs.CountLaw
public import RnaCone.Proofs.Coupling
public import RnaCone.Proofs.Design
public import RnaCone.Proofs.DiffuseLimit
public import RnaCone.Proofs.Dispersion
public import RnaCone.Proofs.DoseFamily
public import RnaCone.Proofs.DoseGiven
public import RnaCone.Proofs.DoseLaw
public import RnaCone.Proofs.DualPairing
public import RnaCone.Proofs.DualResiduals
public import RnaCone.Proofs.ExactExamples
public import RnaCone.Proofs.FiniteCases
public import RnaCone.Proofs.FirstOrder
public import RnaCone.Proofs.HeldOut
public import RnaCone.Proofs.InclusiveCap
public import RnaCone.Proofs.Lagrangian
public import RnaCone.Proofs.Laplace
public import RnaCone.Proofs.Links
public import RnaCone.Proofs.MomentCore
public import RnaCone.Proofs.Observed
public import RnaCone.Proofs.Orthant
public import RnaCone.Proofs.Orthogonal
public import RnaCone.Proofs.PanelDesign
public import RnaCone.Proofs.Perturbation
public import RnaCone.Proofs.PoissonBounds
public import RnaCone.Proofs.PoissonLimit
public import RnaCone.Proofs.ProductMoments
public import RnaCone.Proofs.Program
public import RnaCone.Proofs.ReadTruncation
public import RnaCone.Proofs.SparseRegime
public import RnaCone.Proofs.StrictSeparation
public import RnaCone.Proofs.StrongDuality
public import RnaCone.Proofs.SurvivorLaw
public import RnaCone.Proofs.Switch
public import RnaCone.Proofs.TailBound
public import RnaCone.Proofs.WeakDuality

/-!
# The statements of Section 3, in the order of the paper

Some conditions of the paper on the ranges of rates and probabilities are not needed by the proofs. They stand in the statements all the same.
-/

set_option linter.unusedVariables false

public section

namespace RnaCone

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped NNReal

variable {L : ℕ}

/-! ## Section 2 -/

/-- **Section 2, the laws of the surviving reads come from the model.** Given the dose or the state, independent adducts, an independent background with
independent sites, observed calls `max(X, E)`, and read-through with probability `q_l` for every called site give the four product weights that the theorems
use: chemical calls under `H₀` at the dose `d`, one state of the switch of Theorem 3.12, and observed calls with the background after reverse transcription
(only adducts can stop it) or before it (every observed call can). -/
theorem def2_1_read_laws (k q e r : Fin L → ℝ) (c : ℝ) (hk : ∀ i, 0 ≤ k i) (hq : ∀ i, 0 < q i ∧ q i ≤ 1)
    (he : ∀ i, 0 ≤ e i ∧ e i ≤ 1) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) (hc : 0 < c ∧ c ≤ 1) (d : ℝ≥0) (y : Fin L → Bool) :
    survWeight k q d y = prodBern (fun l => adductProb k l d) y * readThrough q y ∧ stateMass c r y = prodBern r y * readThrough (fun _ => c) y ∧
      obsPostWeight k q e d y = maskedLaw (fun xe => prodBern (fun l => adductProb k l d) xe.1 * readThrough q xe.1 * prodBern e xe.2) y ∧
      obsPreWeight k q e d y = maskedLaw (fun xe => prodBern (fun l => adductProb k l d) xe.1 * prodBern e xe.2 * readThrough q fun l => xe.1 l || xe.2 l) y :=
  def2_1_read_laws_proved k q e r c d y

/-! ## Theorem 3.1 -/

/-- Theorem 3.1. Under `H₀` (any dose law `ν` on `[0, ∞)`, rates `k_i ≥ 0`, read-through `q_i ∈ (0, 1]`) some `Σ ∈ F_DNN(p^chem)` has off-diagonal entries
`C_ij^chem`. -/
theorem thm3_1 (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (k q : Fin L → ℝ) (hk : ∀ i, 0 ≤ k i) (hq : ∀ i, 0 < q i ∧ q i ≤ 1) :
    ∃ S : Matrix (Fin L) (Fin L) ℝ, InFdnn (bernCap (pChem ν k q)) S ∧ ∀ i j, i ≠ j → S i j = cChem ν k q i j :=
  thm3_1_proved ν k q hk hq

/-! ## Theorem 3.2 -/

/-- Theorem 3.2(1), Slater's condition: `ε I + ε 1 1ᵀ` is positive definite, entrywise positive, with diagonal `2ε < u_i`. -/
theorem thm3_2_slater (u : Fin L → ℝ) (ε : ℝ) (hε : 0 < ε) (hu : ∀ i, 2 * ε < u i) :
    (slaterPoint ε : Matrix (Fin L) (Fin L) ℝ).PosDef ∧ (∀ i j, 0 < (slaterPoint ε : Matrix (Fin L) (Fin L) ℝ) i j) ∧
      ∀ i, (slaterPoint ε : Matrix (Fin L) (Fin L) ℝ) i i < u i :=
  thm3_2_slater_proved u ε hε hu

/-- Theorem 3.2(1): for positive caps and positive standard errors the infimum `t*(u)` of (2) is attained. -/
theorem thm3_2_attained (P : Finset (Fin L × Fin L)) (Chat sig : Fin L → Fin L → ℝ) (u : Fin L → ℝ) (hu : ∀ i, 0 < u i) (hsig : ∀ ij ∈ P, 0 < sig ij.1 ij.2) :
    0 ≤ tStar P Chat sig u ∧ ∃ S : Matrix (Fin L) (Fin L) ℝ, InFdnn u S ∧ ∀ ij ∈ P, |S ij.1 ij.2 - Chat ij.1 ij.2| ≤ tStar P Chat sig u * sig ij.1 ij.2 :=
  thm3_2_attained_proved P Chat sig u hu hsig

/-- Theorem 3.2(1), weak duality for positive caps and standard errors: every dual-feasible point has objective at most `t*(u)`. -/
theorem thm3_2_weak_duality (P : Finset (Fin L × Fin L)) (Chat sig : Fin L → Fin L → ℝ) (u : Fin L → ℝ) (hu : ∀ i, 0 < u i) (hsig : ∀ ij ∈ P, 0 < sig ij.1 ij.2)
    (hP : ∀ ij ∈ P, ij.1 < ij.2) (Y W : Matrix (Fin L) (Fin L) ℝ) (lam : Fin L → ℝ) (wp wm : Fin L → Fin L → ℝ) (hfeas : DualFeasible P sig Y W lam wp wm) :
    dualValue P Chat u lam wp wm ≤ tStar P Chat sig u :=
  thm3_2_weak_duality_proved P Chat sig u hu hsig hP Y W lam wp wm hfeas

/-- Theorem 3.2(1), strong duality for positive caps and standard errors: some dual-feasible point attains `t*(u)`; every dual point attaining it has `∑ σ_ij
(w⁺_ij + w⁻_ij) = 1` when `t*(u) > 0`; the all-zero dual attains it when `t*(u) = 0`. -/
theorem thm3_2_strong_duality (P : Finset (Fin L × Fin L)) (Chat sig : Fin L → Fin L → ℝ)
    (u : Fin L → ℝ) (hu : ∀ i, 0 < u i) (hsig : ∀ ij ∈ P, 0 < sig ij.1 ij.2) (hP : ∀ ij ∈ P, ij.1 < ij.2) :
    (∃ (Y W : Matrix (Fin L) (Fin L) ℝ) (lam : Fin L → ℝ) (wp wm : Fin L → Fin L → ℝ),
        DualFeasible P sig Y W lam wp wm ∧ dualValue P Chat u lam wp wm = tStar P Chat sig u) ∧
      (∀ (Y W : Matrix (Fin L) (Fin L) ℝ) (lam : Fin L → ℝ) (wp wm : Fin L → Fin L → ℝ),
        DualFeasible P sig Y W lam wp wm → dualValue P Chat u lam wp wm = tStar P Chat sig u → 0 < tStar P Chat sig u →
            ∑ ij ∈ P, sig ij.1 ij.2 * (wp ij.1 ij.2 + wm ij.1 ij.2) = 1) ∧ (tStar P Chat sig u = 0 →
        DualFeasible P sig 0 0 0 0 0 ∧ dualValue P Chat u 0 0 0 = tStar P Chat sig u) :=
  thm3_2_strong_duality_proved P Chat sig u hu hsig hP

/-- **Theorem 3.2(1), the caps (3).** If the clipped interval has positive length, the maximum in (3) is attained and strictly positive. The interval has
positive length if `z σ_{p,i} > 0` and either `p̂_i` lies in `[0, 1]` or some `p` in `(0, 1)` lies within `z σ_{p,i}` of `p̂_i`. -/
theorem thm3_2_caps (phat sp : Fin L → ℝ) (z : ℝ) (i : Fin L) :
    (max 0 (phat i - z * sp i) < min 1 (phat i + z * sp i) → 0 < uCap phat sp z i ∧
      ∃ p ∈ Set.Icc (phat i - z * sp i) (phat i + z * sp i) ∩ Set.Icc 0 1, uCap phat sp z i = p * (1 - p)) ∧
      (0 ≤ phat i ∧ phat i ≤ 1 → 0 < z * sp i → max 0 (phat i - z * sp i) < min 1 (phat i + z * sp i)) ∧
      ∀ p, 0 < p ∧ p < 1 → 0 < z * sp i → |p - phat i| ≤ z * sp i → max 0 (phat i - z * sp i) < min 1 (phat i + z * sp i) :=
  thm3_2_caps_proved phat sp z i

/-- Theorem 3.2(1), the step on the coverage event: if the true `(p, C)` lies in the joint box and `C` has a representation in `F_DNN(p)` (Theorem 3.1), then
`t*(u(α)) ≤ z`. -/
theorem thm3_2_on_coverage (P : Finset (Fin L × Fin L)) (Chat sig : Fin L → Fin L → ℝ)
    (phat sp : Fin L → ℝ) (z : ℝ) (hz : 0 ≤ z) (p : Fin L → ℝ) (C : Fin L → Fin L → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hboxp : ∀ i, |p i - phat i| ≤ z * sp i)
    (hboxC : ∀ ij ∈ P, |C ij.1 ij.2 - Chat ij.1 ij.2| ≤ z * sig ij.1 ij.2) (hH0 : ∃ S : Matrix (Fin L) (Fin L) ℝ, InFdnn (bernCap p) S ∧
      ∀ ij ∈ P, S ij.1 ij.2 = C ij.1 ij.2) :
    tStar P Chat sig (uCap phat sp z) ≤ z :=
  thm3_2_on_coverage_proved P Chat sig phat sp z hz p C hp hboxp hboxC hH0

/-- Theorem 3.2(1), familywise Type-I error: if the joint box covers the true `(p, C)` with probability at least `1 - α`, the coverage event is measurable and
`C` has a representation in `F_DNN(p)`, then `P(t*(u(α)) > z) ≤ α`. -/
theorem thm3_2_type_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Finset (Fin L × Fin L)) (Chat sig : Ω → Fin L → Fin L → ℝ) (phat sp : Ω → Fin L → ℝ)
    (hsp : ∀ ω i, 0 < sp ω i) (hsig : ∀ ω, ∀ ij ∈ P, 0 < sig ω ij.1 ij.2) (z α : ℝ) (hz : 0 ≤ z) (hα : 0 ≤ α) (p : Fin L → ℝ) (C : Fin L → Fin L → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hH0 : ∃ S : Matrix (Fin L) (Fin L) ℝ, InFdnn (bernCap p) S ∧ ∀ ij ∈ P, S ij.1 ij.2 = C ij.1 ij.2)
    (hmeas : MeasurableSet {ω | (∀ i, |p i - phat ω i| ≤ z * sp ω i) ∧ ∀ ij ∈ P, |C ij.1 ij.2 - Chat ω ij.1 ij.2| ≤ z * sig ω ij.1 ij.2})
    (hcover : ENNReal.ofReal (1 - α) ≤ μ {ω | (∀ i, |p i - phat ω i| ≤ z * sp ω i) ∧ ∀ ij ∈ P, |C ij.1 ij.2 - Chat ω ij.1 ij.2| ≤ z * sig ω ij.1 ij.2}) :
    μ {ω | z < tStar P (Chat ω) (sig ω) (uCap (phat ω) (sp ω) z)} ≤ ENNReal.ofReal α :=
  thm3_2_type_one_proved μ P Chat sig phat sp hsp hsig z α hz hα p C hp hH0 hmeas hcover

/-- **Theorem 3.2(1), familywise Type-I error under `H₀`.** Let the joint box cover `(p^chem, C^chem)` with probability at least `1 - α`. Then the test that
rejects if `t*(u(α)) > z`, or if a clipped interval in (3) is empty (then the box contains no vector of probabilities), rejects with probability at most `α`.
The representation in `F_DNN(p^chem)` comes from Theorem 3.1. The standard errors are positive, and the coverage event is measurable. If the rejection event is
not measurable, the bound holds for its outer measure. -/
theorem thm3_2_null_type_one (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (k q : Fin L → ℝ) (hk : ∀ i, 0 ≤ k i)
    (hq : ∀ i, 0 < q i ∧ q i ≤ 1) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Finset (Fin L × Fin L))
    (hP : ∀ ij ∈ P, ij.1 < ij.2) (Chat sig : Ω → Fin L → Fin L → ℝ) (phat sp : Ω → Fin L → ℝ)
    (hsp : ∀ ω i, 0 < sp ω i) (hsig : ∀ ω, ∀ ij ∈ P, 0 < sig ω ij.1 ij.2) (z α : ℝ) (hz : 0 ≤ z) (hα : 0 ≤ α)
    (hmeas : MeasurableSet {ω | (∀ i, |pChem ν k q i - phat ω i| ≤ z * sp ω i) ∧ ∀ ij ∈ P, |cChem ν k q ij.1 ij.2 - Chat ω ij.1 ij.2| ≤ z * sig ω ij.1 ij.2})
    (hcover : ENNReal.ofReal (1 - α) ≤ μ {ω | (∀ i, |pChem ν k q i - phat ω i| ≤ z * sp ω i) ∧
      ∀ ij ∈ P, |cChem ν k q ij.1 ij.2 - Chat ω ij.1 ij.2| ≤ z * sig ω ij.1 ij.2}) :
    μ {ω | (∃ i, Set.Icc (phat ω i - z * sp ω i) (phat ω i + z * sp ω i) ∩ Set.Icc 0 1 = ∅) ∨
        z < tStar P (Chat ω) (sig ω) (uCap (phat ω) (sp ω) z)} ≤ ENNReal.ofReal α :=
  thm3_2_null_type_one_proved ν k q hk hq μ P hP Chat sig phat sp hsp hsig z α hz hα hmeas hcover

/-- Theorem 3.2(1), caps held at level `α₀` and covariances at level `α'`: the union bound for a `C` with a representation in `F_DNN(p)`, `P(t*(u(α₀)) > z(α'))
≤ α' + α₀`. -/
theorem thm3_2_union_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P : Finset (Fin L × Fin L)) (Chat sig : Ω → Fin L → Fin L → ℝ) (phat sp : Ω → Fin L → ℝ)
    (hsp : ∀ ω i, 0 < sp ω i) (hsig : ∀ ω, ∀ ij ∈ P, 0 < sig ω ij.1 ij.2) (z₀ z' α₀ α' : ℝ) (hz₀ : 0 ≤ z₀) (hz' : 0 ≤ z') (p : Fin L → ℝ)
    (C : Fin L → Fin L → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hH0 : ∃ S : Matrix (Fin L) (Fin L) ℝ, InFdnn (bernCap p) S ∧ ∀ ij ∈ P, S ij.1 ij.2 = C ij.1 ij.2)
    (hp_miss : μ {ω | ¬ ∀ i, |p i - phat ω i| ≤ z₀ * sp ω i} ≤ ENNReal.ofReal α₀)
    (hC_miss : μ {ω | ¬ ∀ ij ∈ P, |C ij.1 ij.2 - Chat ω ij.1 ij.2| ≤ z' * sig ω ij.1 ij.2} ≤ ENNReal.ofReal α') :
    μ {ω | z' < tStar P (Chat ω) (sig ω) (uCap (phat ω) (sp ω) z₀)} ≤ ENNReal.ofReal α' + ENNReal.ofReal α₀ :=
  thm3_2_union_bound_proved μ P Chat sig phat sp hsp hsig z₀ z' α₀ α' hz₀ hz' p C hp hH0 hp_miss hC_miss

/-- **Theorem 3.2(1), caps held at another level, under `H₀`.** With the caps at level `α₀` and the covariances at level `α'`, the probability that `t*(u(α₀)) >
z(α')`, or that a clipped interval is empty, is at most `α' + α₀`. The standard errors are positive. For events that are not measurable this holds for the outer
measures. -/
theorem thm3_2_null_union_bound (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (k q : Fin L → ℝ) (hk : ∀ i, 0 ≤ k i)
    (hq : ∀ i, 0 < q i ∧ q i ≤ 1) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (P : Finset (Fin L × Fin L))
    (hP : ∀ ij ∈ P, ij.1 < ij.2) (Chat sig : Ω → Fin L → Fin L → ℝ) (phat sp : Ω → Fin L → ℝ)
    (hsp : ∀ ω i, 0 < sp ω i) (hsig : ∀ ω, ∀ ij ∈ P, 0 < sig ω ij.1 ij.2) (z₀ z' α₀ α' : ℝ) (hz₀ : 0 ≤ z₀) (hz' : 0 ≤ z') (hα₀ : 0 ≤ α₀) (hα' : 0 ≤ α')
    (hp_miss : μ {ω | ¬ ∀ i, |pChem ν k q i - phat ω i| ≤ z₀ * sp ω i} ≤ ENNReal.ofReal α₀)
    (hC_miss : μ {ω | ¬ ∀ ij ∈ P, |cChem ν k q ij.1 ij.2 - Chat ω ij.1 ij.2| ≤ z' * sig ω ij.1 ij.2} ≤ ENNReal.ofReal α') :
    μ {ω | (∃ i, Set.Icc (phat ω i - z₀ * sp ω i) (phat ω i + z₀ * sp ω i) ∩ Set.Icc 0 1 = ∅) ∨
        z' < tStar P (Chat ω) (sig ω) (uCap (phat ω) (sp ω) z₀)} ≤ ENNReal.ofReal α' + ENNReal.ofReal α₀ :=
  thm3_2_null_union_bound_proved ν k q hk hq μ P hP Chat sig phat sp hsp hsig z₀ z' α₀ α' hz₀ hz' hα₀ hα' hp_miss hC_miss

/-- Theorem 3.2(1), the universal caps `1/4` and the cap-free cone `K_DNN`: if `C` lies in the covariance box and has a representation in `F_DNN(p)`, both
programs have value at most `z`. -/
theorem thm3_2_universal_caps (P : Finset (Fin L × Fin L)) (Chat sig : Fin L → Fin L → ℝ) (z : ℝ) (hz : 0 ≤ z) (p : Fin L → ℝ) (C : Fin L → Fin L → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hboxC : ∀ ij ∈ P, |C ij.1 ij.2 - Chat ij.1 ij.2| ≤ z * sig ij.1 ij.2)
    (hH0 : ∃ S : Matrix (Fin L) (Fin L) ℝ, InFdnn (bernCap p) S ∧ ∀ ij ∈ P, S ij.1 ij.2 = C ij.1 ij.2) :
    tStar P Chat sig (fun _ => 1 / 4) ≤ z ∧ tStarFree P Chat sig ≤ z :=
  thm3_2_universal_caps_proved P Chat sig z hz p C hp hboxC hH0

/-- Theorem 3.2(2): `τ_chem ≤ τ_obs` for a cap on the number of mutated sites, since `Y = max(X, E)` dominates `X`. Here `μ` is the law of the surviving reads.
For calls that are not measurable this holds for the outer measures. -/
theorem thm3_2_tau_chem_le_obs {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X E : Ω → Fin L → Bool) (Mmax : ℕ) :
    μ {ω | Mmax < hits (X ω) Finset.univ} ≤ μ {ω | Mmax < hits (fun l => X ω l || E ω l) Finset.univ} :=
  thm3_2_tau_chem_le_obs_proved μ X E Mmax

/-- Theorem 3.2(2), the read-filter boundary lemma (4), with the diagonal bound and `Σ̃ = (1 - τ)⁻¹ Σ ∈ K_DNN`, for `[0, 1]`-valued variables whose covariances
before the filter have a representation `Σ ∈ F_DNN(p)`. Here `μ` is the law of the surviving reads. -/
theorem thm3_2_filter_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Set Ω) (hA : MeasurableSet A) (X : Fin L → Ω → ℝ)
    (hXm : ∀ i, Measurable (X i)) (hX : ∀ i ω, 0 ≤ X i ω ∧ X i ω ≤ 1) (τ : ℝ) (hτ : μ.real Aᶜ = τ) (hτ1 : τ < 1) (S : Matrix (Fin L) (Fin L) ℝ)
    (hS : InFdnn (bernCap fun i => ∫ ω, X i ω ∂μ) S) (hSoff : ∀ i j, i ≠ j → S i j = covariance (X i) (X j) μ) :
    ((1 - τ)⁻¹ • S).PosSemidef ∧ (∀ i j, 0 ≤ ((1 - τ)⁻¹ • S) i j) ∧ (∀ i, ((1 - τ)⁻¹ • S) i i ≤ (∫ ω, X i ω ∂μ[|A]) * (1 - ∫ ω, X i ω ∂μ[|A]) + τ / (1 - τ)) ∧
      ∀ i j, i ≠ j → |covariance (X i) (X j) μ[|A] - ((1 - τ)⁻¹ • S) i j| ≤ τ * (1 + τ) / (1 - τ) :=
  thm3_2_filter_bound_proved μ A hA X hXm hX τ hτ hτ1 S hS hSoff

/-! ## Remark 3.3 -/

/-- **Remark 3.3, population containment.** The covariance matrix of a random read is positive semidefinite with the diagonal `p_i (1 - p_i)`. If its
off-diagonal entries are nonnegative, it lies in `F_DNN(p)`. -/
theorem rem3_3_population (w : (Fin L → Bool) → ℝ) (hw : ∀ x, 0 ≤ w x) (hpos : 0 < massOf w Finset.univ) :
    (Matrix.of fun i j => condCov w Finset.univ i j).PosSemidef ∧
      (∀ i, condCov w Finset.univ i i = bernCap (fun l => condE w Finset.univ fun x => ind (x l)) i) ∧ ((∀ i j, i ≠ j → 0 ≤ condCov w Finset.univ i j) →
        InFdnn (bernCap fun l => condE w Finset.univ fun x => ind (x l)) (Matrix.of fun i j => condCov w Finset.univ i j)) :=
  rem3_3_population_proved w hw hpos

/-- Remark 3.3: a symmetric matrix with nonnegative off-diagonal entries, completed with its off-diagonal row sums on the diagonal, lies in `K_DNN`. -/
theorem rem3_3_completion (M : Matrix (Fin L) (Fin L) ℝ) (hM : M.IsSymm) (hoff : ∀ i j, i ≠ j → 0 ≤ M i j) :
    InKdnn (Matrix.of fun i j => if i = j then ∑ l ∈ Finset.univ.erase i, M i l else M i j) :=
  rem3_3_completion_proved M hM hoff

/-- Remark 3.3: over the cap-free cone the program value equals the orthant statistic, for far pairs `i < j` with positive standard errors. -/
theorem rem3_3_free_eq_orth (P : Finset (Fin L × Fin L)) (Chat sig : Fin L → Fin L → ℝ) (hP : ∀ ij ∈ P, ij.1 < ij.2) (hsig : ∀ ij ∈ P, 0 < sig ij.1 ij.2) :
    tStarFree P Chat sig = zOrth P Chat sig :=
  rem3_3_free_eq_orth_proved P Chat sig hP hsig

/-! ## Theorem 3.4 -/

/-- Theorem 3.4(1), the all-order survival-ratio inversion (5): if the chemical calls `X` and the background calls `E` are independent (as vectors) under the
survivor law, then `M_S^chem = P^obs_{0⋯0}(S) / P^untr_{0⋯0}(S)` whenever the denominator is positive. The untreated probabilities are those of the background
`E` under the same law `μ`: the control library must have this background law. -/
theorem thm3_4_survival_ratio {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X E : Ω → ι → ℝ) (hX : Binary X) (hE : Binary E) (hXm : Measurable X) (hEm : Measurable E) (hind : IndepFun X E μ) (S : Finset ι)
    (hS : 0 < zeros μ E S) :
    zeros μ X S = zeros μ (mask X E) S / zeros μ E S :=
  thm3_4_survival_ratio_proved μ X E hX hE hXm hEm hind S hS

/-- Theorem 3.4(1), first order, under the conditions of `thm3_4_survival_ratio`: `p_i^chem = 1 - r̄_i` with `r̄_i = (1 - p_i^obs)/(1 - e_i)`. -/
theorem thm3_4_first {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X E : Ω → ι → ℝ) (hX : Binary X) (hE : Binary E) (hXm : Measurable X) (hEm : Measurable E) (hind : IndepFun X E μ) (i : ι)
    (hi : 0 < zeros μ E {i}) :
    meanOf μ X i = 1 - zeros μ X {i} ∧ zeros μ X {i} = (1 - meanOf μ (mask X E) i) / (1 - meanOf μ E i) :=
  thm3_4_first_proved μ X E hX hE hXm hEm hind i hi

/-- Theorem 3.4(1), second order (6), under the conditions of `thm3_4_survival_ratio`: `C_ij^chem = M_ij^chem - r̄_i r̄_j = (C_ij^obs - r̄_i r̄_j C_ij^untr) /
P^untr_00(i, j)`. -/
theorem thm3_4_second {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X E : Ω → ι → ℝ) (hX : Binary X) (hE : Binary E)
    (hXm : Measurable X) (hEm : Measurable E) (hind : IndepFun X E μ) (i j : ι) (hij : i ≠ j) (hd : 0 < zeros μ E {i, j}) :
    covariance (fun ω => X ω i) (fun ω => X ω j) μ = zeros μ X {i, j} - zeros μ X {i} * zeros μ X {j} ∧ covariance (fun ω => X ω i) (fun ω => X ω j) μ =
        (covariance (fun ω => mask X E ω i) (fun ω => mask X E ω j) μ - zeros μ X {i} * zeros μ X {j} * covariance (fun ω => E ω i) (fun ω => E ω j) μ) /
          zeros μ E {i, j} :=
  thm3_4_second_proved μ X E hX hE hXm hEm hind i j hij hd

/-- Theorem 3.4(1), third order (7): for pairwise distinct `i, j, k`, `T_ijk^chem = -M_ijk + r̄_i M_jk + r̄_j M_ik + r̄_k M_ij - 2 r̄_i r̄_j r̄_k`. -/
theorem thm3_4_third {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ι → ℝ) (hX : Binary X) (hXm : Measurable X) (i j k : ι) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    central3 μ X i j k = -zeros μ X {i, j, k} + zeros μ X {i} * zeros μ X {j, k} + zeros μ X {j} * zeros μ X {i, k} + zeros μ X {k} * zeros μ X {i, j} -
        2 * zeros μ X {i} * zeros μ X {j} * zeros μ X {k} :=
  thm3_4_third_proved μ X hX hXm i j k hij hik hjk

/-- Theorem 3.4(1): with no chemical modification (`X = 0` almost surely), `M_S^chem = 1` and `p^chem = C^chem = T^chem = 0`. The background does not occur
here, so its correlations do not matter. -/
theorem thm3_4_zero_signal {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ι → ℝ) (h : ∀ᵐ ω ∂μ, ∀ i, X ω i = 0) (S : Finset ι) (i j k : ι) :
    zeros μ X S = 1 ∧ meanOf μ X i = 0 ∧ covariance (fun ω => X ω i) (fun ω => X ω j) μ = 0 ∧ central3 μ X i j k = 0 :=
  thm3_4_zero_signal_proved μ X h S i j k

/-- Theorem 3.4(2)(a): with pre-RT background errors independent across sites, Theorem 3.1 holds on the observed calls. -/
theorem thm3_4_pre_rt_independent (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (k q e : Fin L → ℝ)
    (hk : ∀ i, 0 ≤ k i) (hq : ∀ i, 0 < q i ∧ q i ≤ 1) (he : ∀ i, 0 ≤ e i ∧ e i ≤ 1) :
    ∃ S : Matrix (Fin L) (Fin L) ℝ, InFdnn (bernCap fun i => condE (obsPreMass ν k q e) Finset.univ fun y => ind (y i)) S ∧
        ∀ i j, i ≠ j → S i j = condCov (obsPreMass ν k q e) Finset.univ i j :=
  thm3_4_pre_rt_independent_proved ν k q e hk hq he

/-- **Theorem 3.4(2), the law of the treated reads with a background before reverse transcription.** Let `X` and `E` be independent with the laws `ρX` and `ρE`,
and let a treated read survive with probability `∏ q_l ^ Y_l`, `Y = max(X, E)`, `q_l ∈ (0, 1]`. Then `(X, E)` given survival has the law `preLaw` of the two
laws that are each conditioned on their own survival. -/
theorem thm3_4_pre_law (ρX ρE : (Fin L → Bool) → ℝ) (q : Fin L → ℝ) (hX : ∀ x, 0 ≤ ρX x) (hX1 : ∑ x, ρX x = 1)
    (hE : ∀ e, 0 ≤ ρE e) (hE1 : ∑ e, ρE e = 1) (hq : ∀ l, 0 < q l ∧ q l ≤ 1) :
    ((∀ x, 0 ≤ survivorLaw q ρX x) ∧ ∑ x, survivorLaw q ρX x = 1) ∧ ((∀ e, 0 ≤ survivorLaw q ρE e) ∧ ∑ e, survivorLaw q ρE e = 1) ∧
      ∀ x e, preLaw (survivorLaw q ρX) (survivorLaw q ρE) q (x, e) = ρX x * ρE e * readThrough q (fun l => x l || e l) /
        ∑ xe : (Fin L → Bool) × (Fin L → Bool), ρX xe.1 * ρE xe.2 * readThrough q fun l => xe.1 l || xe.2 l :=
  thm3_4_pre_law_proved ρX ρE q hX hX1 hE hE1 hq

/-- Theorem 3.4(2)(b), bound (8) for `q_l ∈ (0, 1]`: `d_TV ≤ 1 - 1/E_ind[Ψ] ≤ E_ind[∏(1 + (1-q)/q X E) - 1]`. -/
theorem thm3_4_tv_bound (πX πE : (Fin L → Bool) → ℝ) (q : Fin L → ℝ) (hX : ∀ x, 0 ≤ πX x) (hX1 : ∑ x, πX x = 1) (hE : ∀ e, 0 ≤ πE e) (hE1 : ∑ e, πE e = 1)
    (hq : ∀ l, 0 < q l ∧ q l ≤ 1) :
    tvPre πX πE q ≤ 1 - 1 / (∑ xe : (Fin L → Bool) × (Fin L → Bool), πX xe.1 * πE xe.2 * psiCoupling q xe.1 xe.2) ∧
      1 - 1 / (∑ xe : (Fin L → Bool) × (Fin L → Bool), πX xe.1 * πE xe.2 * psiCoupling q xe.1 xe.2) ≤
        ∑ xe : (Fin L → Bool) × (Fin L → Bool), πX xe.1 * πE xe.2 * ((∏ l, (1 + (1 - q l) / q l * ind (xe.1 l) * ind (xe.2 l))) - 1) :=
  thm3_4_tv_bound_proved πX πE q hX hX1 hE hE1 hq

/-- **Theorem 3.4(2)(b), the first-order form of (8).** With `a_l = (1 - q_l) / q_l`, the last term of (8) is the sum of `a_l P(X_l = 1) P(E_l = 1)` over the
sites plus the terms of all site sets `T` with at least two sites. The first sum is a lower bound, and the rest is at most `∏ q_l⁻¹` times the probability of at
least two adducts on the molecule. The rest is small if this product is small, that is if two adducts on one molecule are rare enough. The background may be
correlated in any way. All probabilities belong to the independent reference laws: adducts conditioned on their own survival, and background errors conditioned
on theirs. They are not the marginals of the surviving treated reads. -/
theorem thm3_4_first_order (πX πE : (Fin L → Bool) → ℝ) (q : Fin L → ℝ) (hX : ∀ x, 0 ≤ πX x) (hX1 : ∑ x, πX x = 1)
    (hE : ∀ e, 0 ≤ πE e) (hE1 : ∑ e, πE e = 1) (hq : ∀ l, 0 < q l ∧ q l ≤ 1) :
    let B := ∑ xe : (Fin L → Bool) × (Fin L → Bool),
      πX xe.1 * πE xe.2 * ((∏ l, (1 + (1 - q l) / q l * ind (xe.1 l) * ind (xe.2 l))) - 1)
    B = (∑ l, (1 - q l) / q l * lawOnes πX {l} * lawOnes πE {l}) + ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin L) => 2 ≤ T.card),
          (∏ l ∈ T, (1 - q l) / q l) * lawOnes πX T * lawOnes πE T ∧ (∑ l, (1 - q l) / q l * lawOnes πX {l} * lawOnes πE {l}) ≤ B ∧
      B - (∑ l, (1 - q l) / q l * lawOnes πX {l} * lawOnes πE {l}) ≤ (∏ l, (q l)⁻¹) * massOf πX (atLeast Finset.univ 2) :=
  thm3_4_first_order_proved πX πE q hX hX1 hE hE1 hq

/-- Theorem 3.4(2)(b), bounds (9) and (10): the background-inverted covariance computed from the pre-RT law differs from the true chemical covariance by at most
the displayed denominator-propagated multiples of `d_TV`, if the untreated zero probability of the two sites is positive; clipping the singleton ratios to `[0,
1]` removes the quadratic term. The true chemical covariance is that of the adducts conditioned on their own survival, the reference law `πX`, as in the proof in
the paper. It is not that of the adducts among the surviving treated reads. -/
theorem thm3_4_cov_perturbation (πX πE : (Fin L → Bool) → ℝ) (q : Fin L → ℝ)
    (hX : ∀ x, 0 ≤ πX x) (hX1 : ∑ x, πX x = 1) (hE : ∀ e, 0 ≤ πE e) (hE1 : ∑ e, πE e = 1)
    (hq : ∀ l, 0 < q l ∧ q l ≤ 1) (i j : Fin L) (hij : i ≠ j) (h00 : 0 < lawZeros πE {i, j}) :
    |(preZeros πX πE q {i, j} / lawZeros πE {i, j} - preZeros πX πE q {i} / lawZeros πE {i} * (preZeros πX πE q {j} / lawZeros πE {j})) -
        (lawZeros πX {i, j} - lawZeros πX {i} * lawZeros πX {j})| ≤ tvPre πX πE q * (1 / lawZeros πE {i, j} + 1 / lawZeros πE {i} + 1 / lawZeros πE {j}) +
        tvPre πX πE q ^ 2 / (lawZeros πE {i} * lawZeros πE {j}) ∧ tvPre πX πE q * (1 / lawZeros πE {i, j} + 1 / lawZeros πE {i} + 1 / lawZeros πE {j}) +
        tvPre πX πE q ^ 2 / (lawZeros πE {i} * lawZeros πE {j}) ≤ 3 * tvPre πX πE q / lawZeros πE {i, j} +
        tvPre πX πE q ^ 2 / (lawZeros πE {i} * lawZeros πE {j}) ∧ |(preZeros πX πE q {i, j} / lawZeros πE {i, j} -
          max 0 (min 1 (preZeros πX πE q {i} / lawZeros πE {i})) * max 0 (min 1 (preZeros πX πE q {j} / lawZeros πE {j}))) -
        (lawZeros πX {i, j} - lawZeros πX {i} * lawZeros πX {j})| ≤ tvPre πX πE q * (1 / lawZeros πE {i, j} + 1 / lawZeros πE {i} + 1 / lawZeros πE {j}) ∧
    tvPre πX πE q * (1 / lawZeros πE {i, j} + 1 / lawZeros πE {i} + 1 / lawZeros πE {j}) ≤ 3 * tvPre πX πE q / lawZeros πE {i, j} :=
  thm3_4_cov_perturbation_proved πX πE q hX hX1 hE hE1 hq i j hij h00

/-! ## Theorem 3.5 -/

/-- Theorem 3.5(1): the exact covariance of two sites of a fixed-dose rigid RNA (independent Bernoulli sites) among the reads with at least two mutations. -/
theorem thm3_5_formula (p : Fin L → ℝ) (hp : ∀ l, 0 ≤ p l ∧ p l ≤ 1) (i j : Fin L) (hij : i ≠ j) (hpos : 0 < massOf (prodBern p) (atLeast Finset.univ 2)) :
    condCov (prodBern p) (atLeast Finset.univ 2) i j = p i * p j / massOf (prodBern p) (atLeast Finset.univ 2) ^ 2 *
        (massOf (prodBern p) (atLeast Finset.univ 2) - massOf (prodBern p) (atLeast (Finset.univ.erase i) 1) *
            massOf (prodBern p) (atLeast (Finset.univ.erase j) 1)) :=
  thm3_5_formula_proved p i j hij hpos

/-- Theorem 3.5(1): the bracket equals `(1 - p_i)(1 - p_j)[q₀(1 - q₀) - q₁]`. -/
theorem thm3_5_bracket (p : Fin L → ℝ) (hp : ∀ l, 0 ≤ p l ∧ p l ≤ 1) (i j : Fin L) (hij : i ≠ j) :
    massOf (prodBern p) (atLeast Finset.univ 2) - massOf (prodBern p) (atLeast (Finset.univ.erase i) 1) *
          massOf (prodBern p) (atLeast (Finset.univ.erase j) 1) = (1 - p i) * (1 - p j) * ((∏ l ∈ (Finset.univ.erase i).erase j, (1 - p l)) *
            (1 - ∏ l ∈ (Finset.univ.erase i).erase j, (1 - p l)) - ∑ l ∈ (Finset.univ.erase i).erase j,
            p l * ∏ m ∈ ((Finset.univ.erase i).erase j).erase l, (1 - p m)) :=
  thm3_5_bracket_proved p i j hij

/-- Theorem 3.5(1): strictly negative covariance for every `L ≥ 3` with interior rates. -/
theorem thm3_5_strict_neg (hL : 3 ≤ L) (p : Fin L → ℝ) (hp : ∀ l, 0 < p l ∧ p l < 1) (i j : Fin L) (hij : i ≠ j) :
    condCov (prodBern p) (atLeast Finset.univ 2) i j < 0 :=
  thm3_5_strict_neg_proved hL p hp i j hij

/-- Theorem 3.5(1), the Poisson limit: uniformly over positive rate vectors with total `λ` and every rate at most `η`, `Cov(X_i, X_j | M_all ≥ 2) / (p_i p_j)`
is within `ε` of `e^{-λ}(1 - λ - e^{-λ}) / (1 - (1 + λ)e^{-λ})²`, which is negative. -/
theorem thm3_5_poisson_limit (lam : ℝ) (hlam : 0 < lam) (ε : ℝ) (hε : 0 < ε) :
    Real.exp (-lam) * (1 - lam - Real.exp (-lam)) / (1 - (1 + lam) * Real.exp (-lam)) ^ 2 < 0 ∧
    ∃ η : ℝ, 0 < η ∧ ∀ (n : ℕ) (p : Fin n → ℝ), (∀ l, 0 < p l ∧ p l ≤ η) → ∑ l, p l = lam →
      ∀ i j : Fin n, i ≠ j → |condCov (prodBern p) (atLeast Finset.univ 2) i j / (p i * p j) - Real.exp (-lam) * (1 - lam - Real.exp (-lam)) /
            (1 - (1 + lam) * Real.exp (-lam)) ^ 2| ≤ ε :=
  thm3_5_poisson_limit_proved lam hlam ε hε

/-- Theorem 3.5(1), the diffuse small-rate asymptotic: `Cov(X_i, X_j | M_all ≥ 2) ∼ -2 p_i p_j/λ²` as `λ → 0` with `max_l p_l / λ → 0`. -/
theorem thm3_5_diffuse_limit (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ (n : ℕ) (p : Fin n → ℝ), (∀ l, 0 < p l) → ∑ l, p l ≤ η → (∀ l, p l ≤ η * ∑ m, p m) → ∀ i j : Fin n, i ≠ j →
        |condCov (prodBern p) (atLeast Finset.univ 2) i j * (∑ m, p m) ^ 2 / (p i * p j) + 2| ≤ ε :=
  thm3_5_diffuse_limit_proved ε hε

/-- Theorem 3.5(1): for `L = 3` equal rates the limit is `-1/9` (not `-2 p_i p_j / λ² = -2/9`). -/
theorem thm3_5_three_equal_limit :
    Tendsto (fun t : ℝ => condCov (prodBern fun _ : Fin 3 => t) (atLeast Finset.univ 2) 0 1) (𝓝[>] 0) (𝓝 (-1 / 9)) :=
  thm3_5_three_equal_limit_proved

/-- Theorem 3.5(1), caveat (i): with only two sites the covariance is `0`. -/
theorem thm3_5_two_sites (p : Fin 2 → ℝ) (hp : ∀ l, 0 < p l ∧ p l ≤ 1) :
    condCov (prodBern p) (atLeast Finset.univ 2) 0 1 = 0 :=
  thm3_5_two_sites_proved p hp

/-- **Theorem 3.5(1), caveat (ii).** A spread of the dose can reverse the sign: there are a rigid RNA with four reactive sites and a dose law for which the
covariance of two sites among the reads with at least two mutations is positive. The proof takes equal rates and two dose values. (At a fixed dose the
covariance is negative, `thm3_5_strict_neg`.) -/
theorem thm3_5_dose_spread_reverses :
    ∃ (ν : Measure ℝ≥0) (k : Fin 4 → ℝ), IsProbabilityMeasure ν ∧ (∀ i, 0 < k i) ∧ 0 < condCov (survMass ν k 1) (atLeast Finset.univ 2) 0 1 :=
  thm3_5_dose_spread_reverses_proved

/-- Theorem 3.5(2): `M_{-ij} ≥ m₀` implies `M_all ≥ m₀`, so the event is observable in the left-truncated archive. -/
theorem thm3_5_observable (i j : Fin L) (m₀ : ℕ) :
    atLeast ((Finset.univ.erase i).erase j) m₀ ⊆ atLeast Finset.univ m₀ :=
  thm3_5_observable_proved i j m₀

/-- Theorem 3.5(2): for `m₀ = 2`, `{M_{-ij} ≥ 2}` is the disjoint union of `{M_all ≥ 4}`, `{M_all = 3, X_i + X_j ≤ 1}` and `{M_all = 2, X_i = X_j = 0}`. -/
theorem thm3_5_decomposition (i j : Fin L) (hij : i ≠ j) :
    atLeast ((Finset.univ.erase i).erase j) 2 = atLeast Finset.univ 4 ∪ (Finset.univ.filter fun x => hits x Finset.univ = 3 ∧ hits x {i, j} ≤ 1) ∪
          (Finset.univ.filter fun x => hits x Finset.univ = 2 ∧ x i = false ∧ x j = false) ∧ Disjoint (atLeast Finset.univ 4)
        (Finset.univ.filter fun x => hits x Finset.univ = 3 ∧ hits x {i, j} ≤ 1) ∧ Disjoint (atLeast Finset.univ 4 ∪
          (Finset.univ.filter fun x => hits x Finset.univ = 3 ∧ hits x {i, j} ≤ 1))
        (Finset.univ.filter fun x => hits x Finset.univ = 2 ∧ x i = false ∧ x j = false) :=
  thm3_5_decomposition_proved i j hij

/-- **Theorem 3.1 (its proof) and equation (11) of Theorem 3.5(3)(a).** For an event `A` of positive probability that does not look at the sites `i` and `j`,
the dose law given `A` and survival is a probability measure, and the covariance of `X_i` and `X_j` is the covariance of the two response curves `r̃_i(D)` and
`r̃_j(D)` under it. With `A` = all reads this is the identity in the proof of Theorem 3.1, with `A = {M_{-ij} ≥ m₀}` it is (11). -/
theorem thm3_5_dose_identity (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (k q : Fin L → ℝ) (hk : ∀ i, 0 ≤ k i)
    (hq : ∀ i, 0 < q i ∧ q i ≤ 1) (i j : Fin L) (hij : i ≠ j) (A : Finset (Fin L → Bool))
    (hA : ∀ x y : Fin L → Bool, (∀ l, l ≠ i → l ≠ j → x l = y l) → (x ∈ A ↔ y ∈ A)) (hpos : 0 < massOf (survMass ν k q) A) :
    IsProbabilityMeasure (doseGiven ν (survWeight k q) A) ∧ condCov (survMass ν k q) A i j = covariance (fun d => thinRate (q i) (adductProb k i d))
        (fun d => thinRate (q j) (adductProb k j d)) (doseGiven ν (survWeight k q) A) :=
  thm3_5_dose_identity_proved ν k q hk hq i j hij A hA hpos

/-- Theorem 3.5(3)(a), general form: under `H₀`, conditioning on any event of positive probability that does not look at the focal sites `i, j` (e.g. `m₀ ≤
M_{-ij}`, or `m₀ ≤ M_{-ij} ≤ M_max - 2`) leaves `Cov(X_i, X_j | event, S = 1) ≥ 0`. -/
theorem thm3_5_l2o_general (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (k q : Fin L → ℝ)
    (hk : ∀ i, 0 ≤ k i) (hq : ∀ i, 0 < q i ∧ q i ≤ 1) (i j : Fin L) (hij : i ≠ j) (A : Finset (Fin L → Bool))
    (hA : ∀ x y : Fin L → Bool, (∀ l, l ≠ i → l ≠ j → x l = y l) → (x ∈ A ↔ y ∈ A)) (hpos : 0 < massOf (survMass ν k q) A) :
    0 ≤ condCov (survMass ν k q) A i j :=
  thm3_5_l2o_general_proved ν k q hk hq i j hij A hA hpos

/-- Theorem 3.5(3)(a): under `H₀` the leave-two-out covariance `C_ij^L2O` is nonnegative, if the event has positive probability. -/
theorem thm3_5_l2o (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (k q : Fin L → ℝ)
    (hk : ∀ i, 0 ≤ k i) (hq : ∀ i, 0 < q i ∧ q i ≤ 1) (i j : Fin L) (hij : i ≠ j) (m₀ : ℕ)
    (hpos : 0 < massOf (survMass ν k q) (atLeast ((Finset.univ.erase i).erase j) m₀)) :
    0 ≤ condCov (survMass ν k q) (atLeast ((Finset.univ.erase i).erase j) m₀) i j :=
  thm3_5_l2o_proved ν k q hk hq i j hij m₀ hpos

/-- **Theorem 3.5(3)(b), the same identity for the observed calls,** first for a background before reverse transcription, then for one after it. The event has
positive probability, and the background has independent sites. The response curves are those of the paper. -/
theorem thm3_5_dose_identity_observed (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (k q e : Fin L → ℝ) (hk : ∀ i, 0 ≤ k i)
    (hq : ∀ i, 0 < q i ∧ q i ≤ 1) (he : ∀ i, 0 ≤ e i ∧ e i ≤ 1) (i j : Fin L) (hij : i ≠ j) (A : Finset (Fin L → Bool))
    (hA : ∀ x y : Fin L → Bool, (∀ l, l ≠ i → l ≠ j → x l = y l) → (x ∈ A ↔ y ∈ A)) :
    (0 < massOf (obsPreMass ν k q e) A → IsProbabilityMeasure (doseGiven ν (obsPreWeight k q e) A) ∧ condCov (obsPreMass ν k q e) A i j =
          covariance (fun d : ℝ≥0 => thinRate (q i) (1 - (1 - e i) * Real.exp (-(k i * d))))
            (fun d : ℝ≥0 => thinRate (q j) (1 - (1 - e j) * Real.exp (-(k j * d)))) (doseGiven ν (obsPreWeight k q e) A)) ∧
    (0 < massOf (obsPostMass ν k q e) A → IsProbabilityMeasure (doseGiven ν (obsPostWeight k q e) A) ∧ condCov (obsPostMass ν k q e) A i j =
          covariance (fun d => e i + (1 - e i) * thinRate (q i) (adductProb k i d))
            (fun d => e j + (1 - e j) * thinRate (q j) (adductProb k j d)) (doseGiven ν (obsPostWeight k q e) A)) :=
  thm3_5_dose_identity_observed_proved ν k q e hk hq he i j hij A hA

/-- Theorem 3.5(3)(b), background before reverse transcription: under `H₀` with a background of independent sites, the leave-two-out covariance of the observed
calls is nonnegative for every event of positive probability that does not look at the sites `i, j`. -/
theorem thm3_5_l2o_observed_pre (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (k q e : Fin L → ℝ)
    (hk : ∀ i, 0 ≤ k i) (hq : ∀ i, 0 < q i ∧ q i ≤ 1) (he : ∀ i, 0 ≤ e i ∧ e i ≤ 1) (i j : Fin L) (hij : i ≠ j) (A : Finset (Fin L → Bool))
    (hA : ∀ x y : Fin L → Bool, (∀ l, l ≠ i → l ≠ j → x l = y l) → (x ∈ A ↔ y ∈ A)) (hpos : 0 < massOf (obsPreMass ν k q e) A) :
    0 ≤ condCov (obsPreMass ν k q e) A i j :=
  thm3_5_l2o_observed_pre_proved ν k q e hk hq he i j hij A hA hpos

/-- Theorem 3.5(3)(b), background after reverse transcription: the same statement. -/
theorem thm3_5_l2o_observed_post (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (k q e : Fin L → ℝ)
    (hk : ∀ i, 0 ≤ k i) (hq : ∀ i, 0 < q i ∧ q i ≤ 1) (he : ∀ i, 0 ≤ e i ∧ e i ≤ 1) (i j : Fin L) (hij : i ≠ j) (A : Finset (Fin L → Bool))
    (hA : ∀ x y : Fin L → Bool, (∀ l, l ≠ i → l ≠ j → x l = y l) → (x ∈ A ↔ y ∈ A)) (hpos : 0 < massOf (obsPostMass ν k q e) A) :
    0 ≤ condCov (obsPostMass ν k q e) A i j :=
  thm3_5_l2o_observed_post_proved ν k q e hk hq he i j hij A hA hpos

/-- **Theorem 3.5(3)(b), independent background sites are not enough.** There is a joint law `J` of `(X, E)` on four sites, in which the sites of `X` are
independent (a rigid RNA at a fixed dose, every read survives) and the sites of `E` are independent too, but `E` depends on `X`, and the leave-two-out
covariance of the observed calls with `m₀ = 2` is negative. -/
theorem thm3_5_dependent_background :
    ∃ (J : (Fin 4 → Bool) × (Fin 4 → Bool) → ℝ) (p e : Fin 4 → ℝ), (∀ xe, 0 ≤ J xe) ∧ (∀ i, 0 < p i ∧ p i < 1) ∧ (∀ i, 0 ≤ e i ∧ e i ≤ 1) ∧
      (∀ x, ∑ b, J (x, b) = prodBern p x) ∧ (∀ b, ∑ x, J (x, b) = prodBern e b) ∧ condCov (maskedLaw J) (atLeast ((Finset.univ.erase 0).erase 1) 2) 0 1 < 0 :=
  thm3_5_dependent_background_proved

/-- Theorem 3.5(3): at fixed dose with rates in `(0, 1)` an inclusive upper cap `M_all ≤ M_max` with `m₀ + 1 ≤ M_max < L` re-couples the focal pair and makes
its covariance strictly negative. -/
theorem thm3_5_inclusive_cap (p : Fin L → ℝ) (hp : ∀ l, 0 < p l ∧ p l < 1) (i j : Fin L)
    (hij : i ≠ j) (m₀ Mmax : ℕ) (hm₀ : m₀ + 2 ≤ L) (h₁ : m₀ + 1 ≤ Mmax) (h₂ : Mmax < L) :
    condCov (prodBern p) (Finset.univ.filter fun x => m₀ ≤ hits x ((Finset.univ.erase i).erase j) ∧ hits x Finset.univ ≤ Mmax) i j < 0 :=
  thm3_5_inclusive_cap_proved p hp i j hij m₀ Mmax hm₀ h₁ h₂

/-- Theorem 3.5(3): at the degenerate boundary `M_max = m₀ ≤ L - 2`, for rates in `(0, 1)`, the event has positive probability and the covariance is `0`. -/
theorem thm3_5_inclusive_cap_boundary (p : Fin L → ℝ) (hp : ∀ l, 0 < p l ∧ p l < 1) (i j : Fin L) (hij : i ≠ j) (m₀ : ℕ) (hm₀ : m₀ + 2 ≤ L) :
    0 < massOf (prodBern p) (Finset.univ.filter fun x => m₀ ≤ hits x ((Finset.univ.erase i).erase j) ∧ hits x Finset.univ ≤ m₀) ∧
      condCov (prodBern p) (Finset.univ.filter fun x => m₀ ≤ hits x ((Finset.univ.erase i).erase j) ∧ hits x Finset.univ ≤ m₀) i j = 0 :=
  thm3_5_inclusive_cap_boundary_proved p hp i j hij m₀ hm₀

/-- **Theorem 3.5(3), dose dispersion under an inclusive cap.** For `L = 3`, `m₀ = 0` and `M_max = 2` there are a rigid RNA and a dose law with a positive
covariance of two sites. The proof takes two dose values. (At a fixed dose the covariance is negative, `thm3_5_inclusive_cap`.) -/
theorem thm3_5_inclusive_cap_positive :
    ∃ (ν : Measure ℝ≥0) (k : Fin 3 → ℝ), IsProbabilityMeasure ν ∧ (∀ i, 0 < k i) ∧ 0 < condCov (survMass ν k 1) (Finset.univ.filter fun x =>
        0 ≤ hits x ((Finset.univ.erase 0).erase 1) ∧ hits x Finset.univ ≤ 2) 0 1 :=
  thm3_5_inclusive_cap_positive_proved

/-! ## Theorem 3.7 -/

/-- Theorem 3.7: with zero-dose atom `a = ν{0} < 1`, `𝓛_ν` is continuous and strictly decreasing on `[0, ∞)`, `𝓛_ν(0) = 1`, `𝓛_ν(s) → a`, and it maps `[0, ∞)`
onto `(a, 1]` bijectively with strictly decreasing inverse `ψ`. -/
theorem thm3_7_laplace (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (ha : ν {0} < 1) :
    StrictAntiOn (laplace ν) (Set.Ici 0) ∧ ContinuousOn (laplace ν) (Set.Ici 0) ∧ laplace ν 0 = 1 ∧ Tendsto (laplace ν) atTop (𝓝 (ν.real {0})) ∧
      Set.BijOn (laplace ν) (Set.Ici 0) (Set.Ioc (ν.real {0}) 1) ∧ StrictAntiOn (Function.invFunOn (laplace ν) (Set.Ici 0)) (Set.Ioc (ν.real {0}) 1) :=
  thm3_7_laplace_proved ν ha

/-- Theorem 3.7, the degenerate case `ν = δ₀` at `q = 1`: `M_S^chem = 1` for every `S`. -/
theorem thm3_7_degenerate (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (ha : ν {0} = 1) (k : Fin L → ℝ) (hk : ∀ i, 0 ≤ k i) (S : Finset (Fin L)) :
    mChem ν k 1 S = 1 :=
  thm3_7_degenerate_proved ν ha k S

/-- Theorem 3.7(1), the Laplace-frailty identity at `q_i = 1` for `ν{0} < 1`: `M_S^chem = 𝓛_ν(∑_{i ∈ S} k_i) = 𝓛_ν(∑_{i ∈ S} ψ(M_i^chem))`. -/
theorem thm3_7_frailty (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (ha : ν {0} < 1) (k : Fin L → ℝ) (hk : ∀ i, 0 ≤ k i) (S : Finset (Fin L)) :
    mChem ν k 1 S = laplace ν (∑ i ∈ S, k i) ∧ mChem ν k 1 S = laplace ν (∑ i ∈ S, Function.invFunOn (laplace ν) (Set.Ici 0) (mChem ν k 1 {i})) :=
  thm3_7_frailty_proved ν ha k hk S

/-- Theorem 3.7(2), isoreactivity monotonicity at `q = 1`, for `i₁ ≠ i₂` and `j₁ ≠ j₂`: if `M_{i₁} ≤ M_{j₁}` and `M_{i₂} ≤ M_{j₂}`, then `M_{i₁i₂} ≤ M_{j₁j₂}`. -/
theorem thm3_7_isoreactivity (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (k : Fin L → ℝ) (hk : ∀ i, 0 ≤ k i) (i₁ i₂ j₁ j₂ : Fin L) (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂)
    (h₁ : mChem ν k 1 {i₁} ≤ mChem ν k 1 {j₁}) (h₂ : mChem ν k 1 {i₂} ≤ mChem ν k 1 {j₂}) :
    mChem ν k 1 {i₁, i₂} ≤ mChem ν k 1 {j₁, j₂} :=
  thm3_7_isoreactivity_proved ν k hk i₁ i₂ j₁ j₂ hi hj h₁ h₂

/-- Theorem 3.7(2) at `q = 1`: if `M_{j₁j₂} = M_{j₁} M_{j₂}` for one reactive pair then `ν` is a point mass and `C_{i₁i₂}^chem = 0` for all `i₁ ≠ i₂`. -/
theorem thm3_7_point_mass (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (k : Fin L → ℝ)
    (hk : ∀ i, 0 ≤ k i) (j₁ j₂ : Fin L) (hj : j₁ ≠ j₂) (h₁ : mChem ν k 1 {j₁} < 1) (h₂ : mChem ν k 1 {j₂} < 1)
    (heq : mChem ν k 1 {j₁, j₂} = mChem ν k 1 {j₁} * mChem ν k 1 {j₂}) :
    (∃ d₀ : ℝ≥0, ν = Measure.dirac d₀) ∧ ∀ i₁ i₂, i₁ ≠ i₂ → cChem ν k 1 i₁ i₂ = 0 :=
  thm3_7_point_mass_proved ν k hk j₁ j₂ hj h₁ h₂ heq

/-- **Theorem 3.7(2), membership.** At `q = 1` the survival function `S ↦ M_S^chem` of a rigid RNA lies in the family `K_dose`. -/
theorem thm3_7_member (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (k : Fin L → ℝ) (hk : ∀ i, 0 ≤ k i) : InKdose (mChem ν k 1) :=
  thm3_7_member_proved ν k hk

/-- **Theorem 3.7(2), localized unfolding leaves the family.** A survival function with a positive covariance of one pair and a zero covariance of a second,
reactive pair is not in `K_dose`. -/
theorem thm3_7_exit (M : Finset (Fin L) → ℝ) (i₁ i₂ j₁ j₂ : Fin L) (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂)
    (hA : M {i₁} * M {i₂} < M {i₁, i₂}) (h₁ : M {j₁} < 1) (h₂ : M {j₂} < 1) (hB : M {j₁, j₂} = M {j₁} * M {j₂}) :
    ¬ InKdose M :=
  thm3_7_exit_proved M i₁ i₂ j₁ j₂ hi hj hA h₁ h₂ hB

/-- Theorem 3.7(3), the finite-RT-dropoff envelope for `k, d ≥ 0` and `q ∈ (0, 1]`: `1 - r̃ = e^{-kd} / [1 - (1 - q)(1 - e^{-kd})]` and `0 ≤ (1 - r̃)/e^{-kd} -
1 ≤ (1 - q) r / q`. -/
theorem thm3_7_envelope (k q d : ℝ) (hk : 0 ≤ k) (hd : 0 ≤ d) (hq : 0 < q ∧ q ≤ 1) :
    1 - q * (1 - Real.exp (-(k * d))) / (1 - (1 - q) * (1 - Real.exp (-(k * d)))) = Real.exp (-(k * d)) / (1 - (1 - q) * (1 - Real.exp (-(k * d)))) ∧
      0 ≤ (1 - q * (1 - Real.exp (-(k * d))) / (1 - (1 - q) * (1 - Real.exp (-(k * d))))) / Real.exp (-(k * d)) - 1 ∧
      (1 - q * (1 - Real.exp (-(k * d))) / (1 - (1 - q) * (1 - Real.exp (-(k * d))))) / Real.exp (-(k * d)) - 1 ≤ (1 - q) * (1 - Real.exp (-(k * d))) / q :=
  thm3_7_envelope_proved k q d hk hd hq

/-- Theorem 3.7(3), dose-grid discretization: moving every dose to a node within `Δ/2` (the nearest node of a uniform grid of spacing `Δ`) changes `𝓛_ν(k)` by
at most `k Δ / 2`. -/
theorem thm3_7_dose_grid (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (g : ℝ≥0 → ℝ≥0)
    (hg : Measurable g) (Δ : ℝ) (hgΔ : ∀ d, |(g d : ℝ) - d| ≤ Δ / 2) (k : ℝ) (hk : 0 ≤ k) :
    |laplace ν k - laplace (ν.map g) k| ≤ k * Δ / 2 :=
  thm3_7_dose_grid_proved ν g hg Δ hgΔ k hk

/-- The nearest node of the uniform grid `Δ ℕ` lies within `Δ / 2`. -/
theorem thm3_7_uniform_grid (Δ : ℝ) (hΔ : 0 < Δ) (d : ℝ) (hd : 0 ≤ d) :
    0 ≤ Δ * round (d / Δ) ∧ |Δ * round (d / Δ) - d| ≤ Δ / 2 :=
  thm3_7_uniform_grid_proved Δ hΔ d hd

/-- **Theorem 3.7(3), the finite dose grid.** A dose law on `[0, d_max]` is replaced by one on the nodes `0, Δ, …, N Δ`, where the last node is at least `d_max
- Δ / 2`. Then `|𝓛_ν(k) - 𝓛_grid(k)| ≤ k Δ / 2` for all `k ≥ 0` at once. -/
theorem thm3_7_finite_grid (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (Δ dmax : ℝ) (hΔ : 0 < Δ)
    (hν : ∀ᵐ d : ℝ≥0 ∂ν, (d : ℝ) ≤ dmax) (N : ℕ) (hN : dmax ≤ (N + 1 / 2) * Δ) :
    ∃ ν' : Measure ℝ≥0, IsProbabilityMeasure ν' ∧ (∀ᵐ d : ℝ≥0 ∂ν', ∃ n : ℕ, n ≤ N ∧ (d : ℝ) = n * Δ) ∧
      ∀ k : ℝ, 0 ≤ k → |laplace ν k - laplace ν' k| ≤ k * Δ / 2 :=
  thm3_7_finite_grid_proved ν Δ dmax hΔ hν N hN

/-- Theorem 3.7(3), rate-grid discretization: moving every rate of a nonnegative rate mixture `ρ` to a node within `Δ/2` changes `∫ e^{-k d} dρ(k)` by at most
`d_max Δ / 2` for `0 ≤ d ≤ d_max`. -/
theorem thm3_7_rate_grid (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (hρ : ∀ᵐ k ∂ρ, 0 ≤ k) (g : ℝ → ℝ) (hg : Measurable g) (hg0 : ∀ k, 0 ≤ k → 0 ≤ g k) (Δ : ℝ)
    (hgΔ : ∀ k, |g k - k| ≤ Δ / 2) (d dmax : ℝ) (hd : 0 ≤ d) (hdmax : d ≤ dmax) :
    |(∫ k, Real.exp (-(k * d)) ∂ρ) - ∫ k, Real.exp (-(g k * d)) ∂ρ| ≤ dmax * Δ / 2 :=
  thm3_7_rate_grid_proved ρ hρ g hg hg0 Δ hgΔ d dmax hd hdmax

/-- **Theorem 3.7(3), the finite rate grid.** A mixture of rates in `[k_min, k_max]` is replaced by one on the nodes `k_min, k_min + Δ, …, k_min + N Δ`, where
the last node is at least `k_max - Δ / 2`. At every dose `d ≤ d_max` the error is at most `d_max Δ / 2`. -/
theorem thm3_7_finite_rate_grid (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (Δ kmin kmax : ℝ) (hΔ : 0 < Δ) (h0 : 0 ≤ kmin)
    (hρ : ∀ᵐ k ∂ρ, k ∈ Set.Icc kmin kmax) (N : ℕ) (hN : kmax ≤ kmin + (N + 1 / 2) * Δ) :
    ∃ ρ' : Measure ℝ, IsProbabilityMeasure ρ' ∧ (∀ᵐ k ∂ρ', ∃ n : ℕ, n ≤ N ∧ k = kmin + n * Δ) ∧ ∀ d dmax : ℝ, 0 ≤ d → d ≤ dmax →
        |(∫ k, Real.exp (-(k * d)) ∂ρ) - ∫ k, Real.exp (-(k * d)) ∂ρ'| ≤ dmax * Δ / 2 :=
  thm3_7_finite_rate_grid_proved ρ Δ kmin kmax hΔ h0 hρ N hN

/-! ## Theorem 3.8 -/

/-- Theorem 3.8: every feasible twin, with either sign, has the same mean profile and the same off-diagonal covariance matrix as the switch `(w, p^(1), p^(2))`.
-/
theorem thm3_8_twins (w w' s : ℝ) (p1 p2 : Fin L → ℝ) (hw : 0 < w ∧ w < 1) (hp1 : ∀ i, 0 < p1 i ∧ p1 i < 1) (hp2 : ∀ i, 0 < p2 i ∧ p2 i < 1)
    (hs : s = 1 ∨ s = -1) (h : IsTwin w w' s p1 p2) :
    (∀ i, condE (twoState w' (twinHigh w w' s p1 p2) (twinLow w w' s p1 p2)) Finset.univ (fun x => ind (x i)) =
        condE (twoState w p1 p2) Finset.univ (fun x => ind (x i))) ∧
      ∀ i j, i ≠ j → condCov (twoState w' (twinHigh w w' s p1 p2) (twinLow w w' s p1 p2)) Finset.univ i j = condCov (twoState w p1 p2) Finset.univ i j :=
  thm3_8_twins_proved w w' s p1 p2 hw h.1 hs

/-- Theorem 3.8: the label swap `w' = 1 - w`, `Δ' = -Δ` is the twin with the states exchanged. -/
theorem thm3_8_label_swap (w : ℝ) (p1 p2 : Fin L → ℝ) (hw : 0 < w ∧ w < 1) (hp1 : ∀ i, 0 < p1 i ∧ p1 i < 1) (hp2 : ∀ i, 0 < p2 i ∧ p2 i < 1) :
    twinHigh w (1 - w) (-1) p1 p2 = p2 ∧ twinLow w (1 - w) (-1) p1 p2 = p1 :=
  thm3_8_label_swap_proved w p1 p2 hw

/-- **Theorems 3.8 and 3.9, the cumulants of a switch.** With `Δ = p^(1) - p^(2)`, different sites have `C_ij = w (1 - w) Δ_i Δ_j` and `T_ijk = w (1 - w)(1 -
2w) Δ_i Δ_j Δ_k`. -/
theorem thm3_8_cumulants (w : ℝ) (p1 p2 : Fin L → ℝ) (hw : 0 < w ∧ w < 1) (hp1 : ∀ i, 0 ≤ p1 i ∧ p1 i ≤ 1) (hp2 : ∀ i, 0 ≤ p2 i ∧ p2 i ≤ 1) :
    (∀ i j, i ≠ j → condCov (twoState w p1 p2) Finset.univ i j = w * (1 - w) * (p1 i - p2 i) * (p1 j - p2 j)) ∧
      ∀ i j k, i ≠ j → i ≠ k → j ≠ k → condCum3 (twoState w p1 p2) Finset.univ i j k =
        w * (1 - w) * (1 - 2 * w) * (p1 i - p2 i) * (p1 j - p2 j) * (p1 k - p2 k) :=
  thm3_8_cumulants_proved w p1 p2

/-- Theorem 3.8: for strictly interior profiles the twins are valid profiles on a non-degenerate closed interval of `w'` around `w`, so the pairwise statistics
do not identify `w`. -/
theorem thm3_8_interval (w : ℝ) (p1 p2 : Fin L → ℝ) (hw : 0 < w ∧ w < 1) (hp1 : ∀ i, 0 < p1 i ∧ p1 i < 1) (hp2 : ∀ i, 0 < p2 i ∧ p2 i < 1) :
    ∃ wmin wmax : ℝ, wmin < w ∧ w < wmax ∧ ∀ w' ∈ Set.Icc wmin wmax, (0 < w' ∧ w' < 1) ∧ ∀ i, twinHigh w w' 1 p1 p2 i ∈ Set.Icc (0 : ℝ) 1 ∧
        twinLow w w' 1 p1 p2 i ∈ Set.Icc (0 : ℝ) 1 :=
  thm3_8_interval_proved w p1 p2 hw hp1 hp2

/-- **Theorem 3.8, the set of all twins.** For `w ∈ (0, 1)` and interior profiles with a contrast the feasible `w'` with the sign `+` are exactly a closed interval `[a, b]` with
`0 < a < w < b < 1`, and those with the sign `-` are exactly the reflected interval `[1 - b, 1 - a]`. A twin is a switch of the family in the paper. Other
switches with the same pair statistics may exist. -/
theorem thm3_8_all_twins (w : ℝ) (p1 p2 : Fin L → ℝ) (hw : 0 < w ∧ w < 1) (hp1 : ∀ i, 0 < p1 i ∧ p1 i < 1) (hp2 : ∀ i, 0 < p2 i ∧ p2 i < 1) (hne : p1 ≠ p2) :
    ∃ a b : ℝ, (0 < a ∧ a < w ∧ w < b ∧ b < 1) ∧ (∀ w', IsTwin w w' 1 p1 p2 ↔ w' ∈ Set.Icc a b) ∧ ∀ w', IsTwin w w' (-1) p1 p2 ↔ w' ∈ Set.Icc (1 - b) (1 - a) :=
  thm3_8_all_twins_proved w p1 p2 hw hp1 hp2 hne

/-- **Theorem 3.8 without a contrast.** If the two profiles are equal, every `w'` in `(0, 1)` is feasible, with both signs. -/
theorem thm3_8_no_contrast (w : ℝ) (hw : 0 < w ∧ w < 1) (p : Fin L → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1) (w' s : ℝ) :
    IsTwin w w' s p p ↔ 0 < w' ∧ w' < 1 :=
  thm3_8_no_contrast_proved w p hp w' s

/-- **Theorem 3.8, the conclusion.** For every switch with interior profiles there is a second switch with rates in `[0, 1]`, the same means and the same
covariances of all pairs, whose state fraction is neither `w` nor `1 - w` and whose log-odds have another magnitude. -/
theorem thm3_8_not_identified (w : ℝ) (p1 p2 : Fin L → ℝ) (hw : 0 < w ∧ w < 1) (hp1 : ∀ i, 0 < p1 i ∧ p1 i < 1) (hp2 : ∀ i, 0 < p2 i ∧ p2 i < 1) :
    ∃ (w' : ℝ) (p1' p2' : Fin L → ℝ), (0 < w' ∧ w' < 1) ∧ (∀ i, p1' i ∈ Set.Icc (0 : ℝ) 1 ∧ p2' i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i, condE (twoState w' p1' p2') Finset.univ (fun x => ind (x i)) = condE (twoState w p1 p2) Finset.univ (fun x => ind (x i))) ∧
      (∀ i j, i ≠ j → condCov (twoState w' p1' p2') Finset.univ i j = condCov (twoState w p1 p2) Finset.univ i j) ∧
      w' ≠ w ∧ w' ≠ 1 - w ∧ |Real.log (w' / (1 - w'))| ≠ |Real.log (w / (1 - w))| :=
  thm3_8_not_identified_proved w p1 p2 hw hp1 hp2

/-! ## Theorem 3.9 -/

/-- Theorem 3.9: for three pairwise disjoint blocks with nonzero projected contrasts, the bilinear bridge product is positive and `Γ = Q_ABC² / (Q_AB Q_AC Q_BC)
= (1 - 2w)² / (w(1 - w)) = 1/(w(1 - w)) - 4 ≥ 0`; `max(w, 1 - w) = (1 + √(Γ/(Γ + 4)))/2` and `|ln(w/(1 - w))| = 2 arsinh(√Γ / 2)`. -/
theorem thm3_9_occupancy (w : ℝ) (p1 p2 : Fin L → ℝ) (hw : 0 < w ∧ w < 1) (hp1 : ∀ i, 0 ≤ p1 i ∧ p1 i ≤ 1) (hp2 : ∀ i, 0 ≤ p2 i ∧ p2 i ≤ 1)
    (A B C : Finset (Fin L)) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) (wt : Fin L → ℝ) (hαA : ∑ i ∈ A, wt i * (p1 i - p2 i) ≠ 0)
    (hαB : ∑ i ∈ B, wt i * (p1 i - p2 i) ≠ 0) (hαC : ∑ i ∈ C, wt i * (p1 i - p2 i) ≠ 0) :
    0 < pooled2 A B wt (condCov (twoState w p1 p2) Finset.univ) * pooled2 A C wt (condCov (twoState w p1 p2) Finset.univ) *
          pooled2 B C wt (condCov (twoState w p1 p2) Finset.univ) ∧ pooled3 A B C wt (condCum3 (twoState w p1 p2) Finset.univ) ^ 2 /
          (pooled2 A B wt (condCov (twoState w p1 p2) Finset.univ) * pooled2 A C wt (condCov (twoState w p1 p2) Finset.univ) *
            pooled2 B C wt (condCov (twoState w p1 p2) Finset.univ)) = (1 - 2 * w) ^ 2 / (w * (1 - w)) ∧
      (1 - 2 * w) ^ 2 / (w * (1 - w)) = 1 / (w * (1 - w)) - 4 ∧ 0 ≤ (1 - 2 * w) ^ 2 / (w * (1 - w)) ∧
      max w (1 - w) = (1 + Real.sqrt ((1 - 2 * w) ^ 2 / (w * (1 - w)) / ((1 - 2 * w) ^ 2 / (w * (1 - w)) + 4))) / 2 ∧ |Real.log (w / (1 - w))| =
        2 * Real.arsinh (Real.sqrt ((1 - 2 * w) ^ 2 / (w * (1 - w))) / 2) :=
  thm3_9_occupancy_proved w p1 p2 hw A B C hAB hAC hBC wt hαA hαB hαC

/-- **Theorem 3.9, sample splitting.** The blocks and the weights are any function of `m` first reads, the pooled moments are computed on `n` other reads, and
all reads are independent with the law `π`. Given the first reads, the mean of the pooled plug-in third moment is `(n - 1)(n - 2) / n²` times its true value,
and the mean of a pooled plug-in covariance is `(n - 1) / n` times its true value, for the chosen blocks and weights. -/
theorem thm3_9_held_out (π : (Fin L → Bool) → ℝ) (h0 : ∀ x, 0 ≤ π x) (h1 : ∑ x, π x = 1) (m n : ℕ) (hn : 0 < n)
    (A B C : (Fin m → Fin L → Bool) → Finset (Fin L)) (wt : (Fin m → Fin L → Bool) → Fin L → ℝ) (X₁ : Fin m → Fin L → Bool) (hX₁ : readsLaw π X₁ ≠ 0) :
    (∑ X₂ : Fin n → Fin L → Bool, readsLaw π X₁ * readsLaw π X₂ * pooled3 (A X₁) (B X₁) (C X₁) (wt X₁) (plugCum3 X₂)) /
        (∑ X₂ : Fin n → Fin L → Bool, readsLaw π X₁ * readsLaw π X₂) =
      ((n : ℝ) - 1) * (n - 2) / n ^ 2 * pooled3 (A X₁) (B X₁) (C X₁) (wt X₁) (condCum3 π Finset.univ) ∧
    (∑ X₂ : Fin n → Fin L → Bool, readsLaw π X₁ * readsLaw π X₂ * pooled2 (A X₁) (B X₁) (wt X₁) (plugCov X₂)) /
        (∑ X₂ : Fin n → Fin L → Bool, readsLaw π X₁ * readsLaw π X₂) = ((n : ℝ) - 1) / n * pooled2 (A X₁) (B X₁) (wt X₁) (condCov π Finset.univ) :=
  thm3_9_held_out_proved π h1 m n hn A B C wt X₁ hX₁

/-- **Theorem 3.9, consistency of the plug-in moments.** For independent reads with the law `π`, almost surely all plug-in covariances, all plug-in third
central moments and all zero fractions of the first `n` reads converge to their true values. -/
theorem thm3_9_consistent {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (ξ : ℕ → Ω → Fin L → Bool)
    (hm : ∀ r, Measurable (ξ r)) (hind : iIndepFun ξ μ) (hid : ∀ r, IdentDistrib (ξ r) (ξ 0) μ μ) (π : (Fin L → Bool) → ℝ)
    (hπ : ∀ x, μ.real (ξ 0 ⁻¹' {x}) = π x) :
    ∀ᵐ ω ∂μ, (∀ i j, Tendsto (fun n : ℕ => plugCov (fun r : Fin n => ξ r ω) i j) atTop (𝓝 (condCov π Finset.univ i j))) ∧
      (∀ i j k, Tendsto (fun n : ℕ => plugCum3 (fun r : Fin n => ξ r ω) i j k) atTop (𝓝 (condCum3 π Finset.univ i j k))) ∧
      ∀ S, Tendsto (fun n : ℕ => plugZeros (fun r : Fin n => ξ r ω) S) atTop (𝓝 (lawZeros π S)) :=
  thm3_9_consistent_proved ξ hm hind hid π hπ

/-- **Theorem 3.9, consistency of the survival ratios.** For independent treated reads with one law and independent untreated reads with one law, almost surely
the ratio of the two zero fractions converges to the true ratio for every site set with a positive untreated zero probability, when both numbers of reads grow.
-/
theorem thm3_9_ratio_consistent {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ξ η : ℕ → Ω → Fin L → Bool) (hξ : ∀ r, Measurable (ξ r)) (hη : ∀ r, Measurable (η r)) (hiξ : iIndepFun ξ μ) (hiη : iIndepFun η μ)
    (hdξ : ∀ r, IdentDistrib (ξ r) (ξ 0) μ μ) (hdη : ∀ r, IdentDistrib (η r) (η 0) μ μ) (πo πu : (Fin L → Bool) → ℝ)
    (ho : ∀ x, μ.real (ξ 0 ⁻¹' {x}) = πo x) (hu : ∀ x, μ.real (η 0 ⁻¹' {x}) = πu x) :
    ∀ᵐ ω ∂μ, ∀ S, 0 < lawZeros πu S → Tendsto (fun n : ℕ × ℕ => plugZeros (fun r : Fin n.1 => ξ r ω) S / plugZeros (fun r : Fin n.2 => η r ω) S) atTop
        (𝓝 (lawZeros πo S / lawZeros πu S)) :=
  thm3_9_ratio_consistent_proved ξ η hξ hη hiξ hiη hdξ hdη πo πu ho hu

/-! ## Corollary 3.10 -/

/-- Corollary 3.10, the Hölder dispersion bound: `κ_dose = E[D³]² / E[D²]³ ≥ 1`, with equality iff `D` is almost surely constant, for `D > 0` almost surely with
a finite third moment. -/
theorem cor3_10_kappa (ρ : Measure ℝ≥0) [IsProbabilityMeasure ρ] (h3 : Integrable (fun d : ℝ≥0 => (d : ℝ) ^ 3) ρ) (hpos : ∀ᵐ d ∂ρ, 0 < d) :
    1 ≤ (∫ d, (d : ℝ) ^ 3 ∂ρ) ^ 2 / (∫ d, (d : ℝ) ^ 2 ∂ρ) ^ 3 ∧ ((∫ d, (d : ℝ) ^ 3 ∂ρ) ^ 2 / (∫ d, (d : ℝ) ^ 2 ∂ρ) ^ 3 = 1 ↔ ∃ c : ℝ≥0, ∀ᵐ d ∂ρ, d = c) :=
  cor3_10_kappa_proved ρ h3 hpos

/-- Corollary 3.10: in the linear-dose two-state law (`D > 0` almost surely, finite third moment, rates in `[0, 1]`) with three disjoint blocks and
mean-orthogonal block weights (`w_Xᵀ p̄_X = 0`, `α_X = w_Xᵀ δ_X ≠ 0`) the dose covariances cancel: `Q_XY = w(1-w) E[D²] α_X α_Y`, `Q_ABC = w(1-w)(1-2w) E[D³]
α_A α_B α_C`, the bridge product is positive, `Γ_orth = κ_dose (1 - 2w)² / (w(1 - w))`, and `2 arsinh(√Γ_orth / 2)` bounds the survivor log-odds `|Λ_surv|` from
above. -/
theorem cor3_10_gamma_orth (ρ : Measure ℝ≥0) [IsProbabilityMeasure ρ] (h3 : Integrable (fun d : ℝ≥0 => (d : ℝ) ^ 3) ρ) (hpos : ∀ᵐ d ∂ρ, 0 < d)
    (w : ℝ) (hw : 0 < w ∧ w < 1) (kbar δ : Fin L → ℝ) (hrate : ∀ᵐ d : ℝ≥0 ∂ρ, ∀ i, 0 ≤ (kbar i + (1 - w) * δ i) * (d : ℝ) ∧
      (kbar i + (1 - w) * δ i) * (d : ℝ) ≤ 1 ∧ 0 ≤ (kbar i - w * δ i) * (d : ℝ) ∧ (kbar i - w * δ i) * (d : ℝ) ≤ 1)
    (A B C : Finset (Fin L)) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) (wt : Fin L → ℝ)
    (horthA : ∑ i ∈ A, wt i * condE (linDoseLaw ρ w kbar δ) Finset.univ (fun x => ind (x i)) = 0)
    (horthB : ∑ i ∈ B, wt i * condE (linDoseLaw ρ w kbar δ) Finset.univ (fun x => ind (x i)) = 0)
    (horthC : ∑ i ∈ C, wt i * condE (linDoseLaw ρ w kbar δ) Finset.univ (fun x => ind (x i)) = 0)
    (hαA : ∑ i ∈ A, wt i * δ i ≠ 0) (hαB : ∑ i ∈ B, wt i * δ i ≠ 0) (hαC : ∑ i ∈ C, wt i * δ i ≠ 0) :
    pooled2 A B wt (condCov (linDoseLaw ρ w kbar δ) Finset.univ) = w * (1 - w) * (∫ d, (d : ℝ) ^ 2 ∂ρ) * (∑ i ∈ A, wt i * δ i) * (∑ i ∈ B, wt i * δ i) ∧
      pooled2 A C wt (condCov (linDoseLaw ρ w kbar δ) Finset.univ) = w * (1 - w) * (∫ d, (d : ℝ) ^ 2 ∂ρ) * (∑ i ∈ A, wt i * δ i) * (∑ i ∈ C, wt i * δ i) ∧
      pooled2 B C wt (condCov (linDoseLaw ρ w kbar δ) Finset.univ) = w * (1 - w) * (∫ d, (d : ℝ) ^ 2 ∂ρ) * (∑ i ∈ B, wt i * δ i) * (∑ i ∈ C, wt i * δ i) ∧
      pooled3 A B C wt (condCum3 (linDoseLaw ρ w kbar δ) Finset.univ) = w * (1 - w) * (1 - 2 * w) * (∫ d, (d : ℝ) ^ 3 ∂ρ) * (∑ i ∈ A, wt i * δ i) *
          (∑ i ∈ B, wt i * δ i) * (∑ i ∈ C, wt i * δ i) ∧ 0 < pooled2 A B wt (condCov (linDoseLaw ρ w kbar δ) Finset.univ) *
          pooled2 A C wt (condCov (linDoseLaw ρ w kbar δ) Finset.univ) * pooled2 B C wt (condCov (linDoseLaw ρ w kbar δ) Finset.univ) ∧
      pooled3 A B C wt (condCum3 (linDoseLaw ρ w kbar δ) Finset.univ) ^ 2 / (pooled2 A B wt (condCov (linDoseLaw ρ w kbar δ) Finset.univ) *
            pooled2 A C wt (condCov (linDoseLaw ρ w kbar δ) Finset.univ) * pooled2 B C wt (condCov (linDoseLaw ρ w kbar δ) Finset.univ)) =
        (∫ d, (d : ℝ) ^ 3 ∂ρ) ^ 2 / (∫ d, (d : ℝ) ^ 2 ∂ρ) ^ 3 * ((1 - 2 * w) ^ 2 / (w * (1 - w))) ∧ |Real.log (w / (1 - w))| ≤ 2 * Real.arsinh (Real.sqrt
        (pooled3 A B C wt (condCum3 (linDoseLaw ρ w kbar δ) Finset.univ) ^ 2 / (pooled2 A B wt (condCov (linDoseLaw ρ w kbar δ) Finset.univ) *
            pooled2 A C wt (condCov (linDoseLaw ρ w kbar δ) Finset.univ) * pooled2 B C wt (condCov (linDoseLaw ρ w kbar δ) Finset.univ))) / 2) :=
  cor3_10_gamma_orth_proved ρ h3 hpos w hw kbar δ hrate A B C hAB hAC hBC wt horthA horthB horthC hαA hαB hαC

/-- **Corollary 3.10, self-calibration.** In the linear-dose two-state law (`D > 0` almost surely, finite third moment, rates in `[0, 1]`), on three distinct
sites that react but do not switch (`δ = 0`, `k̄ ≠ 0`), the pair and the triple moment, divided by the products of the means, are `E[D²] / E[D]²` and `E[D³] /
E[D]³`, and together they give `κ_dose`. -/
theorem cor3_10_self_calibration (ρ : Measure ℝ≥0) [IsProbabilityMeasure ρ]
    (h3 : Integrable (fun d : ℝ≥0 => (d : ℝ) ^ 3) ρ) (hpos : ∀ᵐ d ∂ρ, 0 < d) (w : ℝ) (hw : 0 < w ∧ w < 1) (kbar δ : Fin L → ℝ)
    (hrate : ∀ᵐ d : ℝ≥0 ∂ρ, ∀ i, 0 ≤ (kbar i + (1 - w) * δ i) * (d : ℝ) ∧ (kbar i + (1 - w) * δ i) * (d : ℝ) ≤ 1 ∧
      0 ≤ (kbar i - w * δ i) * (d : ℝ) ∧ (kbar i - w * δ i) * (d : ℝ) ≤ 1)
    (i j l : Fin L) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (hi : δ i = 0 ∧ kbar i ≠ 0) (hj : δ j = 0 ∧ kbar j ≠ 0) (hl : δ l = 0 ∧ kbar l ≠ 0) :
    let M := fun T : Finset (Fin L) => condE (linDoseLaw ρ w kbar δ) Finset.univ fun x => ∏ a ∈ T, ind (x a)
    M {i, j} / (M {i} * M {j}) = (∫ d, (d : ℝ) ^ 2 ∂ρ) / (∫ d, (d : ℝ) ∂ρ) ^ 2 ∧
      M {i, j, l} / (M {i} * M {j} * M {l}) = (∫ d, (d : ℝ) ^ 3 ∂ρ) / (∫ d, (d : ℝ) ∂ρ) ^ 3 ∧
      (M {i, j, l} / (M {i} * M {j} * M {l})) ^ 2 / (M {i, j} / (M {i} * M {j})) ^ 3 = (∫ d, (d : ℝ) ^ 3 ∂ρ) ^ 2 / (∫ d, (d : ℝ) ^ 2 ∂ρ) ^ 3 :=
  cor3_10_self_calibration_proved ρ h3 hpos w kbar δ hrate i j l hij hil hjl hi hj hl

/-! ## Corollary 3.11 -/

/-- Corollary 3.11: for any three disjoint blocks and any real weights, `Q_AB Q_AC Q_BC = w³(1 - w)³ α_A² α_B² α_C² ≥ 0` in the two-state law. -/
theorem cor3_11_bridge_sign (w : ℝ) (p1 p2 : Fin L → ℝ) (hw : 0 < w ∧ w < 1) (hp1 : ∀ i, 0 ≤ p1 i ∧ p1 i ≤ 1) (hp2 : ∀ i, 0 ≤ p2 i ∧ p2 i ≤ 1)
    (A B C : Finset (Fin L)) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) (wt : Fin L → ℝ) :
    pooled2 A B wt (condCov (twoState w p1 p2) Finset.univ) * pooled2 A C wt (condCov (twoState w p1 p2) Finset.univ) *
          pooled2 B C wt (condCov (twoState w p1 p2) Finset.univ) = w ^ 3 * (1 - w) ^ 3 * (∑ i ∈ A, wt i * (p1 i - p2 i)) ^ 2 *
          (∑ i ∈ B, wt i * (p1 i - p2 i)) ^ 2 * (∑ i ∈ C, wt i * (p1 i - p2 i)) ^ 2 ∧ 0 ≤ pooled2 A B wt (condCov (twoState w p1 p2) Finset.univ) *
          pooled2 A C wt (condCov (twoState w p1 p2) Finset.univ) * pooled2 B C wt (condCov (twoState w p1 p2) Finset.univ) :=
  cor3_11_bridge_sign_proved w p1 p2 hw A B C hAB hAC hBC wt

/-- **Corollary 3.11, a rigid RNA with a negative bridge product.** For the saturating response `1 - exp(-k d)` and `q = 1` there are a dose law, rates and
weights on three blocks of two sites with `Q_AB Q_AC Q_BC < 0`. The proof takes three dose values. The weights must have both signs, because all covariances of
a rigid RNA are nonnegative. -/
theorem cor3_11_rigid_negative_bridge :
    ∃ (ν : Measure ℝ≥0) (k wt : Fin 6 → ℝ), IsProbabilityMeasure ν ∧ (∀ i, 0 < k i) ∧
      pooled2 {0, 1} {2, 3} wt (cChem ν k 1) * pooled2 {0, 1} {4, 5} wt (cChem ν k 1) * pooled2 {2, 3} {4, 5} wt (cChem ν k 1) < 0 :=
  cor3_11_rigid_negative_bridge_proved

/-! ## Theorem 3.12 -/

/-- **Theorem 3.12, the surviving reads.** Among the surviving reads the switch is again a two-state law with independent sites: the fraction of state 1 is
`w_surv`, and the rates are the thinned rates `q r / (1 - (1 - q) r)`. This is exact, for all rates in `[0, 1]`. -/
theorem thm3_12_survivor_law (v q : ℝ) (r1 r2 : Fin L → ℝ) (hv : 0 < v ∧ v < 1) (hq : 0 < q ∧ q < 1)
    (h1 : ∀ i, 0 ≤ r1 i ∧ r1 i ≤ 1) (h2 : ∀ i, 0 ≤ r2 i ∧ r2 i ≤ 1) (f : (Fin L → Bool) → ℝ) :
    condE (switchMass v q r1 r2) Finset.univ f =
      condE (twoState (survFraction v q r1 r2) (fun i => thinRate q (r1 i)) fun i => thinRate q (r2 i)) Finset.univ f :=
  thm3_12_survivor_law_proved v q r1 r2 hv hq h1 h2 f

/-- **Theorem 3.12, thinning in the sparse regime.** `r̃ = q r (1 + O(μ))` for `r = c μ`. -/
theorem thm3_12_thinning (q c : ℝ) (hq : 0 < q ∧ q < 1) (hc : 0 < c) :
    (fun μ => thinRate q (c * μ) / (q * (c * μ)) - 1) =O[𝓝[>] 0] fun μ => μ :=
  thm3_12_thinning_proved q c hq hc

section Sparse

variable (w δ q : ℝ) (s : Fin L → ℝ) (R A B C : Finset (Fin L)) (v : ℝ → ℝ)

/-- **Theorem 3.12, `w_surv = w_pre (1 + O(μ))`.** For small `μ` there is exactly one fraction `v` before reverse transcription for which the surviving reads
have the fraction `w`, and `v / w = 1 + O(μ)`. -/
theorem thm3_12_pre_fraction (hw : 0 < w ∧ w < 1) (hq : 0 < q ∧ q < 1) (hδ : 0 < δ ∧ δ < 1 / w ∧ δ < 1 / (1 - w)) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    (∀ᶠ μ in 𝓝[>] 0, ∃! u : ℝ, (0 < u ∧ u < 1) ∧ survFraction u q (rateOne w δ s R μ) (rateTwo w δ s R μ) = w) ∧
      ((∀ᶠ μ in 𝓝[>] 0, (0 < v μ ∧ v μ < 1) ∧ survFraction (v μ) q (rateOne w δ s R μ) (rateTwo w δ s R μ) = w) →
        (fun μ => v μ / w - 1) =O[𝓝[>] 0] fun μ => μ) :=
  thm3_12_pre_fraction_proved w δ q s R v hw

/-- **Theorem 3.12, the leading shot noise.** For three disjoint nonempty blocks of reactive sites and the weights `w_i = s_i`, with signs `±1` and `0 < δ < min
(1/w) (1/(1 - w))`, `Var(u_A u_B u_C | S = 1) = m_A m_B m_C c₃ q³ μ³ (1 + O(μ))`. The variance is the one of the surviving reads. -/
theorem thm3_12_variance (hw : 0 < w ∧ w < 1) (hq : 0 < q ∧ q < 1) (hδ : 0 < δ ∧ δ < 1 / w ∧ δ < 1 / (1 - w))
    (hs : ∀ i, s i = 1 ∨ s i = -1) (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) (hAR : A ⊆ R) (hBR : B ⊆ R)
    (hCR : C ⊆ R) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hv : ∀ᶠ μ in 𝓝[>] 0, (0 < v μ ∧ v μ < 1) ∧ survFraction (v μ) q (rateOne w δ s R μ) (rateTwo w δ s R μ) = w) :
    (fun μ =>
      let u := switchMass (v μ) q (rateOne w δ s R μ) (rateTwo w δ s R μ)
      condVar u Finset.univ (fun x => blockStat u s A x * blockStat u s B x * blockStat u s C x) /
        (A.card * B.card * C.card * cThree w δ s A B C * q ^ 3 * μ ^ 3) - 1) =O[𝓝[>] 0] fun μ => μ :=
  thm3_12_variance_proved w δ q s R A B C v hw hq hδ hs hA hB hC hAR hBR hCR hAB hAC hBC hv

/-- **Theorem 3.12, the leading signal and the surrogate ratio, for `w ≠ 1/2`, signs `±1` and `0 < δ < min (1/w) (1/(1 - w))`.** `|Q_ABC| = |1 - 2w| w (1 - w)
m_A m_B m_C (q δ μ)³ (1 + O(μ))`, and `|Q_ABC|` divided by `√(Var(u_A u_B u_C) / Ñ_surv)` is the surrogate ratio of the paper up to the factor `1 + O(μ)`. -/
theorem thm3_12_snr (hw : 0 < w ∧ w < 1) (hw2 : w ≠ 1 / 2) (hq : 0 < q ∧ q < 1) (hδ : 0 < δ ∧ δ < 1 / w ∧ δ < 1 / (1 - w))
    (hs : ∀ i, s i = 1 ∨ s i = -1) (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) (hAR : A ⊆ R) (hBR : B ⊆ R)
    (hCR : C ⊆ R) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) (N₀ : ℝ) (hN : 0 < N₀)
    (hv : ∀ᶠ μ in 𝓝[>] 0, (0 < v μ ∧ v μ < 1) ∧ survFraction (v μ) q (rateOne w δ s R μ) (rateTwo w δ s R μ) = w) :
    ((fun μ =>
      let u := switchMass (v μ) q (rateOne w δ s R μ) (rateTwo w δ s R μ)
      |pooled3 A B C s (condCum3 u Finset.univ)| / (|1 - 2 * w| * (w * (1 - w)) * (A.card * B.card * C.card) * (q * δ * μ) ^ 3) - 1) =O[𝓝[>] 0] fun μ => μ) ∧
    (fun μ =>
      let u := switchMass (v μ) q (rateOne w δ s R μ) (rateTwo w δ s R μ)
      |pooled3 A B C s (condCum3 u Finset.univ)| / √(condVar u Finset.univ (fun x => blockStat u s A x * blockStat u s B x * blockStat u s C x) /
            survReads N₀ q R.card μ) / snrSurrogate w δ (cThree w δ s A B C) q N₀ (A.card * B.card * C.card) R.card μ - 1) =O[𝓝[>] 0] fun μ => μ :=
  thm3_12_snr_proved w δ q s R A B C v hw hw2 hq hδ hs hA hB hC hAR hBR hCR hAB hAC hBC N₀ hN hv

end Sparse

/-- Theorem 3.12: `c₃ > 0` for nonempty blocks, signs `±1`, `w ∈ (0,1)` and `0 < δ_rel < min(1/w, 1/(1-w))`. -/
theorem thm3_12_c3_pos (w δ : ℝ) (hw : 0 < w ∧ w < 1) (hδ : 0 < δ) (hδw : δ < 1 / w) (hδw' : δ < 1 / (1 - w)) (s : Fin L → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (A B C : Finset (Fin L)) (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) :
    0 < cThree w δ s A B C :=
  thm3_12_c3_pos_proved w δ hw hδ hδw hδw' s hs A B C hA hB hC

/-- **Theorem 3.12, when `c₃` stays the same.** `c₃` depends on the signs only through their mean in each block. If all signs are `+1` it is `w (1 + (1 - w) δ)³
+ (1 - w)(1 - w δ)³`. -/
theorem thm3_12_c3_composition {L' : ℕ} (w δ : ℝ) (s : Fin L → ℝ) (s' : Fin L' → ℝ) (A B C : Finset (Fin L))
    (A' B' C' : Finset (Fin L')) (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) (hA' : A'.Nonempty) (hB' : B'.Nonempty)
    (hC' : C'.Nonempty) (h1 : (∑ i ∈ A, s i) / A.card = (∑ i ∈ A', s' i) / A'.card)
    (h2 : (∑ i ∈ B, s i) / B.card = (∑ i ∈ B', s' i) / B'.card) (h3 : (∑ i ∈ C, s i) / C.card = (∑ i ∈ C', s' i) / C'.card) :
    cThree w δ s A B C = cThree w δ s' A' B' C' ∧ ((∀ i ∈ A ∪ B ∪ C, s i = 1) → cThree w δ s A B C = w * (1 + (1 - w) * δ) ^ 3 + (1 - w) * (1 - w * δ) ^ 3) :=
  thm3_12_c3_composition_proved w δ s s' A B C A' B' C' hA hB hC hA' hB' hC' h1 h2 h3

/-- **Theorem 3.12, the tail bound.** `P(Bin(L_act, μ) ≥ M) ≤ B_Ch(μ)`: the probability that at least `M` of `n` independent sites with rate `μ` are hit is at
most the one-sided Chernoff bound, for every real budget `M > 0`. -/
theorem thm3_12_tail (n : ℕ) (hn : 0 < n) (M μ : ℝ) (hM : 0 < M) (hμ : 0 < μ ∧ μ ≤ 1) :
    massOf (prodBern fun _ : Fin n => μ) (Finset.univ.filter fun x => M ≤ hits x Finset.univ) ≤ chernoffBound n M μ :=
  thm3_12_tail_proved n hn M μ hM hμ

/-- Theorem 3.12: `D_KL(a ‖ μ)` decreases strictly on `(0, a)`, `a ∈ (0, 1]`, from `+∞` to `0`. -/
theorem thm3_12_kl (a : ℝ) (ha : 0 < a ∧ a ≤ 1) :
    StrictAntiOn (klBern a) (Set.Ioo 0 a) ∧ Tendsto (klBern a) (𝓝[>] 0) atTop ∧ Tendsto (klBern a) (𝓝[<] a) (𝓝 0) :=
  thm3_12_kl_proved a ha

/-- Theorem 3.12: with `a = ηL / L_act ∈ (0, 1]` and `τ_max ∈ (0, 1)`, the equation `L_act D_KL(a ‖ μ) = ln (1 / τ_max)` has exactly one root `μ_trunc` in `(0,
a)`, and on `(0, a)` the Chernoff constraint `B_Ch(μ) ≤ τ_max` holds iff `μ ≤ μ_trunc`. -/
theorem thm3_12_trunc (a : ℝ) (ha : 0 < a ∧ a ≤ 1) (n : ℝ) (hn : 0 < n) (τ : ℝ) (hτ : 0 < τ ∧ τ < 1) :
    ∃ μt ∈ Set.Ioo 0 a, n * klBern a μt = Real.log (1 / τ) ∧ (∀ y ∈ Set.Ioo 0 a, n * klBern a y = Real.log (1 / τ) → y = μt) ∧
      ∀ μ ∈ Set.Ioo 0 a, (Real.exp (-(n * klBern a μ)) ≤ τ ↔ μ ≤ μt) :=
  thm3_12_trunc_root_proved a ha n hn τ hτ

/-- Theorem 3.12, the inclusive boundary `ηL = L_act`: `B_Ch(μ) = μ^{L_act}` and `μ_trunc = τ_max^{1/L_act}`. -/
theorem thm3_12_trunc_boundary (n : ℝ) (hn : 0 < n) (τ : ℝ) (hτ : 0 < τ ∧ τ < 1) :
    (∀ μ ∈ Set.Ioo (0 : ℝ) 1, Real.exp (-(n * klBern 1 μ)) = μ ^ n) ∧ τ ^ (1 / n) ∈ Set.Ioo (0 : ℝ) 1 ∧ n * klBern 1 (τ ^ (1 / n)) = Real.log (1 / τ) :=
  thm3_12_trunc_boundary_proved n hn τ hτ

/-- Theorem 3.12 (15): on `(0, m]`, `m = min(μ_trunc, μ_max)`, the surrogate SNR factor `μ^{3/2} e^{-(1/2)(1-q) L_act μ}` has the unique maximizer `μ* =
min(3/((1 - q) L_act), m)`. -/
theorem thm3_12_optimum (q Lact m : ℝ) (hq : 0 < q ∧ q < 1) (hL : 0 < Lact) (hm : 0 < m) :
    min (3 / ((1 - q) * Lact)) m ∈ Set.Ioc 0 m ∧ ∀ μ ∈ Set.Ioc 0 m, μ ≠ min (3 / ((1 - q) * Lact)) m →
        snrFactor q Lact μ < snrFactor q Lact (min (3 / ((1 - q) * Lact)) m) :=
  thm3_12_optimum_proved q Lact m hq hL hm

/-- **Theorem 3.12, the optimum (15), for `w ≠ 1/2`, `δ > 0`, `N₀ > 0` and `τ_max ∈ (0, 1)`.** The search bound `μ_max` keeps all rates of both states in `[0, 1]`. On the
admissible rates the surrogate ratio has exactly one maximizer. If the budget `M` exceeds `L_act` it is `min (3 / ((1 - q) L_act)) μ_max`. Otherwise it is `min
(3 / ((1 - q) L_act), μ_trunc, μ_max)`, with `μ_trunc` the only root of `L_act D_KL(M / L_act ‖ μ) = ln (1 / τ_max)` in `(0, M / L_act)`. -/
theorem thm3_12_design (w δ q N₀ : ℝ) (hw : 0 < w ∧ w < 1) (hw2 : w ≠ 1 / 2) (hq : 0 < q ∧ q < 1) (hδ : 0 < δ ∧ δ < 1 / w ∧ δ < 1 / (1 - w))
    (hN : 0 < N₀) (s : Fin L → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1) (R A B C : Finset (Fin L)) (hA : A.Nonempty) (hB : B.Nonempty)
    (hC : C.Nonempty) (hAR : A ⊆ R) (hBR : B ⊆ R) (hCR : C ⊆ R) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (M τ μmax : ℝ) (hM : 0 < M) (hτ : 0 < τ ∧ τ < 1) (hmax : 0 < μmax)
    (hrate : ∀ i, (0 ≤ rateOne w δ s R μmax i ∧ rateOne w δ s R μmax i ≤ 1) ∧ 0 ≤ rateTwo w δ s R μmax i ∧ rateTwo w δ s R μmax i ≤ 1) :
    let snr := snrSurrogate w δ (cThree w δ s A B C) q N₀ (A.card * B.card * C.card) R.card
    ((R.card : ℝ) < M → IsUniqueMax snr (admissibleRates R.card M τ μmax) (min (3 / ((1 - q) * R.card)) μmax)) ∧
      (M ≤ R.card → ∃ μt : ℝ, (μt ∈ Set.Ioo 0 (M / R.card) ∧ R.card * klBern (M / R.card) μt = Real.log (1 / τ)) ∧
        (∀ y ∈ Set.Ioo 0 (M / R.card), R.card * klBern (M / R.card) y = Real.log (1 / τ) → y = μt) ∧ admissibleRates R.card M τ μmax = Set.Ioc 0 (min μt μmax) ∧
        IsUniqueMax snr (admissibleRates R.card M τ μmax) (min (min (3 / ((1 - q) * R.card)) μt) μmax)) :=
  thm3_12_design_proved w δ (cThree w δ s A B C) q N₀ (A.card * B.card * C.card) hw hw2 hδ.1
    (thm3_12_c3_pos_proved w δ hw hδ.1 hδ.2.1 hδ.2.2 s hs A B C hA hB hC) hq hN
    (mul_pos (mul_pos (Nat.cast_pos.mpr hA.card_pos) (Nat.cast_pos.mpr hB.card_pos)) (Nat.cast_pos.mpr hC.card_pos))
    R.card (hA.mono hAR).card_pos M τ μmax hM hτ hmax

/-- **Theorem 3.12, regime (a): a fixed rate per reactive base.** For `w ≠ 1/2` and `δ > 0`. The larger panel has `β³` times the product of the block sizes, `L₂` instead of
`L₁` reactive sites and `c₂` instead of `c₁` for `c₃`. At the same rate and the same number `N₀` of reads the surrogate ratio is multiplied by `√(c₁ / c₂)
β^{3/2} e^{-(1/2)(1 - q)(L₂ - L₁) μ}`. If both panels reach the same ratio with `N₁` and `N₂` reads, then `N₂ / N₁ = (c₂ / c₁) β⁻³ e^{(1 - q)(L₂ - L₁) μ}`. -/
theorem thm3_12_fixed_rate (w δ q : ℝ) (hw : 0 < w ∧ w < 1) (hw2 : w ≠ 1 / 2) (hδ : 0 < δ) (hq : 0 < q ∧ q < 1)
    (c₁ c₂ m β L₁ L₂ μ : ℝ) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hm : 0 < m) (hβ : 0 < β) (hμ : 0 < μ ∧ μ ≤ 1) :
    (∀ N₀ : ℝ, 0 < N₀ → snrSurrogate w δ c₂ q N₀ (β ^ 3 * m) L₂ μ / snrSurrogate w δ c₁ q N₀ m L₁ μ =
      √(c₁ / c₂) * β ^ (3 / 2 : ℝ) * Real.exp (-(1 / 2 * (1 - q) * (L₂ - L₁) * μ))) ∧
    ∀ N₁ N₂ : ℝ, 0 < N₁ → 0 < N₂ → snrSurrogate w δ c₂ q N₂ (β ^ 3 * m) L₂ μ = snrSurrogate w δ c₁ q N₁ m L₁ μ →
      N₂ / N₁ = c₂ / c₁ * (β ^ 3)⁻¹ * Real.exp ((1 - q) * (L₂ - L₁) * μ) :=
  thm3_12_fixed_rate_proved w δ q hw hw2 hδ hq c₁ c₂ m β L₁ L₂ μ hc₁ hc₂ hm hβ hμ.1

/-- **Theorem 3.12, regime (b): a saturated hit budget.** For `w ≠ 1/2`, `δ > 0` and the same number `N₀ > 0` of reads, with `L₁ μ₁ = L₂ μ₂ = Λ` the ratio of the two
surrogate ratios is `√(c₁ / c₂) (m₂ / m₁)^{1/2} (L₁ / L₂)^{3/2}`. If all blocks and the number of reactive sites grow by the same factor `β`, this is `√(c₁ /
c₂)`: uniform scaling cancels. -/
theorem thm3_12_saturated (w δ q N₀ : ℝ) (hw : 0 < w ∧ w < 1) (hw2 : w ≠ 1 / 2) (hδ : 0 < δ) (hq : 0 < q ∧ q < 1) (hN : 0 < N₀)
    (c₁ c₂ m₁ m₂ L₁ L₂ Λ : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hΛ : 0 < Λ ∧ Λ ≤ L₁ ∧ Λ ≤ L₂) :
    snrSurrogate w δ c₂ q N₀ m₂ L₂ (Λ / L₂) / snrSurrogate w δ c₁ q N₀ m₁ L₁ (Λ / L₁) = √(c₁ / c₂) * √(m₂ / m₁) * (L₁ / L₂) ^ (3 / 2 : ℝ) ∧
      ∀ β : ℝ, 0 < β → m₂ = β ^ 3 * m₁ → L₂ = β * L₁ → √(m₂ / m₁) * (L₁ / L₂) ^ (3 / 2 : ℝ) = 1 :=
  thm3_12_saturated_proved w δ q N₀ hw hw2 hδ hq hN c₁ c₂ m₁ m₂ L₁ L₂ Λ hc₁ hc₂ hm₁ hm₂ hL₁ hL₂ hΛ.1

/-- **Theorem 3.12, the block-balancing factor.** Three disjoint blocks inside `L_act` reactive sites have `m_A m_B m_C / L_act³ ≤ 1/27`, with equality only for
three equal blocks that fill the reactive sites (the inequality of the arithmetic and the geometric mean). -/
theorem thm3_12_block_balance (a b c Lact : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hsum : a + b + c ≤ Lact) :
    a * b * c / Lact ^ 3 ≤ 1 / 27 ∧ (a * b * c / Lact ^ 3 = 1 / 27 ↔ a = Lact / 3 ∧ b = Lact / 3 ∧ c = Lact / 3) :=
  thm3_12_block_balance_proved a b c Lact ha hb hc hsum

end RnaCone
