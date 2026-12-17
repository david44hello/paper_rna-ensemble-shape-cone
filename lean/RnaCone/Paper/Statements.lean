-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RnaCone.Defs.Model
public import RnaCone.Defs.Program
public import RnaCone.Defs.Masking
public import RnaCone.Defs.Extra
public import RnaCone.Defs.Dual
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Algebra.Order.Round
public import Mathlib.Topology.Order.Basic
public import RnaCone.Proofs.Switch
public import RnaCone.Proofs.ReadTruncation
public import RnaCone.Proofs.Background
public import RnaCone.Proofs.DoseLaw
public import RnaCone.Proofs.Orthogonal
public import RnaCone.Proofs.Design
public import RnaCone.Proofs.Coupling
public import RnaCone.Proofs.FiniteCases
public import RnaCone.Proofs.Perturbation
public import RnaCone.Proofs.Orthant
public import RnaCone.Proofs.Laplace
public import RnaCone.Proofs.Containment
public import RnaCone.Proofs.Program
public import RnaCone.Proofs.InclusiveCap
public import RnaCone.Proofs.DiffuseLimit
public import RnaCone.Proofs.PoissonLimit
public import RnaCone.Proofs.WeakDuality
public import RnaCone.Proofs.Observed
public import RnaCone.Proofs.StrongDuality

/-!
# Statements: "Convex Conic Identifiability, Exact Background and Truncation Debiasing, and
Scale-Free Higher-Order Invariants for Single-Molecule RNA Conformational Ensembles"

One theorem per formalized claim of Section 3, named by the paper's numbering. The read models
(Theorems 3.1, 3.5, 3.7-3.11) are the law of a read `x : Fin L → Bool` written out
(`RnaCone.Defs.Model`), and conditional moments are computed from that law; Theorems 3.2 and 3.4
are stated on an arbitrary probability space. Sections 4 and 5 (statistical procedures and data)
are not formalized.
-/

public section

namespace RnaCone

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

variable {L : ℕ}

/-! ## Theorem 3.1 -/

/-- Theorem 3.1. Under `H₀` (any dose law `ν` on `[0, ∞)`, rates `k_i ≥ 0`, read-through
`q_i ∈ (0, 1]`) some `Σ ∈ F_DNN(p^chem)` has off-diagonal entries `C_ij^chem`. -/
theorem thm3_1 (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (k q : Fin L → ℝ)
    (hk : ∀ i, 0 ≤ k i) (hq : ∀ i, 0 < q i ∧ q i ≤ 1) :
    ∃ S : Matrix (Fin L) (Fin L) ℝ, InFdnn (bernCap (pChem ν k q)) S ∧
      ∀ i j, i ≠ j → S i j = cChem ν k q i j :=
  thm3_1_proved ν k q hk hq

/-! ## Theorem 3.2 -/

/-- Theorem 3.2(1), Slater's condition: `ε I + ε 1 1ᵀ` is positive definite, entrywise positive,
with diagonal `2ε < u_i`. -/
theorem thm3_2_slater (u : Fin L → ℝ) (ε : ℝ) (hε : 0 < ε) (hu : ∀ i, 2 * ε < u i) :
    (slaterPoint ε : Matrix (Fin L) (Fin L) ℝ).PosDef ∧
      (∀ i j, 0 < (slaterPoint ε : Matrix (Fin L) (Fin L) ℝ) i j) ∧
      ∀ i, (slaterPoint ε : Matrix (Fin L) (Fin L) ℝ) i i < u i :=
  thm3_2_slater_proved u ε hε hu

/-- Theorem 3.2(1): for positive caps and positive standard errors the infimum `t*(u)` of (2)
is attained. -/
theorem thm3_2_attained (P : Finset (Fin L × Fin L)) (Chat sig : Fin L → Fin L → ℝ)
    (u : Fin L → ℝ) (hu : ∀ i, 0 < u i) (hsig : ∀ ij ∈ P, 0 < sig ij.1 ij.2) :
    0 ≤ tStar P Chat sig u ∧ ∃ S : Matrix (Fin L) (Fin L) ℝ, InFdnn u S ∧
      ∀ ij ∈ P, |S ij.1 ij.2 - Chat ij.1 ij.2| ≤ tStar P Chat sig u * sig ij.1 ij.2 :=
  thm3_2_attained_proved P Chat sig u hu hsig

/-- Theorem 3.2(1), the step on the coverage event: if the true `(p, C)` lies in the joint box
and `C` has a representation in `F_DNN(p)` (Theorem 3.1), then `t*(u(α)) ≤ z`. -/
theorem thm3_2_on_coverage (P : Finset (Fin L × Fin L)) (Chat sig : Fin L → Fin L → ℝ)
    (phat sp : Fin L → ℝ) (z : ℝ) (hz : 0 ≤ z) (p : Fin L → ℝ) (C : Fin L → Fin L → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hboxp : ∀ i, |p i - phat i| ≤ z * sp i)
    (hboxC : ∀ ij ∈ P, |C ij.1 ij.2 - Chat ij.1 ij.2| ≤ z * sig ij.1 ij.2)
    (hH0 : ∃ S : Matrix (Fin L) (Fin L) ℝ, InFdnn (bernCap p) S ∧
      ∀ ij ∈ P, S ij.1 ij.2 = C ij.1 ij.2) :
    tStar P Chat sig (uCap phat sp z) ≤ z :=
  thm3_2_on_coverage_proved P Chat sig phat sp z hz p C hp hboxp hboxC hH0

/-- Theorem 3.2(1), familywise Type-I error: if the joint box covers the true `(p, C)` with
probability at least `1 - α`, then `P(t*(u(α)) > z) ≤ α`. -/
theorem thm3_2_type_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Finset (Fin L × Fin L)) (Chat sig : Ω → Fin L → Fin L → ℝ) (phat sp : Ω → Fin L → ℝ)
    (z α : ℝ) (hz : 0 ≤ z) (hα : 0 ≤ α) (p : Fin L → ℝ) (C : Fin L → Fin L → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hH0 : ∃ S : Matrix (Fin L) (Fin L) ℝ, InFdnn (bernCap p) S ∧
      ∀ ij ∈ P, S ij.1 ij.2 = C ij.1 ij.2)
    (hmeas : MeasurableSet {ω | (∀ i, |p i - phat ω i| ≤ z * sp ω i) ∧
      ∀ ij ∈ P, |C ij.1 ij.2 - Chat ω ij.1 ij.2| ≤ z * sig ω ij.1 ij.2})
    (hcover : ENNReal.ofReal (1 - α) ≤ μ {ω | (∀ i, |p i - phat ω i| ≤ z * sp ω i) ∧
      ∀ ij ∈ P, |C ij.1 ij.2 - Chat ω ij.1 ij.2| ≤ z * sig ω ij.1 ij.2}) :
    μ {ω | z < tStar P (Chat ω) (sig ω) (uCap (phat ω) (sp ω) z)} ≤ ENNReal.ofReal α :=
  thm3_2_type_one_proved μ P Chat sig phat sp z α hz hα p C hp hH0 hmeas hcover

/-- Theorem 3.2(1), caps held at level `α₀` and covariances at level `α'`: the union bound
`P(t*(u(α₀)) > z(α')) ≤ α' + α₀`. -/
theorem thm3_2_union_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P : Finset (Fin L × Fin L)) (Chat sig : Ω → Fin L → Fin L → ℝ) (phat sp : Ω → Fin L → ℝ)
    (z₀ z' α₀ α' : ℝ) (hz₀ : 0 ≤ z₀) (hz' : 0 ≤ z') (p : Fin L → ℝ) (C : Fin L → Fin L → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hH0 : ∃ S : Matrix (Fin L) (Fin L) ℝ, InFdnn (bernCap p) S ∧
      ∀ ij ∈ P, S ij.1 ij.2 = C ij.1 ij.2)
    (hp_miss : μ {ω | ¬ ∀ i, |p i - phat ω i| ≤ z₀ * sp ω i} ≤ ENNReal.ofReal α₀)
    (hC_miss : μ {ω | ¬ ∀ ij ∈ P, |C ij.1 ij.2 - Chat ω ij.1 ij.2| ≤ z' * sig ω ij.1 ij.2} ≤
      ENNReal.ofReal α') :
    μ {ω | z' < tStar P (Chat ω) (sig ω) (uCap (phat ω) (sp ω) z₀)} ≤
      ENNReal.ofReal α' + ENNReal.ofReal α₀ :=
  thm3_2_union_bound_proved μ P Chat sig phat sp z₀ z' α₀ α' hz₀ hz' p C hp hH0 hp_miss hC_miss

/-- Theorem 3.2(1): for the universal caps `1/4` and the cap-free cone `K_DNN` the covariance box
applies directly: on it both programs have value at most `z`. -/
theorem thm3_2_universal_caps (P : Finset (Fin L × Fin L)) (Chat sig : Fin L → Fin L → ℝ)
    (z : ℝ) (hz : 0 ≤ z) (p : Fin L → ℝ) (C : Fin L → Fin L → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hboxC : ∀ ij ∈ P, |C ij.1 ij.2 - Chat ij.1 ij.2| ≤ z * sig ij.1 ij.2)
    (hH0 : ∃ S : Matrix (Fin L) (Fin L) ℝ, InFdnn (bernCap p) S ∧
      ∀ ij ∈ P, S ij.1 ij.2 = C ij.1 ij.2) :
    tStar P Chat sig (fun _ => 1 / 4) ≤ z ∧ tStarFree P Chat sig ≤ z :=
  thm3_2_universal_caps_proved P Chat sig z hz p C hp hboxC hH0

/-- Theorem 3.2(2): `τ_chem ≤ τ_obs` for a cap on the number of mutated sites, since
`Y = max(X, E)` dominates `X`. -/
theorem thm3_2_tau_chem_le_obs {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X E : Ω → Fin L → Bool) (Mmax : ℕ) :
    μ {ω | Mmax < hits (X ω) Finset.univ} ≤
      μ {ω | Mmax < hits (fun l => X ω l || E ω l) Finset.univ} :=
  thm3_2_tau_chem_le_obs_proved μ X E Mmax

/-- Theorem 3.2(2), the read-filter boundary lemma (4), with the diagonal bound and
`Σ̃ = (1 - τ)⁻¹ Σ ∈ K_DNN`. Here `μ` is the law of the surviving reads. -/
theorem thm3_2_filter_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : Set Ω) (hA : MeasurableSet A) (X : Fin L → Ω → ℝ)
    (hXm : ∀ i, Measurable (X i)) (hX : ∀ i ω, 0 ≤ X i ω ∧ X i ω ≤ 1)
    (τ : ℝ) (hτ : μ.real Aᶜ = τ) (hτ1 : τ < 1) (S : Matrix (Fin L) (Fin L) ℝ)
    (hS : InFdnn (bernCap fun i => ∫ ω, X i ω ∂μ) S)
    (hSoff : ∀ i j, i ≠ j → S i j = covariance (X i) (X j) μ) :
    ((1 - τ)⁻¹ • S).PosSemidef ∧ (∀ i j, 0 ≤ ((1 - τ)⁻¹ • S) i j) ∧
      (∀ i, ((1 - τ)⁻¹ • S) i i ≤
        (∫ ω, X i ω ∂μ[|A]) * (1 - ∫ ω, X i ω ∂μ[|A]) + τ / (1 - τ)) ∧
      ∀ i j, i ≠ j →
        |covariance (X i) (X j) μ[|A] - ((1 - τ)⁻¹ • S) i j| ≤ τ * (1 + τ) / (1 - τ) :=
  thm3_2_filter_bound_proved μ A hA X hXm hX τ hτ hτ1 S hS hSoff

/-! ## Theorem 3.4 -/

/-- Theorem 3.4(1), the all-order survival-ratio inversion (5): if the chemical calls `X` and
the background calls `E` are independent (as vectors) under the survivor law, then
`M_S^chem = P^obs_{0⋯0}(S) / P^untr_{0⋯0}(S)` whenever the denominator is positive. -/
theorem thm3_4_survival_ratio {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X E : Ω → ι → ℝ) (hX : Binary X) (hE : Binary E)
    (hXm : Measurable X) (hEm : Measurable E) (hind : IndepFun X E μ) (S : Finset ι)
    (hS : 0 < zeros μ E S) :
    zeros μ X S = zeros μ (mask X E) S / zeros μ E S :=
  thm3_4_survival_ratio_proved μ X E hX hE hXm hEm hind S hS

/-- Theorem 3.4(1), first order: `p_i^chem = 1 - r̄_i` with `r̄_i = (1 - p_i^obs)/(1 - e_i)`. -/
theorem thm3_4_first {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X E : Ω → ι → ℝ) (hX : Binary X) (hE : Binary E)
    (hXm : Measurable X) (hEm : Measurable E) (hind : IndepFun X E μ) (i : ι)
    (hi : 0 < zeros μ E {i}) :
    meanOf μ X i = 1 - zeros μ X {i} ∧
      zeros μ X {i} = (1 - meanOf μ (mask X E) i) / (1 - meanOf μ E i) :=
  thm3_4_first_proved μ X E hX hE hXm hEm hind i hi

/-- Theorem 3.4(1), second order (6): `C_ij^chem = M_ij^chem - r̄_i r̄_j
= (C_ij^obs - r̄_i r̄_j C_ij^untr) / P^untr_00(i, j)`. -/
theorem thm3_4_second {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X E : Ω → ι → ℝ) (hX : Binary X) (hE : Binary E)
    (hXm : Measurable X) (hEm : Measurable E) (hind : IndepFun X E μ) (i j : ι) (hij : i ≠ j)
    (hd : 0 < zeros μ E {i, j}) :
    covariance (fun ω => X ω i) (fun ω => X ω j) μ =
        zeros μ X {i, j} - zeros μ X {i} * zeros μ X {j} ∧
      covariance (fun ω => X ω i) (fun ω => X ω j) μ =
        (covariance (fun ω => mask X E ω i) (fun ω => mask X E ω j) μ -
          zeros μ X {i} * zeros μ X {j} * covariance (fun ω => E ω i) (fun ω => E ω j) μ) /
          zeros μ E {i, j} :=
  thm3_4_second_proved μ X E hX hE hXm hEm hind i j hij hd

/-- Theorem 3.4(1), third order (7): for pairwise distinct `i, j, k`,
`T_ijk^chem = -M_ijk + r̄_i M_jk + r̄_j M_ik + r̄_k M_ij - 2 r̄_i r̄_j r̄_k`. -/
theorem thm3_4_third {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ι → ℝ) (hX : Binary X) (hXm : Measurable X)
    (i j k : ι) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    central3 μ X i j k =
      -zeros μ X {i, j, k} + zeros μ X {i} * zeros μ X {j, k} +
        zeros μ X {j} * zeros μ X {i, k} + zeros μ X {k} * zeros μ X {i, j} -
        2 * zeros μ X {i} * zeros μ X {j} * zeros μ X {k} :=
  thm3_4_third_proved μ X hX hXm i j k hij hik hjk

/-- Theorem 3.4(1): with no chemical modification, `M_S^chem = 1` and
`p^chem = C^chem = T^chem = 0`, whatever the correlations of `E`. -/
theorem thm3_4_zero_signal {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ι → ℝ) (h : ∀ᵐ ω ∂μ, ∀ i, X ω i = 0) (S : Finset ι)
    (i j k : ι) :
    zeros μ X S = 1 ∧ meanOf μ X i = 0 ∧
      covariance (fun ω => X ω i) (fun ω => X ω j) μ = 0 ∧ central3 μ X i j k = 0 :=
  thm3_4_zero_signal_proved μ X h S i j k

/-! ## Theorem 3.5 -/

/-- Theorem 3.5(1): the exact covariance of two sites of a fixed-dose rigid RNA (independent
Bernoulli sites) among the reads with at least two mutations. -/
theorem thm3_5_formula (p : Fin L → ℝ) (i j : Fin L) (hij : i ≠ j)
    (hpos : 0 < massOf (prodBern p) (atLeast Finset.univ 2)) :
    condCov (prodBern p) (atLeast Finset.univ 2) i j =
      p i * p j / massOf (prodBern p) (atLeast Finset.univ 2) ^ 2 *
        (massOf (prodBern p) (atLeast Finset.univ 2) -
          massOf (prodBern p) (atLeast (Finset.univ.erase i) 1) *
            massOf (prodBern p) (atLeast (Finset.univ.erase j) 1)) :=
  thm3_5_formula_proved p i j hij hpos

/-- Theorem 3.5(1): the bracket equals `(1 - p_i)(1 - p_j)[q₀(1 - q₀) - q₁]`. -/
theorem thm3_5_bracket (p : Fin L → ℝ) (i j : Fin L) (hij : i ≠ j) :
    massOf (prodBern p) (atLeast Finset.univ 2) -
        massOf (prodBern p) (atLeast (Finset.univ.erase i) 1) *
          massOf (prodBern p) (atLeast (Finset.univ.erase j) 1) =
      (1 - p i) * (1 - p j) *
        ((∏ l ∈ (Finset.univ.erase i).erase j, (1 - p l)) *
            (1 - ∏ l ∈ (Finset.univ.erase i).erase j, (1 - p l)) -
          ∑ l ∈ (Finset.univ.erase i).erase j,
            p l * ∏ m ∈ ((Finset.univ.erase i).erase j).erase l, (1 - p m)) :=
  thm3_5_bracket_proved p i j hij

/-- Theorem 3.5(1): strictly negative covariance for every `L ≥ 3` with interior rates. -/
theorem thm3_5_strict_neg (hL : 3 ≤ L) (p : Fin L → ℝ) (hp : ∀ l, 0 < p l ∧ p l < 1)
    (i j : Fin L) (hij : i ≠ j) :
    condCov (prodBern p) (atLeast Finset.univ 2) i j < 0 :=
  thm3_5_strict_neg_proved hL p hp i j hij

/-- Theorem 3.5(1), caveat (i): with only two sites the covariance is `0`. -/
theorem thm3_5_two_sites (p : Fin 2 → ℝ) (hp : ∀ l, 0 < p l ∧ p l ≤ 1) :
    condCov (prodBern p) (atLeast Finset.univ 2) 0 1 = 0 :=
  thm3_5_two_sites_proved p hp

/-- Theorem 3.5(2): `M_{-ij} ≥ m₀` implies `M_all ≥ m₀`, so the event is observable in the
left-truncated archive. -/
theorem thm3_5_observable (i j : Fin L) (m₀ : ℕ) :
    atLeast ((Finset.univ.erase i).erase j) m₀ ⊆ atLeast Finset.univ m₀ :=
  thm3_5_observable_proved i j m₀

/-- Theorem 3.5(2): for `m₀ = 2`, `{M_{-ij} ≥ 2}` is the disjoint union of `{M_all ≥ 4}`,
`{M_all = 3, X_i + X_j ≤ 1}` and `{M_all = 2, X_i = X_j = 0}`. -/
theorem thm3_5_decomposition (i j : Fin L) (hij : i ≠ j) :
    atLeast ((Finset.univ.erase i).erase j) 2 =
        atLeast Finset.univ 4 ∪
          (Finset.univ.filter fun x => hits x Finset.univ = 3 ∧ hits x {i, j} ≤ 1) ∪
          (Finset.univ.filter fun x => hits x Finset.univ = 2 ∧ x i = false ∧ x j = false) ∧
      Disjoint (atLeast Finset.univ 4)
        (Finset.univ.filter fun x => hits x Finset.univ = 3 ∧ hits x {i, j} ≤ 1) ∧
      Disjoint (atLeast Finset.univ 4 ∪
          (Finset.univ.filter fun x => hits x Finset.univ = 3 ∧ hits x {i, j} ≤ 1))
        (Finset.univ.filter fun x => hits x Finset.univ = 2 ∧ x i = false ∧ x j = false) :=
  thm3_5_decomposition_proved i j hij

/-- Theorem 3.5(3)(a), general form: under `H₀`, conditioning on any event that does not look
at the focal sites `i, j` (e.g. `m₀ ≤ M_{-ij}`, or `m₀ ≤ M_{-ij} ≤ M_max - 2`) leaves
`Cov(X_i, X_j | event, S = 1) ≥ 0`. -/
theorem thm3_5_l2o_general (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (k q : Fin L → ℝ)
    (hk : ∀ i, 0 ≤ k i) (hq : ∀ i, 0 < q i ∧ q i ≤ 1) (i j : Fin L) (hij : i ≠ j)
    (A : Finset (Fin L → Bool))
    (hA : ∀ x y : Fin L → Bool, (∀ l, l ≠ i → l ≠ j → x l = y l) → (x ∈ A ↔ y ∈ A))
    (hpos : 0 < massOf (survMass ν k q) A) :
    0 ≤ condCov (survMass ν k q) A i j :=
  thm3_5_l2o_general_proved ν k q hk hq i j hij A hA hpos

/-- Theorem 3.5(3)(a): the leave-two-out covariance `C_ij^L2O` is nonnegative. -/
theorem thm3_5_l2o (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (k q : Fin L → ℝ)
    (hk : ∀ i, 0 ≤ k i) (hq : ∀ i, 0 < q i ∧ q i ≤ 1) (i j : Fin L) (hij : i ≠ j) (m₀ : ℕ)
    (hpos : 0 < massOf (survMass ν k q) (atLeast ((Finset.univ.erase i).erase j) m₀)) :
    0 ≤ condCov (survMass ν k q) (atLeast ((Finset.univ.erase i).erase j) m₀) i j :=
  thm3_5_l2o_proved ν k q hk hq i j hij m₀ hpos

/-! ## Theorem 3.7 -/

/-- Theorem 3.7: with zero-dose atom `a = ν{0} < 1`, `𝓛_ν` is continuous and strictly
decreasing on `[0, ∞)`, `𝓛_ν(0) = 1`, `𝓛_ν(s) → a`, and it maps `[0, ∞)` onto `(a, 1]`
bijectively with strictly decreasing inverse `ψ`. -/
theorem thm3_7_laplace (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (ha : ν {0} < 1) :
    StrictAntiOn (laplace ν) (Set.Ici 0) ∧ ContinuousOn (laplace ν) (Set.Ici 0) ∧
      laplace ν 0 = 1 ∧ Tendsto (laplace ν) atTop (𝓝 (ν.real {0})) ∧
      Set.BijOn (laplace ν) (Set.Ici 0) (Set.Ioc (ν.real {0}) 1) ∧
      StrictAntiOn (Function.invFunOn (laplace ν) (Set.Ici 0)) (Set.Ioc (ν.real {0}) 1) :=
  thm3_7_laplace_proved ν ha

/-- Theorem 3.7, the degenerate case `ν = δ₀`: `M_S^chem = 1` for every `S`. -/
theorem thm3_7_degenerate (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (ha : ν {0} = 1)
    (k : Fin L → ℝ) (S : Finset (Fin L)) :
    mChem ν k 1 S = 1 :=
  thm3_7_degenerate_proved ν ha k S

/-- Theorem 3.7(1), the Laplace-frailty identity at `q_i = 1`:
`M_S^chem = 𝓛_ν(∑_{i ∈ S} k_i) = 𝓛_ν(∑_{i ∈ S} ψ(M_i^chem))`. -/
theorem thm3_7_frailty (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (ha : ν {0} < 1)
    (k : Fin L → ℝ) (hk : ∀ i, 0 ≤ k i) (S : Finset (Fin L)) :
    mChem ν k 1 S = laplace ν (∑ i ∈ S, k i) ∧
      mChem ν k 1 S = laplace ν (∑ i ∈ S,
        Function.invFunOn (laplace ν) (Set.Ici 0) (mChem ν k 1 {i})) :=
  thm3_7_frailty_proved ν ha k hk S

/-- Theorem 3.7(2), isoreactivity monotonicity. -/
theorem thm3_7_isoreactivity (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (k : Fin L → ℝ)
    (hk : ∀ i, 0 ≤ k i) (i₁ i₂ j₁ j₂ : Fin L) (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂)
    (h₁ : mChem ν k 1 {i₁} ≤ mChem ν k 1 {j₁}) (h₂ : mChem ν k 1 {i₂} ≤ mChem ν k 1 {j₂}) :
    mChem ν k 1 {i₁, i₂} ≤ mChem ν k 1 {j₁, j₂} :=
  thm3_7_isoreactivity_proved ν k hk i₁ i₂ j₁ j₂ hi hj h₁ h₂

/-- Theorem 3.7(2): if `M_{j₁j₂} = M_{j₁} M_{j₂}` for one reactive pair then `ν` is a point mass
and every `C_{i₁i₂}^chem = 0`. -/
theorem thm3_7_point_mass (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (k : Fin L → ℝ)
    (hk : ∀ i, 0 ≤ k i) (j₁ j₂ : Fin L) (hj : j₁ ≠ j₂) (h₁ : mChem ν k 1 {j₁} < 1)
    (h₂ : mChem ν k 1 {j₂} < 1)
    (heq : mChem ν k 1 {j₁, j₂} = mChem ν k 1 {j₁} * mChem ν k 1 {j₂}) :
    (∃ d₀ : ℝ≥0, ν = Measure.dirac d₀) ∧ ∀ i₁ i₂, i₁ ≠ i₂ → cChem ν k 1 i₁ i₂ = 0 :=
  thm3_7_point_mass_proved ν k hk j₁ j₂ hj h₁ h₂ heq

/-- Theorem 3.7(3), the finite-RT-dropoff envelope:
`1 - r̃ = e^{-kd} / [1 - (1 - q)(1 - e^{-kd})]` and `0 ≤ (1 - r̃)/e^{-kd} - 1 ≤ (1 - q) r / q`. -/
theorem thm3_7_envelope (k q d : ℝ) (hk : 0 ≤ k) (hd : 0 ≤ d) (hq : 0 < q ∧ q ≤ 1) :
    1 - q * (1 - Real.exp (-(k * d))) / (1 - (1 - q) * (1 - Real.exp (-(k * d)))) =
        Real.exp (-(k * d)) / (1 - (1 - q) * (1 - Real.exp (-(k * d)))) ∧
      0 ≤ (1 - q * (1 - Real.exp (-(k * d))) / (1 - (1 - q) * (1 - Real.exp (-(k * d))))) /
          Real.exp (-(k * d)) - 1 ∧
      (1 - q * (1 - Real.exp (-(k * d))) / (1 - (1 - q) * (1 - Real.exp (-(k * d))))) /
          Real.exp (-(k * d)) - 1 ≤ (1 - q) * (1 - Real.exp (-(k * d))) / q :=
  thm3_7_envelope_proved k q d hk hd hq

/-- Theorem 3.7(3), dose-grid discretization: moving every dose to a node within `Δ/2`
(the nearest node of a uniform grid of spacing `Δ`) changes `𝓛_ν(k)` by at most `k Δ / 2`. -/
theorem thm3_7_dose_grid (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (g : ℝ≥0 → ℝ≥0)
    (hg : Measurable g) (Δ : ℝ) (hgΔ : ∀ d, |(g d : ℝ) - d| ≤ Δ / 2) (k : ℝ) (hk : 0 ≤ k) :
    |laplace ν k - laplace (ν.map g) k| ≤ k * Δ / 2 :=
  thm3_7_dose_grid_proved ν g hg Δ hgΔ k hk

/-- The nearest node of the uniform grid `Δ ℕ` lies within `Δ / 2`. -/
theorem thm3_7_uniform_grid (Δ : ℝ) (hΔ : 0 < Δ) (d : ℝ) (hd : 0 ≤ d) :
    0 ≤ Δ * round (d / Δ) ∧ |Δ * round (d / Δ) - d| ≤ Δ / 2 :=
  thm3_7_uniform_grid_proved Δ hΔ d hd

/-- Theorem 3.7(3), rate-grid discretization: moving every rate of a nonnegative rate mixture `ρ`
to a node within `Δ/2` changes `∫ e^{-k d} dρ(k)` by at most `d_max Δ / 2` for `0 ≤ d ≤ d_max`. -/
theorem thm3_7_rate_grid (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (hρ : ∀ᵐ k ∂ρ, 0 ≤ k)
    (g : ℝ → ℝ) (hg : Measurable g) (hg0 : ∀ k, 0 ≤ k → 0 ≤ g k) (Δ : ℝ)
    (hgΔ : ∀ k, |g k - k| ≤ Δ / 2) (d dmax : ℝ) (hd : 0 ≤ d) (hdmax : d ≤ dmax) :
    |(∫ k, Real.exp (-(k * d)) ∂ρ) - ∫ k, Real.exp (-(g k * d)) ∂ρ| ≤ dmax * Δ / 2 :=
  thm3_7_rate_grid_proved ρ hρ g hg hg0 Δ hgΔ d dmax hd hdmax

/-! ## Theorems 3.8, 3.9 and Corollaries 3.10, 3.11 -/

/-- Theorem 3.8: the twins `(w', p'^(1), p'^(2))` (either sign) have the same mean profile and the
same off-diagonal covariance matrix as `(w, p^(1), p^(2))`. -/
theorem thm3_8_twins (w w' s : ℝ) (p1 p2 : Fin L → ℝ) (hw : 0 < w ∧ w < 1)
    (hw' : 0 < w' ∧ w' < 1) (hs : s = 1 ∨ s = -1) :
    (∀ i, condE (twoState w' (twinHigh w w' s p1 p2) (twinLow w w' s p1 p2)) Finset.univ
        (fun x => ind (x i)) = condE (twoState w p1 p2) Finset.univ (fun x => ind (x i))) ∧
      ∀ i j, i ≠ j →
        condCov (twoState w' (twinHigh w w' s p1 p2) (twinLow w w' s p1 p2)) Finset.univ i j =
          condCov (twoState w p1 p2) Finset.univ i j :=
  thm3_8_twins_proved w w' s p1 p2 hw hw' hs

/-- Theorem 3.8: the label swap `w' = 1 - w`, `Δ' = -Δ` is the twin with the states exchanged. -/
theorem thm3_8_label_swap (w : ℝ) (p1 p2 : Fin L → ℝ) (hw : 0 < w ∧ w < 1) :
    twinHigh w (1 - w) (-1) p1 p2 = p2 ∧ twinLow w (1 - w) (-1) p1 p2 = p1 :=
  thm3_8_label_swap_proved w p1 p2 hw

/-- Theorem 3.8: for strictly interior profiles the twins are valid profiles on a non-degenerate
closed interval of `w'` around `w`, so the pairwise statistics do not identify `w`. -/
theorem thm3_8_interval (w : ℝ) (p1 p2 : Fin L → ℝ) (hw : 0 < w ∧ w < 1)
    (hp1 : ∀ i, 0 < p1 i ∧ p1 i < 1) (hp2 : ∀ i, 0 < p2 i ∧ p2 i < 1) :
    ∃ wmin wmax : ℝ, wmin < w ∧ w < wmax ∧ ∀ w' ∈ Set.Icc wmin wmax, (0 < w' ∧ w' < 1) ∧
      ∀ i, twinHigh w w' 1 p1 p2 i ∈ Set.Icc (0 : ℝ) 1 ∧
        twinLow w w' 1 p1 p2 i ∈ Set.Icc (0 : ℝ) 1 :=
  thm3_8_interval_proved w p1 p2 hw hp1 hp2

/-- Theorem 3.9: for three pairwise disjoint blocks with nonzero projected contrasts, the
bilinear bridge product is positive and `Γ = Q_ABC² / (Q_AB Q_AC Q_BC) = (1 - 2w)² / (w(1 - w))
= 1/(w(1 - w)) - 4 ≥ 0`; `max(w, 1 - w) = (1 + √(Γ/(Γ + 4)))/2` and
`|ln(w/(1 - w))| = 2 arsinh(√Γ / 2)`. -/
theorem thm3_9_occupancy (w : ℝ) (p1 p2 : Fin L → ℝ) (hw : 0 < w ∧ w < 1)
    (A B C : Finset (Fin L)) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (wt : Fin L → ℝ) (hαA : ∑ i ∈ A, wt i * (p1 i - p2 i) ≠ 0)
    (hαB : ∑ i ∈ B, wt i * (p1 i - p2 i) ≠ 0) (hαC : ∑ i ∈ C, wt i * (p1 i - p2 i) ≠ 0) :
    0 < pooled2 A B wt (condCov (twoState w p1 p2) Finset.univ) *
          pooled2 A C wt (condCov (twoState w p1 p2) Finset.univ) *
          pooled2 B C wt (condCov (twoState w p1 p2) Finset.univ) ∧
      pooled3 A B C wt (condCum3 (twoState w p1 p2) Finset.univ) ^ 2 /
          (pooled2 A B wt (condCov (twoState w p1 p2) Finset.univ) *
            pooled2 A C wt (condCov (twoState w p1 p2) Finset.univ) *
            pooled2 B C wt (condCov (twoState w p1 p2) Finset.univ)) =
        (1 - 2 * w) ^ 2 / (w * (1 - w)) ∧
      (1 - 2 * w) ^ 2 / (w * (1 - w)) = 1 / (w * (1 - w)) - 4 ∧
      0 ≤ (1 - 2 * w) ^ 2 / (w * (1 - w)) ∧
      max w (1 - w) = (1 + Real.sqrt ((1 - 2 * w) ^ 2 / (w * (1 - w)) /
        ((1 - 2 * w) ^ 2 / (w * (1 - w)) + 4))) / 2 ∧
      |Real.log (w / (1 - w))| =
        2 * Real.arsinh (Real.sqrt ((1 - 2 * w) ^ 2 / (w * (1 - w))) / 2) :=
  thm3_9_occupancy_proved w p1 p2 hw A B C hAB hAC hBC wt hαA hαB hαC

/-- Corollary 3.10, the Hölder dispersion bound: `κ_dose = E[D³]² / E[D²]³ ≥ 1`, with equality
iff `D` is almost surely constant. -/
theorem cor3_10_kappa (ρ : Measure ℝ≥0) [IsProbabilityMeasure ρ]
    (h3 : Integrable (fun d : ℝ≥0 => (d : ℝ) ^ 3) ρ) (hpos : ∀ᵐ d ∂ρ, 0 < d) :
    1 ≤ (∫ d, (d : ℝ) ^ 3 ∂ρ) ^ 2 / (∫ d, (d : ℝ) ^ 2 ∂ρ) ^ 3 ∧
      ((∫ d, (d : ℝ) ^ 3 ∂ρ) ^ 2 / (∫ d, (d : ℝ) ^ 2 ∂ρ) ^ 3 = 1 ↔
        ∃ c : ℝ≥0, ∀ᵐ d ∂ρ, d = c) :=
  cor3_10_kappa_proved ρ h3 hpos

/-- Corollary 3.10: in the linear-dose two-state law with mean-orthogonal block weights
(`w_Xᵀ p̄_X = 0`, `α_X = w_Xᵀ δ_X ≠ 0`) the dose covariances cancel:
`Q_XY = w(1-w) E[D²] α_X α_Y`, `Q_ABC = w(1-w)(1-2w) E[D³] α_A α_B α_C`, the bridge product is
positive, `Γ_orth = κ_dose (1 - 2w)² / (w(1 - w))`, and `2 arsinh(√Γ_orth / 2)` bounds the
survivor log-odds `|Λ_surv|` from above. -/
theorem cor3_10_gamma_orth (ρ : Measure ℝ≥0) [IsProbabilityMeasure ρ]
    (h3 : Integrable (fun d : ℝ≥0 => (d : ℝ) ^ 3) ρ) (hpos : ∀ᵐ d ∂ρ, 0 < d)
    (w : ℝ) (hw : 0 < w ∧ w < 1) (kbar δ : Fin L → ℝ)
    (hrate : ∀ᵐ d : ℝ≥0 ∂ρ, ∀ i, 0 ≤ (kbar i + (1 - w) * δ i) * (d : ℝ) ∧
      (kbar i + (1 - w) * δ i) * (d : ℝ) ≤ 1 ∧
      0 ≤ (kbar i - w * δ i) * (d : ℝ) ∧ (kbar i - w * δ i) * (d : ℝ) ≤ 1)
    (A B C : Finset (Fin L)) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (wt : Fin L → ℝ)
    (horthA : ∑ i ∈ A, wt i * condE (linDoseLaw ρ w kbar δ) Finset.univ (fun x => ind (x i)) = 0)
    (horthB : ∑ i ∈ B, wt i * condE (linDoseLaw ρ w kbar δ) Finset.univ (fun x => ind (x i)) = 0)
    (horthC : ∑ i ∈ C, wt i * condE (linDoseLaw ρ w kbar δ) Finset.univ (fun x => ind (x i)) = 0)
    (hαA : ∑ i ∈ A, wt i * δ i ≠ 0) (hαB : ∑ i ∈ B, wt i * δ i ≠ 0)
    (hαC : ∑ i ∈ C, wt i * δ i ≠ 0) :
    pooled2 A B wt (condCov (linDoseLaw ρ w kbar δ) Finset.univ) =
        w * (1 - w) * (∫ d, (d : ℝ) ^ 2 ∂ρ) * (∑ i ∈ A, wt i * δ i) * (∑ i ∈ B, wt i * δ i) ∧
      pooled2 A C wt (condCov (linDoseLaw ρ w kbar δ) Finset.univ) =
        w * (1 - w) * (∫ d, (d : ℝ) ^ 2 ∂ρ) * (∑ i ∈ A, wt i * δ i) * (∑ i ∈ C, wt i * δ i) ∧
      pooled2 B C wt (condCov (linDoseLaw ρ w kbar δ) Finset.univ) =
        w * (1 - w) * (∫ d, (d : ℝ) ^ 2 ∂ρ) * (∑ i ∈ B, wt i * δ i) * (∑ i ∈ C, wt i * δ i) ∧
      pooled3 A B C wt (condCum3 (linDoseLaw ρ w kbar δ) Finset.univ) =
        w * (1 - w) * (1 - 2 * w) * (∫ d, (d : ℝ) ^ 3 ∂ρ) * (∑ i ∈ A, wt i * δ i) *
          (∑ i ∈ B, wt i * δ i) * (∑ i ∈ C, wt i * δ i) ∧
      0 < pooled2 A B wt (condCov (linDoseLaw ρ w kbar δ) Finset.univ) *
          pooled2 A C wt (condCov (linDoseLaw ρ w kbar δ) Finset.univ) *
          pooled2 B C wt (condCov (linDoseLaw ρ w kbar δ) Finset.univ) ∧
      pooled3 A B C wt (condCum3 (linDoseLaw ρ w kbar δ) Finset.univ) ^ 2 /
          (pooled2 A B wt (condCov (linDoseLaw ρ w kbar δ) Finset.univ) *
            pooled2 A C wt (condCov (linDoseLaw ρ w kbar δ) Finset.univ) *
            pooled2 B C wt (condCov (linDoseLaw ρ w kbar δ) Finset.univ)) =
        (∫ d, (d : ℝ) ^ 3 ∂ρ) ^ 2 / (∫ d, (d : ℝ) ^ 2 ∂ρ) ^ 3 *
          ((1 - 2 * w) ^ 2 / (w * (1 - w))) ∧
      |Real.log (w / (1 - w))| ≤ 2 * Real.arsinh (Real.sqrt
        (pooled3 A B C wt (condCum3 (linDoseLaw ρ w kbar δ) Finset.univ) ^ 2 /
          (pooled2 A B wt (condCov (linDoseLaw ρ w kbar δ) Finset.univ) *
            pooled2 A C wt (condCov (linDoseLaw ρ w kbar δ) Finset.univ) *
            pooled2 B C wt (condCov (linDoseLaw ρ w kbar δ) Finset.univ))) / 2) :=
  cor3_10_gamma_orth_proved ρ h3 hpos w hw kbar δ hrate A B C hAB hAC hBC wt horthA horthB horthC hαA hαB hαC

/-- Corollary 3.11: for any three disjoint blocks and any real weights,
`Q_AB Q_AC Q_BC = w³(1 - w)³ α_A² α_B² α_C² ≥ 0` in the two-state law. -/
theorem cor3_11_bridge_sign (w : ℝ) (p1 p2 : Fin L → ℝ) (hw : 0 < w ∧ w < 1)
    (A B C : Finset (Fin L))
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) (wt : Fin L → ℝ) :
    pooled2 A B wt (condCov (twoState w p1 p2) Finset.univ) *
          pooled2 A C wt (condCov (twoState w p1 p2) Finset.univ) *
          pooled2 B C wt (condCov (twoState w p1 p2) Finset.univ) =
        w ^ 3 * (1 - w) ^ 3 * (∑ i ∈ A, wt i * (p1 i - p2 i)) ^ 2 *
          (∑ i ∈ B, wt i * (p1 i - p2 i)) ^ 2 * (∑ i ∈ C, wt i * (p1 i - p2 i)) ^ 2 ∧
      0 ≤ pooled2 A B wt (condCov (twoState w p1 p2) Finset.univ) *
          pooled2 A C wt (condCov (twoState w p1 p2) Finset.univ) *
          pooled2 B C wt (condCov (twoState w p1 p2) Finset.univ) :=
  cor3_11_bridge_sign_proved w p1 p2 hw A B C hAB hAC hBC wt

/-! ## Theorem 3.12 -/

/-- Theorem 3.12: `D_KL(a ‖ μ)` decreases strictly on `(0, a)` from `+∞` to `0`. -/
theorem thm3_12_kl (a : ℝ) (ha : 0 < a ∧ a ≤ 1) :
    StrictAntiOn (klBern a) (Set.Ioo 0 a) ∧ Tendsto (klBern a) (𝓝[>] 0) atTop ∧
      Tendsto (klBern a) (𝓝[<] a) (𝓝 0) :=
  thm3_12_kl_proved a ha

/-- Theorem 3.12: `μ_trunc` is the unique root of `L_act D_KL(a ‖ μ) = ln(1/τ_max)` in `(0, a)`
(`a = ηL / L_act`), and on `(0, a)` the Chernoff constraint `B_Ch(μ) ≤ τ_max` holds iff
`μ ≤ μ_trunc`. -/
theorem thm3_12_trunc (a : ℝ) (ha : 0 < a ∧ a ≤ 1) (n : ℝ) (hn : 0 < n) (τ : ℝ)
    (hτ : 0 < τ ∧ τ < 1) :
    ∃! μt : ℝ, μt ∈ Set.Ioo 0 a ∧ n * klBern a μt = Real.log (1 / τ) ∧
      ∀ μ ∈ Set.Ioo 0 a, (Real.exp (-(n * klBern a μ)) ≤ τ ↔ μ ≤ μt) :=
  thm3_12_trunc_proved a ha n hn τ hτ

/-- Theorem 3.12, the inclusive boundary `ηL = L_act`: `B_Ch(μ) = μ^{L_act}` and
`μ_trunc = τ_max^{1/L_act}`. -/
theorem thm3_12_trunc_boundary (n : ℝ) (hn : 0 < n) (τ : ℝ) (hτ : 0 < τ ∧ τ < 1) :
    (∀ μ ∈ Set.Ioo (0 : ℝ) 1, Real.exp (-(n * klBern 1 μ)) = μ ^ n) ∧
      τ ^ (1 / n) ∈ Set.Ioo (0 : ℝ) 1 ∧ n * klBern 1 (τ ^ (1 / n)) = Real.log (1 / τ) :=
  thm3_12_trunc_boundary_proved n hn τ hτ

/-- Theorem 3.12 (15): on `(0, m]`, `m = min(μ_trunc, μ_max)`, the surrogate SNR factor
`μ^{3/2} e^{-(1/2)(1-q) L_act μ}` has the unique maximizer `μ* = min(3/((1 - q) L_act), m)`. -/
theorem thm3_12_optimum (q Lact m : ℝ) (hq : 0 < q ∧ q < 1) (hL : 0 < Lact) (hm : 0 < m) :
    min (3 / ((1 - q) * Lact)) m ∈ Set.Ioc 0 m ∧
      ∀ μ ∈ Set.Ioc 0 m, μ ≠ min (3 / ((1 - q) * Lact)) m →
        snrFactor q Lact μ < snrFactor q Lact (min (3 / ((1 - q) * Lact)) m) :=
  thm3_12_optimum_proved q Lact m hq hL hm

/-! ## Further claims -/

/-- Remark 3.3: over the cap-free cone the program value equals the orthant statistic, for far
pairs `i < j` with positive standard errors. -/
theorem rem3_3_free_eq_orth (P : Finset (Fin L × Fin L)) (Chat sig : Fin L → Fin L → ℝ)
    (hP : ∀ ij ∈ P, ij.1 < ij.2) (hsig : ∀ ij ∈ P, 0 < sig ij.1 ij.2) :
    tStarFree P Chat sig = zOrth P Chat sig :=
  rem3_3_free_eq_orth_proved P Chat sig hP hsig

/-- Remark 3.3: a symmetric matrix with nonnegative off-diagonal entries, completed with its
off-diagonal row sums on the diagonal, lies in `K_DNN`. -/
theorem rem3_3_completion (M : Matrix (Fin L) (Fin L) ℝ) (hM : M.IsSymm)
    (hoff : ∀ i j, i ≠ j → 0 ≤ M i j) :
    InKdnn (Matrix.of fun i j => if i = j then ∑ l ∈ Finset.univ.erase i, M i l else M i j) :=
  rem3_3_completion_proved M hM hoff

/-- Theorem 3.4(2)(a): with pre-RT background errors independent across sites, Theorem 3.1 holds
on the observed calls. -/
theorem thm3_4_pre_rt_independent (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (k q e : Fin L → ℝ)
    (hk : ∀ i, 0 ≤ k i) (hq : ∀ i, 0 < q i ∧ q i ≤ 1) (he : ∀ i, 0 ≤ e i ∧ e i ≤ 1) :
    ∃ S : Matrix (Fin L) (Fin L) ℝ,
      InFdnn (bernCap fun i => condE (obsPreMass ν k q e) Finset.univ fun y => ind (y i)) S ∧
        ∀ i j, i ≠ j → S i j = condCov (obsPreMass ν k q e) Finset.univ i j :=
  thm3_4_pre_rt_independent_proved ν k q e hk hq he

/-- Theorem 3.4(2)(b), bound (8): `d_TV ≤ 1 - 1/E_ind[Ψ] ≤ E_ind[∏(1 + (1-q)/q X E) - 1]`. -/
theorem thm3_4_tv_bound (πX πE : (Fin L → Bool) → ℝ) (q : Fin L → ℝ)
    (hX : ∀ x, 0 ≤ πX x) (hX1 : ∑ x, πX x = 1) (hE : ∀ e, 0 ≤ πE e) (hE1 : ∑ e, πE e = 1)
    (hq : ∀ l, 0 < q l ∧ q l ≤ 1) :
    tvPre πX πE q ≤ 1 - 1 / (∑ xe : (Fin L → Bool) × (Fin L → Bool),
        πX xe.1 * πE xe.2 * psiCoupling q xe.1 xe.2) ∧
      1 - 1 / (∑ xe : (Fin L → Bool) × (Fin L → Bool),
          πX xe.1 * πE xe.2 * psiCoupling q xe.1 xe.2) ≤
        ∑ xe : (Fin L → Bool) × (Fin L → Bool), πX xe.1 * πE xe.2 *
          ((∏ l, (1 + (1 - q l) / q l * ind (xe.1 l) * ind (xe.2 l))) - 1) :=
  thm3_4_tv_bound_proved πX πE q hX hX1 hE hE1 hq

/-- Theorem 3.4(2)(b), bounds (9) and (10): the background-inverted covariance computed from the
pre-RT law differs from the true chemical covariance by the displayed denominator-propagated
multiples of `d_TV`; clipping the singleton ratios to `[0, 1]` removes the quadratic term. -/
theorem thm3_4_cov_perturbation (πX πE : (Fin L → Bool) → ℝ) (q : Fin L → ℝ)
    (hX : ∀ x, 0 ≤ πX x) (hX1 : ∑ x, πX x = 1) (hE : ∀ e, 0 ≤ πE e) (hE1 : ∑ e, πE e = 1)
    (hq : ∀ l, 0 < q l ∧ q l ≤ 1) (i j : Fin L) (hij : i ≠ j) (h00 : 0 < lawZeros πE {i, j}) :
    |(preZeros πX πE q {i, j} / lawZeros πE {i, j} -
          preZeros πX πE q {i} / lawZeros πE {i} * (preZeros πX πE q {j} / lawZeros πE {j})) -
        (lawZeros πX {i, j} - lawZeros πX {i} * lawZeros πX {j})| ≤
      tvPre πX πE q * (1 / lawZeros πE {i, j} + 1 / lawZeros πE {i} + 1 / lawZeros πE {j}) +
        tvPre πX πE q ^ 2 / (lawZeros πE {i} * lawZeros πE {j}) ∧
    tvPre πX πE q * (1 / lawZeros πE {i, j} + 1 / lawZeros πE {i} + 1 / lawZeros πE {j}) +
        tvPre πX πE q ^ 2 / (lawZeros πE {i} * lawZeros πE {j}) ≤
      3 * tvPre πX πE q / lawZeros πE {i, j} +
        tvPre πX πE q ^ 2 / (lawZeros πE {i} * lawZeros πE {j}) ∧
    |(preZeros πX πE q {i, j} / lawZeros πE {i, j} -
          max 0 (min 1 (preZeros πX πE q {i} / lawZeros πE {i})) *
            max 0 (min 1 (preZeros πX πE q {j} / lawZeros πE {j}))) -
        (lawZeros πX {i, j} - lawZeros πX {i} * lawZeros πX {j})| ≤
      tvPre πX πE q * (1 / lawZeros πE {i, j} + 1 / lawZeros πE {i} + 1 / lawZeros πE {j}) ∧
    tvPre πX πE q * (1 / lawZeros πE {i, j} + 1 / lawZeros πE {i} + 1 / lawZeros πE {j}) ≤
      3 * tvPre πX πE q / lawZeros πE {i, j} :=
  thm3_4_cov_perturbation_proved πX πE q hX hX1 hE hE1 hq i j hij h00

/-- Theorem 3.5(1), the Poisson limit: uniformly over rate vectors with total `λ` and every rate
at most `η`, `Cov(X_i, X_j | M_all ≥ 2) / (p_i p_j)` is within `ε` of
`e^{-λ}(1 - λ - e^{-λ}) / (1 - (1 + λ)e^{-λ})²`, which is negative. -/
theorem thm3_5_poisson_limit (lam : ℝ) (hlam : 0 < lam) (ε : ℝ) (hε : 0 < ε) :
    Real.exp (-lam) * (1 - lam - Real.exp (-lam)) / (1 - (1 + lam) * Real.exp (-lam)) ^ 2 < 0 ∧
    ∃ η : ℝ, 0 < η ∧ ∀ (n : ℕ) (p : Fin n → ℝ), (∀ l, 0 < p l ∧ p l ≤ η) → ∑ l, p l = lam →
      ∀ i j : Fin n, i ≠ j →
        |condCov (prodBern p) (atLeast Finset.univ 2) i j / (p i * p j) -
          Real.exp (-lam) * (1 - lam - Real.exp (-lam)) /
            (1 - (1 + lam) * Real.exp (-lam)) ^ 2| ≤ ε :=
  thm3_5_poisson_limit_proved lam hlam ε hε

/-- Theorem 3.5(1), the diffuse small-rate asymptotic: `Cov(X_i, X_j | M_all ≥ 2) ∼ -2 p_i p_j/λ²`
as `λ → 0` with `max_l p_l / λ → 0`. -/
theorem thm3_5_diffuse_limit (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ (n : ℕ) (p : Fin n → ℝ), (∀ l, 0 < p l) → ∑ l, p l ≤ η →
      (∀ l, p l ≤ η * ∑ m, p m) → ∀ i j : Fin n, i ≠ j →
        |condCov (prodBern p) (atLeast Finset.univ 2) i j * (∑ m, p m) ^ 2 / (p i * p j) + 2| ≤
          ε :=
  thm3_5_diffuse_limit_proved ε hε

/-- Theorem 3.5(1): for `L = 3` equal rates the limit is `-1/9` (not `-2 p_i p_j / λ² = -2/9`). -/
theorem thm3_5_three_equal_limit :
    Tendsto (fun t : ℝ => condCov (prodBern fun _ : Fin 3 => t) (atLeast Finset.univ 2) 0 1)
      (𝓝[>] 0) (𝓝 (-1 / 9)) :=
  thm3_5_three_equal_limit_proved

/-- Theorem 3.5(3): at fixed dose an inclusive upper cap `M_all ≤ M_max` with `m₀ + 1 ≤ M_max < L`
re-couples the focal pair and makes its covariance strictly negative. -/
theorem thm3_5_inclusive_cap (p : Fin L → ℝ) (hp : ∀ l, 0 < p l ∧ p l < 1) (i j : Fin L)
    (hij : i ≠ j) (m₀ Mmax : ℕ) (hm₀ : m₀ + 2 ≤ L) (h₁ : m₀ + 1 ≤ Mmax) (h₂ : Mmax < L) :
    condCov (prodBern p) (Finset.univ.filter fun x =>
      m₀ ≤ hits x ((Finset.univ.erase i).erase j) ∧ hits x Finset.univ ≤ Mmax) i j < 0 :=
  thm3_5_inclusive_cap_proved p hp i j hij m₀ Mmax hm₀ h₁ h₂

/-- Theorem 3.5(3): at the degenerate boundary `M_max = m₀` the covariance is `0`. -/
theorem thm3_5_inclusive_cap_boundary (p : Fin L → ℝ) (i j : Fin L) (hij : i ≠ j) (m₀ : ℕ) :
    condCov (prodBern p) (Finset.univ.filter fun x =>
      m₀ ≤ hits x ((Finset.univ.erase i).erase j) ∧ hits x Finset.univ ≤ m₀) i j = 0 :=
  thm3_5_inclusive_cap_boundary_proved p i j hij m₀

/-- Theorem 3.5(3)(b), pre-RT regime: L2O nonnegativity for the observed calls. -/
theorem thm3_5_l2o_observed_pre (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (k q e : Fin L → ℝ)
    (hk : ∀ i, 0 ≤ k i) (hq : ∀ i, 0 < q i ∧ q i ≤ 1) (he : ∀ i, 0 ≤ e i ∧ e i ≤ 1)
    (i j : Fin L) (hij : i ≠ j) (A : Finset (Fin L → Bool))
    (hA : ∀ x y : Fin L → Bool, (∀ l, l ≠ i → l ≠ j → x l = y l) → (x ∈ A ↔ y ∈ A))
    (hpos : 0 < massOf (obsPreMass ν k q e) A) :
    0 ≤ condCov (obsPreMass ν k q e) A i j :=
  thm3_5_l2o_observed_pre_proved ν k q e hk hq he i j hij A hA hpos

/-- Theorem 3.5(3)(b), post-RT regime: L2O nonnegativity for the observed calls. -/
theorem thm3_5_l2o_observed_post (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (k q e : Fin L → ℝ)
    (hk : ∀ i, 0 ≤ k i) (hq : ∀ i, 0 < q i ∧ q i ≤ 1) (he : ∀ i, 0 ≤ e i ∧ e i ≤ 1)
    (i j : Fin L) (hij : i ≠ j) (A : Finset (Fin L → Bool))
    (hA : ∀ x y : Fin L → Bool, (∀ l, l ≠ i → l ≠ j → x l = y l) → (x ∈ A ↔ y ∈ A))
    (hpos : 0 < massOf (obsPostMass ν k q e) A) :
    0 ≤ condCov (obsPostMass ν k q e) A i j :=
  thm3_5_l2o_observed_post_proved ν k q e hk hq he i j hij A hA hpos

/-- Theorem 3.12: `c₃ > 0` for nonempty blocks, signs `±1`, `w ∈ (0,1)` and
`0 < δ_rel < min(1/w, 1/(1-w))`. -/
theorem thm3_12_c3_pos (w δ : ℝ) (hw : 0 < w ∧ w < 1) (hδ : 0 < δ) (hδw : δ < 1 / w)
    (hδw' : δ < 1 / (1 - w)) (s : Fin L → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (A B C : Finset (Fin L)) (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) :
    0 < cThree w δ s A B C :=
  thm3_12_c3_pos_proved w δ hw hδ hδw hδw' s hs A B C hA hB hC

/-- Theorem 3.2(1), weak duality: every dual-feasible point has objective at most `t*(u)`. -/
theorem thm3_2_weak_duality (P : Finset (Fin L × Fin L)) (Chat sig : Fin L → Fin L → ℝ)
    (u : Fin L → ℝ) (hu : ∀ i, 0 < u i) (hsig : ∀ ij ∈ P, 0 < sig ij.1 ij.2)
    (hP : ∀ ij ∈ P, ij.1 < ij.2) (Y W : Matrix (Fin L) (Fin L) ℝ) (lam : Fin L → ℝ)
    (wp wm : Fin L → Fin L → ℝ) (hfeas : DualFeasible P sig Y W lam wp wm) :
    dualValue P Chat u lam wp wm ≤ tStar P Chat sig u :=
  thm3_2_weak_duality_proved P Chat sig u hu hsig hP Y W lam wp wm hfeas

/-- Theorem 3.2(1), strong duality: some dual-feasible point attains `t*(u)`; every dual point
attaining it has `∑ σ_ij (w⁺_ij + w⁻_ij) = 1` when `t*(u) > 0`; the all-zero dual attains it when
`t*(u) = 0`. -/
theorem thm3_2_strong_duality (P : Finset (Fin L × Fin L)) (Chat sig : Fin L → Fin L → ℝ)
    (u : Fin L → ℝ) (hu : ∀ i, 0 < u i) (hsig : ∀ ij ∈ P, 0 < sig ij.1 ij.2)
    (hP : ∀ ij ∈ P, ij.1 < ij.2) :
    (∃ (Y W : Matrix (Fin L) (Fin L) ℝ) (lam : Fin L → ℝ) (wp wm : Fin L → Fin L → ℝ),
        DualFeasible P sig Y W lam wp wm ∧ dualValue P Chat u lam wp wm = tStar P Chat sig u) ∧
      (∀ (Y W : Matrix (Fin L) (Fin L) ℝ) (lam : Fin L → ℝ) (wp wm : Fin L → Fin L → ℝ),
        DualFeasible P sig Y W lam wp wm → dualValue P Chat u lam wp wm = tStar P Chat sig u →
          0 < tStar P Chat sig u →
            ∑ ij ∈ P, sig ij.1 ij.2 * (wp ij.1 ij.2 + wm ij.1 ij.2) = 1) ∧
      (tStar P Chat sig u = 0 →
        DualFeasible P sig 0 0 0 0 0 ∧ dualValue P Chat u 0 0 0 = tStar P Chat sig u) :=
  thm3_2_strong_duality_proved P Chat sig u hu hsig hP

end RnaCone
