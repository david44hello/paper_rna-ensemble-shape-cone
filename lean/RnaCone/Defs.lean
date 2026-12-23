-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Topology.Order.Basic

/-!
# Definitions

All definitions that the statements use, in one file. A read is a vector `x : Fin L → Bool` of mutation calls (`true` = mutated). Every model
of the paper gives a nonnegative weight to each read, and means, covariances and third central moments given an event (a finite set of reads)
are weighted averages over it. No step of a proof is built into these definitions.

The single-structure null `H₀` (Definition 2.1): a dose `D ∼ ν`, any Borel probability measure on `[0, ∞)`; given `D = d` independent adducts
with the probabilities `1 - exp(-k_i d)`; each adduct is read through with probability `q_i`, so a read survives with probability `∏ q_i ^ X_i`.
-/

@[expose] public section

namespace RnaCone

open MeasureTheory
open scoped NNReal

variable {L : ℕ}

/-- The call of one site as a real number: `1` if mutated, `0` if not. -/
def ind (b : Bool) : ℝ := if b then 1 else 0

/-- The number of mutated sites of the read `x` inside the site set `T`. -/
def hits (x : Fin L → Bool) (T : Finset (Fin L)) : ℕ := (T.filter fun l => x l = true).card

/-- The reads with at least `m` mutated sites inside `T`. -/
def atLeast (T : Finset (Fin L)) (m : ℕ) : Finset (Fin L → Bool) := Finset.univ.filter fun x => m ≤ hits x T

/-- The total weight of the event `A` (its probability, when the weights sum to one). -/
def massOf (w : (Fin L → Bool) → ℝ) (A : Finset (Fin L → Bool)) : ℝ := ∑ x ∈ A, w x

/-- `E[f(X) | X ∈ A]` for the read law with weights `w`, if `A` has positive weight (otherwise `0`, also in the next definitions). -/
noncomputable def condE (w : (Fin L → Bool) → ℝ) (A : Finset (Fin L → Bool)) (f : (Fin L → Bool) → ℝ) : ℝ := (∑ x ∈ A, f x * w x) / massOf w A

/-- `Cov(X_i, X_j | X ∈ A)` for the read law with weights `w`. -/
noncomputable def condCov (w : (Fin L → Bool) → ℝ) (A : Finset (Fin L → Bool)) (i j : Fin L) : ℝ := condE w A (fun x => ind (x i) * ind (x j)) -
    condE w A (fun x => ind (x i)) * condE w A (fun x => ind (x j))

/-- The third central moment `E[(X_i - p_i)(X_j - p_j)(X_k - p_k) | X ∈ A]`. -/
noncomputable def condCum3 (w : (Fin L → Bool) → ℝ) (A : Finset (Fin L → Bool)) (i j k : Fin L) :
    ℝ := condE w A (fun x => (ind (x i) - condE w A (fun y => ind (y i))) * (ind (x j) - condE w A (fun y => ind (y j))) *
    (ind (x k) - condE w A (fun y => ind (y k))))

/-- The product-Bernoulli law: independent sites, site `l` mutated with probability `p l ∈ [0, 1]`. -/
def prodBern (p : Fin L → ℝ) (x : Fin L → Bool) : ℝ := ∏ l, if x l then p l else 1 - p l

/-- The homogeneous-dose two-state switch (Theorems 3.8 and 3.9, Corollary 3.11), conditional on read survival: state 1 with probability `w`, and given the
state the sites are independent with rates `p1` (state 1) or `p2` (state 2). -/
def twoState (w : ℝ) (p1 p2 : Fin L → ℝ) (x : Fin L → Bool) : ℝ := w * prodBern p1 x + (1 - w) * prodBern p2 x

/-- The linear-dose two-state law of Corollary 3.10: dose `D ∼ ρ` independent of the state; given state 1 (probability `w`) the rates are `(k̄_i + (1 - w) δ_i)
D`, given state 2 they are `(k̄_i - w δ_i) D`, i.e. `(k̄_i + (Z - w) δ_i) D` with `Z ∈ {1, 0}`. Meant for rates that lie in `[0, 1]` almost surely. -/
noncomputable def linDoseLaw (ρ : Measure ℝ≥0) (w : ℝ) (kbar δ : Fin L → ℝ) (x : Fin L → Bool) : ℝ :=
  ∫ d, (w * prodBern (fun i => (kbar i + (1 - w) * δ i) * d) x + (1 - w) * prodBern (fun i => (kbar i - w * δ i) * d) x) ∂ρ

/-- The gauge factor `±√(w(1-w) / (w'(1-w')))` of Theorem 3.8, for `w, w' ∈ (0, 1)` and `s = ±1`. -/
noncomputable def gaugeScale (w w' s : ℝ) : ℝ := s * Real.sqrt (w * (1 - w) / (w' * (1 - w')))

/-- The twin state-1 profile `p'^(1) = p̄ + (1 - w') Δ'` of Theorem 3.8. -/
noncomputable def twinHigh (w w' s : ℝ) (p1 p2 : Fin L → ℝ) (i : Fin L) : ℝ := (w * p1 i + (1 - w) * p2 i) + (1 - w') * (gaugeScale w w' s * (p1 i - p2 i))

/-- The twin state-2 profile `p'^(2) = p̄ - w' Δ'` of Theorem 3.8. -/
noncomputable def twinLow (w w' s : ℝ) (p1 p2 : Fin L → ℝ) (i : Fin L) : ℝ := (w * p1 i + (1 - w) * p2 i) - w' * (gaugeScale w w' s * (p1 i - p2 i))

/-- The pooled bilinear cumulant `Q_XY = ∑_{i ∈ X, j ∈ Y} w_i w_j K_ij`. -/
def pooled2 (X Y : Finset (Fin L)) (wt : Fin L → ℝ) (K : Fin L → Fin L → ℝ) : ℝ := ∑ i ∈ X, ∑ j ∈ Y, wt i * wt j * K i j

/-- The pooled trilinear cumulant `Q_ABC = ∑_{i ∈ A, j ∈ B, k ∈ C} w_i w_j w_k T_ijk`. -/
def pooled3 (A B C : Finset (Fin L)) (wt : Fin L → ℝ) (T : Fin L → Fin L → Fin L → ℝ) : ℝ := ∑ i ∈ A, ∑ j ∈ B, ∑ k ∈ C, wt i * wt j * wt k * T i j k

/-- Pre-RT adduct probability at site `i` and dose `d`: `r_i(d) = 1 - exp(-k_i d)`, `k_i ≥ 0`. -/
noncomputable def adductProb (k : Fin L → ℝ) (i : Fin L) (d : ℝ≥0) : ℝ := 1 - Real.exp (-(k i * d))

/-- `P(X = x, S = 1 | D = d)` under `H₀`: independent adducts, read-through probability `q_i` per adduct. -/
noncomputable def survWeight (k q : Fin L → ℝ) (d : ℝ≥0) (x : Fin L → Bool) : ℝ := ∏ i, if x i then q i * adductProb k i d else 1 - adductProb k i d

/-- `P(X = x, S = 1)` under `H₀`: the dose integrated against `ν`. Conditioning on read survival `S = 1` is `condE (survMass ν k q)`. -/
noncomputable def survMass (ν : Measure ℝ≥0) (k q : Fin L → ℝ) (x : Fin L → Bool) : ℝ := ∫ d, survWeight k q d x ∂ν

/-- `p_i^chem = P(X_i = 1 | S = 1)` under `H₀`. -/
noncomputable def pChem (ν : Measure ℝ≥0) (k q : Fin L → ℝ) (i : Fin L) : ℝ := condE (survMass ν k q) Finset.univ fun x => ind (x i)

/-- `C_ij^chem = Cov(X_i, X_j | S = 1)` under `H₀`. -/
noncomputable def cChem (ν : Measure ℝ≥0) (k q : Fin L → ℝ) (i j : Fin L) : ℝ := condCov (survMass ν k q) Finset.univ i j

/-- `M_S^chem = E[∏_{i ∈ S} (1 - X_i) | S = 1]`: the probability of no adduct on the site set `S` among surviving reads, under `H₀`. -/
noncomputable def mChem (ν : Measure ℝ≥0) (k q : Fin L → ℝ) (S : Finset (Fin L)) : ℝ := condE (survMass ν k q) Finset.univ fun x => ∏ i ∈ S, (1 - ind (x i))

/-- The doubly nonnegative cone `K_DNN`: positive semidefinite with nonnegative entries. -/
def InKdnn (S : Matrix (Fin L) (Fin L) ℝ) : Prop := S.PosSemidef ∧ ∀ i j, 0 ≤ S i j

/-- The variance-capped set `F_DNN(u)`: `K_DNN` with diagonal entries at most `u_i`. -/
def InFdnn (u : Fin L → ℝ) (S : Matrix (Fin L) (Fin L) ℝ) : Prop := InKdnn S ∧ ∀ i, S i i ≤ u i

/-- The Bernoulli caps `p_i (1 - p_i)`, so that `F_DNN(p) = InFdnn (bernCap p)`. -/
def bernCap (p : Fin L → ℝ) : Fin L → ℝ := fun i => p i * (1 - p i)

/-- The minimum-violation program (2): the infimum of all `t ≥ 0` such that some `Σ ∈ F_DNN(u)` is within `t σ_ij` of `Ĉ_ij` on every far pair `(i, j) ∈ P`.
Meant for positive standard errors and caps `≥ 0`; without a possible `t` the value is `0`. -/
noncomputable def tStar (P : Finset (Fin L × Fin L)) (Chat sig : Fin L → Fin L → ℝ) (u : Fin L → ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ ∃ S : Matrix (Fin L) (Fin L) ℝ, InFdnn u S ∧ ∀ ij ∈ P, |S ij.1 ij.2 - Chat ij.1 ij.2| ≤ t * sig ij.1 ij.2}

/-- The same program over the cap-free cone `K_DNN` (`u_i = ∞`). -/
noncomputable def tStarFree (P : Finset (Fin L × Fin L)) (Chat sig : Fin L → Fin L → ℝ) : ℝ := sInf {t : ℝ | 0 ≤ t ∧ ∃ S : Matrix (Fin L) (Fin L) ℝ, InKdnn S ∧
    ∀ ij ∈ P, |S ij.1 ij.2 - Chat ij.1 ij.2| ≤ t * sig ij.1 ij.2}

/-- The simultaneous upper confidence caps (3): the largest `p (1 - p)` over the clipped interval `[p̂_i - z σ_{p,i}, p̂_i + z σ_{p,i}] ∩ [0, 1]` (`0` if this
is empty). -/
noncomputable def uCap (phat sp : Fin L → ℝ) (z : ℝ) (i : Fin L) : ℝ :=
  sSup ((fun p : ℝ => p * (1 - p)) '' (Set.Icc (phat i - z * sp i) (phat i + z * sp i) ∩ Set.Icc 0 1))

/-- The Slater point `ε I + ε 1 1ᵀ` of the proof of Theorem 3.2. -/
def slaterPoint (ε : ℝ) : Matrix (Fin L) (Fin L) ℝ := ε • (1 : Matrix (Fin L) (Fin L) ℝ) + ε • Matrix.of fun _ _ => 1

/-- The Laplace transform `𝓛_ν(s) = ∫ e^{-s d} dν(d)` of a dose law `ν` on `[0, ∞)`, for `s ≥ 0`. -/
noncomputable def laplace (ν : Measure ℝ≥0) (s : ℝ) : ℝ := ∫ d, Real.exp (-(s * d)) ∂ν

/-- The Bernoulli Kullback-Leibler divergence `D_KL(a ‖ μ)`, for `a ∈ [0, 1]` and `μ ∈ (0, 1)`. -/
noncomputable def klBern (a μ : ℝ) : ℝ := a * Real.log (a / μ) + (1 - a) * Real.log ((1 - a) / (1 - μ))

/-- The symmetric unit matrix `E_ij + E_ji`. -/
def symUnit (i j : Fin L) : Matrix (Fin L) (Fin L) ℝ := Matrix.of fun a b => (if a = i ∧ b = j then 1 else 0) + (if a = j ∧ b = i then 1 else 0)

/-- Dual feasibility for (2): the sign conditions, `∑ σ_ij (w⁺_ij + w⁻_ij) ≤ 1`, and `Y + W - diag(λ) + (1/2) ∑ (w⁻_ij - w⁺_ij)(E_ij + E_ji) = 0`. -/
def DualFeasible (P : Finset (Fin L × Fin L)) (sig : Fin L → Fin L → ℝ) (Y W : Matrix (Fin L) (Fin L) ℝ) (lam : Fin L → ℝ) (wp wm : Fin L → Fin L → ℝ) : Prop :=
  Y.PosSemidef ∧ (∀ i j, 0 ≤ W i j) ∧ (∀ i, 0 ≤ lam i) ∧ (∀ ij ∈ P, 0 ≤ wp ij.1 ij.2 ∧ 0 ≤ wm ij.1 ij.2) ∧
    ∑ ij ∈ P, sig ij.1 ij.2 * (wp ij.1 ij.2 + wm ij.1 ij.2) ≤ 1 ∧ Y + W - Matrix.diagonal lam +
      (1 / 2 : ℝ) • ∑ ij ∈ P, (wm ij.1 ij.2 - wp ij.1 ij.2) • symUnit ij.1 ij.2 = 0

/-- The dual objective `∑ (w⁻_ij - w⁺_ij) Ĉ_ij - ∑ λ_i u_i`. -/
def dualValue (P : Finset (Fin L × Fin L)) (Chat : Fin L → Fin L → ℝ) (u lam : Fin L → ℝ) (wp wm : Fin L → Fin L → ℝ) : ℝ :=
  ∑ ij ∈ P, (wm ij.1 ij.2 - wp ij.1 ij.2) * Chat ij.1 ij.2 - ∑ i, lam i * u i

section Masking

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- Every call is `0` or `1`. -/
def Binary (X : Ω → ι → ℝ) : Prop := ∀ ω i, X ω i = 0 ∨ X ω i = 1

/-- The observed call `Y_i = max(X_i, E_i)`. -/
def mask (X E : Ω → ι → ℝ) (ω : Ω) (i : ι) : ℝ := max (X ω i) (E ω i)

/-- `P_{0⋯0}(S) = E[∏_{i ∈ S} (1 - X_i)]`, the probability of no call on `S` for measurable `0/1`-valued calls. -/
noncomputable def zeros (μ : Measure Ω) (X : Ω → ι → ℝ) (S : Finset ι) : ℝ := ∫ ω, ∏ i ∈ S, (1 - X ω i) ∂μ

/-- The mean `E[X_i]`. -/
noncomputable def meanOf (μ : Measure Ω) (X : Ω → ι → ℝ) (i : ι) : ℝ := ∫ ω, X ω i ∂μ

/-- The third central moment `E[(X_i - E X_i)(X_j - E X_j)(X_k - E X_k)]`. -/
noncomputable def central3 (μ : Measure Ω) (X : Ω → ι → ℝ) (i j k : ι) : ℝ := ∫ ω, (X ω i - meanOf μ X i) * (X ω j - meanOf μ X j) * (X ω k - meanOf μ X k) ∂μ

end Masking

/-- Pre-RT regime of Theorem 3.5(3)(b): `P(Y = y, S = 1 | D = d)` for the observed call `Y_l = max(X_l, E_l)`, background `E_l ∼ Bern(e_l)` independent across
sites and of `(D, X)`, and survival `P(S = 1 | Y) = ∏ q_l ^ Y_l`. -/
noncomputable def obsPreWeight (k q e : Fin L → ℝ) (d : ℝ≥0) (y : Fin L → Bool) : ℝ := ∏ l, if y l then q l * (1 - (1 - e l) * Real.exp (-(k l * d)))
    else (1 - e l) * Real.exp (-(k l * d))

/-- Post-RT regime of Theorem 3.5(3)(b): survival `P(S = 1 | X) = ∏ q_l ^ X_l` and the background `E_l ∼ Bern(e_l)`, independent across sites, independent of
`(D, X, S)`. -/
noncomputable def obsPostWeight (k q e : Fin L → ℝ) (d : ℝ≥0) (y : Fin L → Bool) : ℝ := ∏ l, if y l then q l * adductProb k l d + (1 - adductProb k l d) * e l
    else (1 - adductProb k l d) * (1 - e l)

/-- `P(Y = y, S = 1)` in the pre-RT regime. -/
noncomputable def obsPreMass (ν : Measure ℝ≥0) (k q e : Fin L → ℝ) (y : Fin L → Bool) : ℝ := ∫ d, obsPreWeight k q e d y ∂ν

/-- `P(Y = y, S = 1)` in the post-RT regime. -/
noncomputable def obsPostMass (ν : Measure ℝ≥0) (k q e : Fin L → ℝ) (y : Fin L → Bool) : ℝ := ∫ d, obsPostWeight k q e d y ∂ν

/-- `Ψ(x, e) = ∏ q_l ^ (-x_l e_l)` of Theorem 3.4(2), for `q_l > 0`. -/
noncomputable def psiCoupling (q : Fin L → ℝ) (x e : Fin L → Bool) : ℝ := ∏ l, if x l && e l then (q l)⁻¹ else 1

/-- The pre-RT joint law of `(X, E)` given survival of the treated read: the independent law `πX ⊗ πE` (each already conditioned on its own survival) reweighted
by `Ψ / E_ind[Ψ]`. -/
noncomputable def preLaw (πX πE : (Fin L → Bool) → ℝ) (q : Fin L → ℝ) (xe : (Fin L → Bool) × (Fin L → Bool)) : ℝ :=
  πX xe.1 * πE xe.2 * psiCoupling q xe.1 xe.2 / ∑ xe' : (Fin L → Bool) × (Fin L → Bool), πX xe'.1 * πE xe'.2 * psiCoupling q xe'.1 xe'.2

/-- The total-variation distance between the pre-RT law and the independent law, for two probability laws `πX` and `πE`. -/
noncomputable def tvPre (πX πE : (Fin L → Bool) → ℝ) (q : Fin L → ℝ) : ℝ :=
  ∑ xe : (Fin L → Bool) × (Fin L → Bool), max 0 (πX xe.1 * πE xe.2 - preLaw πX πE q xe)

/-- `P(no observed call on the site set T)` under the pre-RT law, `Y = max(X, E)`. -/
noncomputable def preZeros (πX πE : (Fin L → Bool) → ℝ) (q : Fin L → ℝ) (T : Finset (Fin L)) :
    ℝ := ∑ xe : (Fin L → Bool) × (Fin L → Bool), (if ∀ l ∈ T, xe.1 l = false ∧ xe.2 l = false then preLaw πX πE q xe else 0)

/-- `P(no call on the site set T)` under a read law `π`. -/
def lawZeros (π : (Fin L → Bool) → ℝ) (T : Finset (Fin L)) : ℝ := ∑ x, (if ∀ l ∈ T, x l = false then π x else 0)

/-- The orthant statistic `Z_orth = max_{(i,j) ∈ P} max(0, -Ĉ_ij / σ_ij)` (`0` for empty `P`), for positive standard errors. -/
noncomputable def zOrth (P : Finset (Fin L × Fin L)) (Chat sig : Fin L → Fin L → ℝ) : ℝ := P.fold max 0 fun ij => max 0 (-(Chat ij.1 ij.2) / sig ij.1 ij.2)

/-- The constant `c₃(w, δ_rel, s)` of Theorem 3.12 for nonempty blocks `A, B, C` and contrast signs `s`. -/
noncomputable def cThree (w δ : ℝ) (s : Fin L → ℝ) (A B C : Finset (Fin L)) : ℝ :=
  (w * (∑ i ∈ A, (1 + s i * (1 - w) * δ)) * (∑ i ∈ B, (1 + s i * (1 - w) * δ)) * (∑ i ∈ C, (1 + s i * (1 - w) * δ)) +
    (1 - w) * (∑ i ∈ A, (1 - s i * w * δ)) * (∑ i ∈ B, (1 - s i * w * δ)) * (∑ i ∈ C, (1 - s i * w * δ))) / (A.card * B.card * C.card)

/-- `P(X = x, S = 1 | state)`: independent adducts with the rates `r`, each read through with probability `q`. -/
def stateMass (q : ℝ) (r : Fin L → ℝ) (x : Fin L → Bool) : ℝ := ∏ i, if x i then q * r i else 1 - r i

/-- `P(X = x, S = 1)` for the switch with the fraction `v` of state 1 before reverse transcription. -/
def switchMass (v q : ℝ) (r1 r2 : Fin L → ℝ) (x : Fin L → Bool) : ℝ := v * stateMass q r1 x + (1 - v) * stateMass q r2 x

/-- `w_surv`: the fraction of state 1 among the surviving reads. -/
noncomputable def survFraction (v q : ℝ) (r1 r2 : Fin L → ℝ) : ℝ := v * massOf (stateMass q r1) Finset.univ / massOf (switchMass v q r1 r2) Finset.univ

/-- The rate of a site among the surviving reads of one state: `q r / (1 - (1 - q) r)`, for `q ∈ (0, 1]` and `r ∈ [0, 1]`. -/
noncomputable def thinRate (q r : ℝ) : ℝ := q * r / (1 - (1 - q) * r)

/-- The rates of state 1: `(1 + s_i (1 - w) δ) μ` on the reactive sites `R`, and `0` elsewhere. -/
def rateOne (w δ : ℝ) (s : Fin L → ℝ) (R : Finset (Fin L)) (μ : ℝ) (i : Fin L) : ℝ := if i ∈ R then (1 + s i * (1 - w) * δ) * μ else 0

/-- The rates of state 2: `(1 - s_i w δ) μ` on the reactive sites `R`, and `0` elsewhere. -/
def rateTwo (w δ : ℝ) (s : Fin L → ℝ) (R : Finset (Fin L)) (μ : ℝ) (i : Fin L) : ℝ := if i ∈ R then (1 - s i * w * δ) * μ else 0

/-- `Var(f(X) | X ∈ A)` for the read law with weights `u`. -/
noncomputable def condVar (u : (Fin L → Bool) → ℝ) (A : Finset (Fin L → Bool)) (f : (Fin L → Bool) → ℝ) : ℝ := condE u A fun x => (f x - condE u A f) ^ 2

/-- The centered block statistic `u_X = ∑_{i ∈ X} w_i (X_i - p̄_i)`, with `p̄_i` the mean of site `i` under the read law `u`. -/
noncomputable def blockStat (u : (Fin L → Bool) → ℝ) (wt : Fin L → ℝ) (X : Finset (Fin L)) (x : Fin L → Bool) : ℝ :=
  ∑ i ∈ X, wt i * (ind (x i) - condE u Finset.univ fun y => ind (y i))

/-- The survival surrogate `Ñ_surv(μ) = N₀ exp(-(1 - q) L_act μ)`. -/
noncomputable def survReads (N₀ q Lact μ : ℝ) : ℝ := N₀ * Real.exp (-((1 - q) * Lact * μ))

/-- The surrogate signal-to-noise ratio of Theorem 3.12, with `c > 0` in the place of `c₃` and `m > 0` in the place of `m_A m_B m_C`. -/
noncomputable def snrSurrogate (w δ c q N₀ m Lact μ : ℝ) : ℝ := |1 - 2 * w| * (w * (1 - w)) * δ ^ 3 / √c * (q * μ) ^ (3 / 2 : ℝ) * √m * √(survReads N₀ q Lact μ)

/-- The one-sided Chernoff bound `B_Ch(μ)` for the hit budget `M = ηL` on `n = L_act` sites, for `μ ∈ (0, 1]`. -/
noncomputable def chernoffBound (n : ℕ) (M μ : ℝ) : ℝ := if (n : ℝ) < M then 0 else if μ < M / n then Real.exp (-(n * klBern (M / n) μ)) else 1

/-- The admissible rates: `0 < μ ≤ μ_max` with `B_Ch(μ) ≤ τ_max`. -/
def admissibleRates (n : ℕ) (M τ μmax : ℝ) : Set ℝ := {μ | 0 < μ ∧ μ ≤ μmax ∧ chernoffBound n M μ ≤ τ}

/-- `x` is the only maximizer of `f` on `F`. -/
def IsUniqueMax (f : ℝ → ℝ) (F : Set ℝ) (x : ℝ) : Prop := x ∈ F ∧ ∀ y ∈ F, y ≠ x → f y < f x

/-- The twin of Theorem 3.8 with the state fraction `w'` and the sign `s` is feasible: `0 < w' < 1`, and all its rates lie in `[0, 1]`. -/
def IsTwin (w w' s : ℝ) (p1 p2 : Fin L → ℝ) : Prop :=
  (0 < w' ∧ w' < 1) ∧ ∀ i, twinHigh w w' s p1 p2 i ∈ Set.Icc (0 : ℝ) 1 ∧ twinLow w w' s p1 p2 i ∈ Set.Icc (0 : ℝ) 1

/-- The Laplace-frailty survival family `K_dose` of Theorem 3.7(2): the set functions `S ↦ 𝓛_ν(∑_{i ∈ S} k_i)` for a dose law `ν` on `[0, ∞)` and rates `k_i ≥
0`. -/
def InKdose (M : Finset (Fin L) → ℝ) : Prop :=
  ∃ (ν : Measure ℝ≥0) (k : Fin L → ℝ), IsProbabilityMeasure ν ∧ (∀ i, 0 ≤ k i) ∧ ∀ S, M S = laplace ν (∑ i ∈ S, k i)

/-- `P(every site of T is called)` under a read law `π`. -/
def lawOnes (π : (Fin L → Bool) → ℝ) (T : Finset (Fin L)) : ℝ := ∑ x, if ∀ l ∈ T, x l = true then π x else 0

/-- The law of the observed calls `Y_l = max(X_l, E_l)` when `(X, E)` has the joint law `J`. -/
def maskedLaw (J : (Fin L → Bool) × (Fin L → Bool) → ℝ) (y : Fin L → Bool) : ℝ :=
  ∑ xe : (Fin L → Bool) × (Fin L → Bool), if (fun l => xe.1 l || xe.2 l) = y then J xe else 0

/-- `P(S = 1 | calls x)`: every called site `l` is read through with probability `q_l`, independently. -/
def readThrough (q : Fin L → ℝ) (x : Fin L → Bool) : ℝ := ∏ l, if x l then q l else 1

/-- The read law `ρ` conditioned on survival. -/
noncomputable def survivorLaw (q : Fin L → ℝ) (ρ : (Fin L → Bool) → ℝ) (x : Fin L → Bool) : ℝ := ρ x * readThrough q x / ∑ y, ρ y * readThrough q y

/-- The dose law given that the read lies in `A` and survives (Bayes), if this has positive probability: `W d x` is `P(x, S = 1 | D = d)`, and the density with
respect to `ν` is `P(A, S = 1 | D = d) / P(A, S = 1)`. -/
noncomputable def doseGiven (ν : Measure ℝ≥0) (W : ℝ≥0 → (Fin L → Bool) → ℝ) (A : Finset (Fin L → Bool)) : Measure ℝ≥0 :=
  ν.withDensity fun d => ENNReal.ofReal (massOf (W d) A / ∫ u, massOf (W u) A ∂ν)

/-- The joint law of `n` independent reads with the law `π`. -/
def readsLaw (π : (Fin L → Bool) → ℝ) {n : ℕ} (X : Fin n → Fin L → Bool) : ℝ := ∏ r, π (X r)

/-- The average of `f` over `n ≥ 1` reads. -/
noncomputable def plugMean {n : ℕ} (X : Fin n → Fin L → Bool) (f : (Fin L → Bool) → ℝ) : ℝ := (∑ r, f (X r)) / n

/-- The plug-in covariance of the sites `i` and `j`: the central moment of the empirical law, with the divisor `n`. -/
noncomputable def plugCov {n : ℕ} (X : Fin n → Fin L → Bool) (i j : Fin L) : ℝ :=
  plugMean X fun x => (ind (x i) - plugMean X fun y => ind (y i)) * (ind (x j) - plugMean X fun y => ind (y j))

/-- The plug-in third central moment of the sites `i`, `j` and `k`, with the divisor `n`. -/
noncomputable def plugCum3 {n : ℕ} (X : Fin n → Fin L → Bool) (i j k : Fin L) : ℝ :=
  plugMean X fun x => (ind (x i) - plugMean X fun y => ind (y i)) * (ind (x j) - plugMean X fun y => ind (y j)) * (ind (x k) - plugMean X fun y => ind (y k))

/-- The fraction of reads without a call on the site set `S`. -/
noncomputable def plugZeros {n : ℕ} (X : Fin n → Fin L → Bool) (S : Finset (Fin L)) : ℝ := plugMean X fun x => if ∀ l ∈ S, x l = false then 1 else 0

/-- The `μ`-dependent factor `μ^{3/2} exp(-(1/2)(1 - q) L_act μ)` of the surrogate SNR. -/
noncomputable def snrFactor (q Lact μ : ℝ) : ℝ := μ ^ (3 / 2 : ℝ) * Real.exp (-(1 / 2 * (1 - q) * Lact * μ))

end RnaCone
