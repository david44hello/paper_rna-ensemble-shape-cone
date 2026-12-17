-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Real.Sqrt

/-!
# Reads, finite laws on reads, and the single-structure null (paper, Section 2)

A read is a vector `x : Fin L → Bool` of mutation calls (`true` = mutated). Every model of the
paper gives a nonnegative weight to each read; conditional expectations and covariances given an
event `A` (a finite set of reads) are the weighted averages over `A`. This is the law of the
read, written out: no step of any proof is built into these definitions.

The single-structure heterogeneous-dose null `H₀` (Definition 2.1): a dose `D ∼ ν`, any Borel
probability measure on `[0, ∞)`; given `D = d` independent adducts `X_i ∼ Bern(r_i(d))`,
`r_i(d) = 1 - exp(-k_i d)`; each adduct is read through with probability `q_i`, so a read
survives with probability `∏ q_i ^ X_i`.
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
def atLeast (T : Finset (Fin L)) (m : ℕ) : Finset (Fin L → Bool) :=
  Finset.univ.filter fun x => m ≤ hits x T

/-- The total weight of the event `A` (its probability, when the weights sum to one). -/
def massOf (w : (Fin L → Bool) → ℝ) (A : Finset (Fin L → Bool)) : ℝ := ∑ x ∈ A, w x

/-- `E[f(X) | X ∈ A]` for the read law with weights `w`. -/
noncomputable def condE (w : (Fin L → Bool) → ℝ) (A : Finset (Fin L → Bool))
    (f : (Fin L → Bool) → ℝ) : ℝ :=
  (∑ x ∈ A, f x * w x) / massOf w A

/-- `Cov(X_i, X_j | X ∈ A)` for the read law with weights `w`. -/
noncomputable def condCov (w : (Fin L → Bool) → ℝ) (A : Finset (Fin L → Bool)) (i j : Fin L) : ℝ :=
  condE w A (fun x => ind (x i) * ind (x j)) -
    condE w A (fun x => ind (x i)) * condE w A (fun x => ind (x j))

/-- The third central moment `E[(X_i - p_i)(X_j - p_j)(X_k - p_k) | X ∈ A]`. -/
noncomputable def condCum3 (w : (Fin L → Bool) → ℝ) (A : Finset (Fin L → Bool)) (i j k : Fin L) :
    ℝ :=
  condE w A (fun x =>
    (ind (x i) - condE w A (fun y => ind (y i))) *
    (ind (x j) - condE w A (fun y => ind (y j))) *
    (ind (x k) - condE w A (fun y => ind (y k))))

/-- The product-Bernoulli law: independent sites, site `l` mutated with probability `p l`. -/
def prodBern (p : Fin L → ℝ) (x : Fin L → Bool) : ℝ :=
  ∏ l, if x l then p l else 1 - p l

/-- The homogeneous-dose two-state switch (Theorems 3.8-3.9, 3.11), conditional on read survival:
state 1 with probability `w`, and given the state the sites are independent with rates `p1`
(state 1) or `p2` (state 2). -/
def twoState (w : ℝ) (p1 p2 : Fin L → ℝ) (x : Fin L → Bool) : ℝ :=
  w * prodBern p1 x + (1 - w) * prodBern p2 x

/-- The linear-dose two-state law of Corollary 3.10: dose `D ∼ ρ` independent of the state;
given state 1 (probability `w`) the rates are `(k̄_i + (1 - w) δ_i) D`, given state 2 they are
`(k̄_i - w δ_i) D`, i.e. `(k̄_i + (Z - w) δ_i) D` with `Z ∈ {1, 0}`. -/
noncomputable def linDoseLaw (ρ : Measure ℝ≥0) (w : ℝ) (kbar δ : Fin L → ℝ)
    (x : Fin L → Bool) : ℝ :=
  ∫ d, (w * prodBern (fun i => (kbar i + (1 - w) * δ i) * d) x +
    (1 - w) * prodBern (fun i => (kbar i - w * δ i) * d) x) ∂ρ

/-- The gauge factor `±√(w(1-w) / (w'(1-w')))` of Theorem 3.8. -/
noncomputable def gaugeScale (w w' s : ℝ) : ℝ := s * Real.sqrt (w * (1 - w) / (w' * (1 - w')))

/-- The twin state-1 profile `p'^(1) = p̄ + (1 - w') Δ'` of Theorem 3.8. -/
noncomputable def twinHigh (w w' s : ℝ) (p1 p2 : Fin L → ℝ) (i : Fin L) : ℝ :=
  (w * p1 i + (1 - w) * p2 i) + (1 - w') * (gaugeScale w w' s * (p1 i - p2 i))

/-- The twin state-2 profile `p'^(2) = p̄ - w' Δ'` of Theorem 3.8. -/
noncomputable def twinLow (w w' s : ℝ) (p1 p2 : Fin L → ℝ) (i : Fin L) : ℝ :=
  (w * p1 i + (1 - w) * p2 i) - w' * (gaugeScale w w' s * (p1 i - p2 i))

/-- The pooled bilinear cumulant `Q_XY = ∑_{i ∈ X, j ∈ Y} w_i w_j K_ij`. -/
def pooled2 (X Y : Finset (Fin L)) (wt : Fin L → ℝ) (K : Fin L → Fin L → ℝ) : ℝ :=
  ∑ i ∈ X, ∑ j ∈ Y, wt i * wt j * K i j

/-- The pooled trilinear cumulant `Q_ABC = ∑_{i ∈ A, j ∈ B, k ∈ C} w_i w_j w_k T_ijk`. -/
def pooled3 (A B C : Finset (Fin L)) (wt : Fin L → ℝ) (T : Fin L → Fin L → Fin L → ℝ) : ℝ :=
  ∑ i ∈ A, ∑ j ∈ B, ∑ k ∈ C, wt i * wt j * wt k * T i j k

/-- Pre-RT adduct probability at site `i` and dose `d`: `r_i(d) = 1 - exp(-k_i d)`. -/
noncomputable def adductProb (k : Fin L → ℝ) (i : Fin L) (d : ℝ≥0) : ℝ :=
  1 - Real.exp (-(k i * d))

/-- `P(X = x, S = 1 | D = d)` under `H₀`: independent adducts, read-through probability `q_i`
per adduct. -/
noncomputable def survWeight (k q : Fin L → ℝ) (d : ℝ≥0) (x : Fin L → Bool) : ℝ :=
  ∏ i, if x i then q i * adductProb k i d else 1 - adductProb k i d

/-- `P(X = x, S = 1)` under `H₀`: the dose integrated against `ν`. Conditioning on read survival
`S = 1` is `condE (survMass ν k q)`. -/
noncomputable def survMass (ν : Measure ℝ≥0) (k q : Fin L → ℝ) (x : Fin L → Bool) : ℝ :=
  ∫ d, survWeight k q d x ∂ν

/-- `p_i^chem = P(X_i = 1 | S = 1)` under `H₀`. -/
noncomputable def pChem (ν : Measure ℝ≥0) (k q : Fin L → ℝ) (i : Fin L) : ℝ :=
  condE (survMass ν k q) Finset.univ fun x => ind (x i)

/-- `C_ij^chem = Cov(X_i, X_j | S = 1)` under `H₀`. -/
noncomputable def cChem (ν : Measure ℝ≥0) (k q : Fin L → ℝ) (i j : Fin L) : ℝ :=
  condCov (survMass ν k q) Finset.univ i j

/-- `M_S^chem = E[∏_{i ∈ S} (1 - X_i) | S = 1]`: the probability of no adduct on the site set `S`
among surviving reads, under `H₀`. -/
noncomputable def mChem (ν : Measure ℝ≥0) (k q : Fin L → ℝ) (S : Finset (Fin L)) : ℝ :=
  condE (survMass ν k q) Finset.univ fun x => ∏ i ∈ S, (1 - ind (x i))

/-- The doubly nonnegative cone `K_DNN`: positive semidefinite with nonnegative entries. -/
def InKdnn (S : Matrix (Fin L) (Fin L) ℝ) : Prop := S.PosSemidef ∧ ∀ i j, 0 ≤ S i j

/-- The variance-capped set `F_DNN(u)`: `K_DNN` with diagonal entries at most `u_i`. -/
def InFdnn (u : Fin L → ℝ) (S : Matrix (Fin L) (Fin L) ℝ) : Prop :=
  InKdnn S ∧ ∀ i, S i i ≤ u i

/-- The Bernoulli caps `p_i (1 - p_i)`, so that `F_DNN(p) = InFdnn (bernCap p)`. -/
def bernCap (p : Fin L → ℝ) : Fin L → ℝ := fun i => p i * (1 - p i)

end RnaCone
