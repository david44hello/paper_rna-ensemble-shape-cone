-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RnaCone.Defs
public import RnaCone.Proofs.ProductMoments
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! # Theorem 3.12: the law of the surviving reads, and the fraction of state 1 before reverse transcription -/

@[expose] public section

namespace RnaCone

open Filter Topology Asymptotics

variable {L : ℕ}

/-! ## The surviving reads of one state and of the switch -/

lemma stateMass_eq (q : ℝ) (r : Fin L → ℝ) (h : ∀ i, 1 - (1 - q) * r i ≠ 0) (x : Fin L → Bool) :
    stateMass q r x = (∏ i, (1 - (1 - q) * r i)) * prodBern (fun i => thinRate q (r i)) x := by
  rw [stateMass, prodBern, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hi := h i
  unfold thinRate
  split_ifs
  · exact (mul_div_cancel₀ _ hi).symm
  · rw [mul_sub, mul_div_cancel₀ _ hi]
    ring

lemma prodBern_sum_one (p : Fin L → ℝ) : ∑ x : Fin L → Bool, prodBern p x = 1 := by
  simpa using ReadMoments.prodBern_moment p ∅

lemma massOf_stateMass (q : ℝ) (r : Fin L → ℝ) (h : ∀ i, 1 - (1 - q) * r i ≠ 0) :
    massOf (stateMass q r) Finset.univ = ∏ i, (1 - (1 - q) * r i) := by
  unfold massOf
  simp_rw [stateMass_eq q r h]
  rw [← Finset.mul_sum, prodBern_sum_one, mul_one]

lemma massOf_switchMass (v q : ℝ) (r1 r2 : Fin L → ℝ) :
    massOf (switchMass v q r1 r2) Finset.univ =
      v * massOf (stateMass q r1) Finset.univ + (1 - v) * massOf (stateMass q r2) Finset.univ := by
  simp only [massOf, switchMass, Finset.sum_add_distrib, Finset.mul_sum]

lemma condE_const_mul (c : ℝ) (hc : c ≠ 0) (u : (Fin L → Bool) → ℝ) (A : Finset (Fin L → Bool)) (f : (Fin L → Bool) → ℝ) :
    condE (fun x => c * u x) A f = condE u A f := by
  unfold condE massOf
  have h : ∑ x ∈ A, f x * (c * u x) = c * ∑ x ∈ A, f x * u x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [h, ← Finset.mul_sum, mul_div_mul_left _ _ hc]

lemma switchMass_eq (v q : ℝ) (r1 r2 : Fin L → ℝ) (h1 : ∀ i, 1 - (1 - q) * r1 i ≠ 0) (h2 : ∀ i, 1 - (1 - q) * r2 i ≠ 0)
    (hT : massOf (switchMass v q r1 r2) Finset.univ ≠ 0) (x : Fin L → Bool) :
    switchMass v q r1 r2 x = massOf (switchMass v q r1 r2) Finset.univ *
      twoState (survFraction v q r1 r2) (fun i => thinRate q (r1 i)) (fun i => thinRate q (r2 i)) x := by
  have hcompl : massOf (switchMass v q r1 r2) Finset.univ * (1 - survFraction v q r1 r2) =
      (1 - v) * massOf (stateMass q r2) Finset.univ := by
    rw [survFraction, mul_sub, mul_div_cancel₀ _ hT, mul_one, massOf_switchMass]
    ring
  have hfrac : massOf (switchMass v q r1 r2) Finset.univ * survFraction v q r1 r2 = v * massOf (stateMass q r1) Finset.univ := by
    rw [survFraction, mul_div_cancel₀ _ hT]
  rw [twoState, mul_add, ← mul_assoc, ← mul_assoc, hfrac, hcompl, massOf_stateMass q r1 h1, massOf_stateMass q r2 h2, switchMass,
    stateMass_eq q r1 h1, stateMass_eq q r2 h2]
  ring

/-- The surviving reads are a two-state law, for all rates with nonzero survival factors. -/
lemma survivor_law (v q : ℝ) (r1 r2 : Fin L → ℝ) (h1 : ∀ i, 1 - (1 - q) * r1 i ≠ 0) (h2 : ∀ i, 1 - (1 - q) * r2 i ≠ 0)
    (hT : massOf (switchMass v q r1 r2) Finset.univ ≠ 0) (f : (Fin L → Bool) → ℝ) :
    condE (switchMass v q r1 r2) Finset.univ f =
      condE (twoState (survFraction v q r1 r2) (fun i => thinRate q (r1 i)) fun i => thinRate q (r2 i)) Finset.univ f := by
  exact (congrArg (fun u => condE u Finset.univ f) (funext (switchMass_eq v q r1 r2 h1 h2 hT))).trans
    (condE_const_mul _ hT _ _ _)

lemma massOf_switchMass_pos {v q : ℝ} {r1 r2 : Fin L → ℝ} (hv : 0 < v ∧ v < 1) (h1 : ∀ i, 0 < 1 - (1 - q) * r1 i)
    (h2 : ∀ i, 0 < 1 - (1 - q) * r2 i) : 0 < massOf (switchMass v q r1 r2) Finset.univ := by
  rw [massOf_switchMass, massOf_stateMass q r1 fun i => (h1 i).ne', massOf_stateMass q r2 fun i => (h2 i).ne']
  have := Finset.prod_pos fun i (_ : i ∈ Finset.univ) => h1 i
  have := Finset.prod_pos fun i (_ : i ∈ Finset.univ) => h2 i
  have h3 : 0 < 1 - v := by linarith [hv.2]
  have h4 := hv.1
  positivity

theorem thm3_12_survivor_law_proved (v q : ℝ) (r1 r2 : Fin L → ℝ) (hv : 0 < v ∧ v < 1) (hq : 0 < q ∧ q < 1)
    (h1 : ∀ i, 0 ≤ r1 i ∧ r1 i ≤ 1) (h2 : ∀ i, 0 ≤ r2 i ∧ r2 i ≤ 1) (f : (Fin L → Bool) → ℝ) :
    condE (switchMass v q r1 r2) Finset.univ f =
      condE (twoState (survFraction v q r1 r2) (fun i => thinRate q (r1 i)) fun i => thinRate q (r2 i)) Finset.univ f := by
  have key {r : ℝ} (hr : 0 ≤ r ∧ r ≤ 1) : 0 < 1 - (1 - q) * r := by nlinarith [hq.1, hq.2, hr.1, hr.2]
  exact survivor_law v q r1 r2 (fun i => (key (h1 i)).ne') (fun i => (key (h2 i)).ne')
    (massOf_switchMass_pos hv (fun i => key (h1 i)) fun i => key (h2 i)).ne' f

/-! ## First order in `μ` -/

/-- A function that agrees for small `μ > 0` with `g - g(0)`, `g` differentiable at `0`, is `O(μ)`. -/
lemma isBigO_of_differentiableAt {f g : ℝ → ℝ} (hg : DifferentiableAt ℝ g 0) (h : ∀ᶠ μ in 𝓝[>] 0, f μ = g μ - g 0) :
    f =O[𝓝[>] 0] fun μ => μ := by
  have h0 : (fun μ => g μ - g 0) =O[𝓝[>] 0] fun μ => μ := by
    simpa using hg.isBigO_sub.mono nhdsWithin_le_nhds
  exact h0.congr' (h.mono fun μ hμ => hμ.symm) EventuallyEq.rfl

theorem thm3_12_thinning_proved (q c : ℝ) (hq : 0 < q ∧ q < 1) (hc : 0 < c) :
    (fun μ => thinRate q (c * μ) / (q * (c * μ)) - 1) =O[𝓝[>] 0] fun μ => μ := by
  have hd : DifferentiableAt ℝ (fun μ : ℝ => (1 - (1 - q) * (c * μ))⁻¹) 0 := by
    refine DifferentiableAt.inv (by fun_prop) (by simp)
  refine isBigO_of_differentiableAt hd ?_
  filter_upwards [self_mem_nhdsWithin] with μ hμ
  have h1 : q * (c * μ) ≠ 0 := (mul_pos hq.1 (mul_pos hc hμ)).ne'
  rw [thinRate, div_right_comm, div_self h1]
  simp

/-! ## The fraction before reverse transcription -/

/-- The survival probability of a state whose rates are `c_i μ`. -/
noncomputable def survivalAt (q : ℝ) (c : Fin L → ℝ) (μ : ℝ) : ℝ := ∏ i, (1 - (1 - q) * (c i * μ))

lemma survivalAt_zero (q : ℝ) (c : Fin L → ℝ) : survivalAt q c 0 = 1 := by simp [survivalAt]

lemma differentiable_survivalAt (q : ℝ) (c : Fin L → ℝ) : Differentiable ℝ (survivalAt q c) := by
  unfold survivalAt
  fun_prop

/-- For small rates every survival factor is positive. -/
lemma eventually_factor_pos (q : ℝ) (c : Fin L → ℝ) : ∀ᶠ μ in 𝓝[>] (0 : ℝ), ∀ i, 0 < 1 - (1 - q) * (c i * μ) := by
  refine eventually_all.mpr fun i => ?_
  have h : Tendsto (fun μ : ℝ => 1 - (1 - q) * (c i * μ)) (𝓝[>] 0) (𝓝 (1 - (1 - q) * (c i * 0))) :=
    ((by fun_prop : Continuous fun μ : ℝ => 1 - (1 - q) * (c i * μ)).tendsto 0).mono_left nhdsWithin_le_nhds
  exact h.eventually_const_lt (by simp)

lemma survFraction_eq_iff {q u w : ℝ} {r1 r2 : Fin L → ℝ} (hu : 0 < u ∧ u < 1) (h1 : 0 < massOf (stateMass q r1) Finset.univ)
    (h2 : 0 < massOf (stateMass q r2) Finset.univ) (hw : 0 < w ∧ w < 1) :
    survFraction u q r1 r2 = w ↔ u = w * massOf (stateMass q r2) Finset.univ /
      (w * massOf (stateMass q r2) Finset.univ + (1 - w) * massOf (stateMass q r1) Finset.univ) := by
  rw [survFraction, massOf_switchMass]
  generalize massOf (stateMass q r1) Finset.univ = S₁ at *
  generalize massOf (stateMass q r2) Finset.univ = S₂ at *
  have hu' : 0 < 1 - u := by linarith [hu.2]
  have hw' : 0 < 1 - w := by linarith [hw.2]
  have hT : 0 < u * S₁ + (1 - u) * S₂ := add_pos (mul_pos hu.1 h1) (mul_pos hu' h2)
  have hT' : 0 < w * S₂ + (1 - w) * S₁ := add_pos (mul_pos hw.1 h2) (mul_pos hw' h1)
  rw [div_eq_iff hT.ne', eq_div_iff hT'.ne']
  constructor <;> intro h <;> linear_combination h

/-- The rate coefficients of the two states. -/
def coefOne (w δ : ℝ) (s : Fin L → ℝ) (R : Finset (Fin L)) (i : Fin L) : ℝ := if i ∈ R then 1 + s i * (1 - w) * δ else 0

/-- The rate coefficients of the two states. -/
def coefTwo (w δ : ℝ) (s : Fin L → ℝ) (R : Finset (Fin L)) (i : Fin L) : ℝ := if i ∈ R then 1 - s i * w * δ else 0

lemma rateOne_eq (w δ : ℝ) (s : Fin L → ℝ) (R : Finset (Fin L)) (μ : ℝ) :
    rateOne w δ s R μ = fun i => coefOne w δ s R i * μ := by
  funext i
  unfold rateOne coefOne
  split_ifs <;> simp

lemma rateTwo_eq (w δ : ℝ) (s : Fin L → ℝ) (R : Finset (Fin L)) (μ : ℝ) :
    rateTwo w δ s R μ = fun i => coefTwo w δ s R i * μ := by
  funext i
  unfold rateTwo coefTwo
  split_ifs <;> simp

theorem thm3_12_pre_fraction_proved (w δ q : ℝ) (s : Fin L → ℝ) (R : Finset (Fin L)) (v : ℝ → ℝ) (hw : 0 < w ∧ w < 1) :
    (∀ᶠ μ in 𝓝[>] 0, ∃! u : ℝ, (0 < u ∧ u < 1) ∧ survFraction u q (rateOne w δ s R μ) (rateTwo w δ s R μ) = w) ∧
      ((∀ᶠ μ in 𝓝[>] 0, (0 < v μ ∧ v μ < 1) ∧ survFraction (v μ) q (rateOne w δ s R μ) (rateTwo w δ s R μ) = w) →
        (fun μ => v μ / w - 1) =O[𝓝[>] 0] fun μ => μ) := by
  have hw' : 0 < 1 - w := by linarith [hw.2]
  have hpos : ∀ᶠ μ in 𝓝[>] (0 : ℝ),
      (massOf (stateMass q (rateOne w δ s R μ)) Finset.univ = survivalAt q (coefOne w δ s R) μ ∧
        0 < survivalAt q (coefOne w δ s R) μ) ∧
      (massOf (stateMass q (rateTwo w δ s R μ)) Finset.univ = survivalAt q (coefTwo w δ s R) μ ∧
        0 < survivalAt q (coefTwo w δ s R) μ) := by
    filter_upwards [eventually_factor_pos q (coefOne w δ s R), eventually_factor_pos q (coefTwo w δ s R)] with μ h1 h2
    rw [rateOne_eq, rateTwo_eq]
    exact ⟨⟨massOf_stateMass q _ fun i => (h1 i).ne', Finset.prod_pos fun i _ => h1 i⟩,
      ⟨massOf_stateMass q _ fun i => (h2 i).ne', Finset.prod_pos fun i _ => h2 i⟩⟩
  constructor
  · filter_upwards [hpos] with μ ⟨⟨e₁, p₁⟩, ⟨e₂, p₂⟩⟩
    have q₁ := e₁ ▸ p₁
    have q₂ := e₂ ▸ p₂
    have hT : 0 < w * survivalAt q (coefTwo w δ s R) μ + (1 - w) * survivalAt q (coefOne w δ s R) μ :=
      add_pos (mul_pos hw.1 p₂) (mul_pos hw' p₁)
    have hmem : 0 < w * survivalAt q (coefTwo w δ s R) μ /
          (w * survivalAt q (coefTwo w δ s R) μ + (1 - w) * survivalAt q (coefOne w δ s R) μ) ∧
        w * survivalAt q (coefTwo w δ s R) μ /
          (w * survivalAt q (coefTwo w δ s R) μ + (1 - w) * survivalAt q (coefOne w δ s R) μ) < 1 :=
      ⟨div_pos (mul_pos hw.1 p₂) hT, (div_lt_one hT).mpr (lt_add_of_pos_right _ (mul_pos hw' p₁))⟩
    refine ⟨_, ⟨hmem, (survFraction_eq_iff hmem q₁ q₂ hw).mpr (by rw [e₁, e₂])⟩, ?_⟩
    rintro u ⟨hu, hu'⟩
    have := (survFraction_eq_iff hu q₁ q₂ hw).mp hu'
    rwa [e₁, e₂] at this
  · intro hv
    have hd : DifferentiableAt ℝ (fun μ => survivalAt q (coefTwo w δ s R) μ /
        (w * survivalAt q (coefTwo w δ s R) μ + (1 - w) * survivalAt q (coefOne w δ s R) μ)) 0 := by
      have h1 := differentiable_survivalAt q (coefOne w δ s R)
      have h2 := differentiable_survivalAt q (coefTwo w δ s R)
      refine DifferentiableAt.div (h2 0) (((h2 0).const_mul w).add ((h1 0).const_mul (1 - w))) ?_
      rw [survivalAt_zero, survivalAt_zero]
      ring_nf
      exact one_ne_zero
    refine isBigO_of_differentiableAt hd ?_
    filter_upwards [hpos, hv] with μ ⟨⟨e₁, p₁⟩, ⟨e₂, p₂⟩⟩ ⟨hu, hu'⟩
    have h := (survFraction_eq_iff hu (e₁ ▸ p₁) (e₂ ▸ p₂) hw).mp hu'
    rw [h, e₁, e₂, survivalAt_zero, survivalAt_zero]
    have h1 : w * 1 + (1 - w) * 1 = 1 := by ring
    have h2 := hw.1.ne'
    rw [h1, div_one, mul_div_assoc, mul_div_cancel_left₀ _ h2]

end RnaCone
