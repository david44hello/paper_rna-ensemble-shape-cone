-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RnaCone.Defs
public import RnaCone.Proofs.Laplace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact examples for the "can happen" remarks of Theorem 3.5 and Corollary 3.11

A rigid RNA whose dose takes finitely many values has a read law with rational weights, if the values of `exp (-k_i d)` are rational.
The covariances are then rational numbers, and they are computed exactly.
-/

public section

namespace RnaCone

open MeasureTheory
open scoped NNReal

variable {L m : ℕ}

/-- The rational weights of a mixture of product laws. -/
def mixQ (c : Fin m → ℚ) (p : Fin m → Fin L → ℚ) (x : Fin L → Bool) : ℚ :=
  ∑ j, c j * ∏ i, if x i then p j i else 1 - p j i

def indQ (b : Bool) : ℚ := if b then 1 else 0

def condEQ (w : (Fin L → Bool) → ℚ) (A : Finset (Fin L → Bool)) (f : (Fin L → Bool) → ℚ) : ℚ :=
  (∑ x ∈ A, f x * w x) / ∑ x ∈ A, w x

def condCovQ (w : (Fin L → Bool) → ℚ) (A : Finset (Fin L → Bool)) (i j : Fin L) : ℚ :=
  condEQ w A (fun x => indQ (x i) * indQ (x j)) - condEQ w A (fun x => indQ (x i)) * condEQ w A (fun x => indQ (x j))

lemma ind_cast (b : Bool) : ind b = (indQ b : ℝ) := by cases b <;> simp [ind, indQ]

lemma condCov_cast (w : (Fin L → Bool) → ℚ) (A : Finset (Fin L → Bool)) (i j : Fin L) :
    condCov (fun x => (w x : ℝ)) A i j = (condCovQ w A i j : ℝ) := by
  simp only [condCov, condE, massOf, condCovQ, condEQ, ind_cast]
  push_cast
  rfl

/-- A dose law with finitely many values gives a mixture of product laws. -/
lemma exists_dose_law (c : Fin m → ℚ) (hc : ∀ j, 0 ≤ c j) (hc1 : ∑ j, c j = 1) (p : Fin m → Fin L → ℚ) (k : Fin L → ℝ)
    (d : Fin m → ℝ≥0) (h : ∀ j i, Real.exp (-(k i * d j)) = 1 - p j i) :
    ∃ ν : Measure ℝ≥0, IsProbabilityMeasure ν ∧ survMass ν k 1 = fun x => (mixQ c p x : ℝ) := by
  refine ⟨∑ j, ENNReal.ofReal (c j) • Measure.dirac (d j), ⟨?_⟩, funext fun x => ?_⟩
  · rw [Measure.finsetSum_apply]
    simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => by exact_mod_cast hc j, ← ENNReal.ofReal_one]
    congr 1
    exact_mod_cast hc1
  · rw [survMass, integral_finsetSum_measure fun j _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
    rw [mixQ]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by exact_mod_cast hc j), smul_eq_mul, survWeight]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [adductProb, h j i]
    cases x i <;> simp

lemma exp_log_nat (a : ℝ) (ha : 0 < a) (n : ℕ) : Real.exp (-((n : ℝ) * Real.log a)) = (a ^ n)⁻¹ := by
  rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos ha n)]

/-! ## Theorem 3.5(1)(ii): a spread of the dose reverses the sign -/

theorem thm3_5_dose_spread_reverses_proved :
    ∃ (ν : Measure ℝ≥0) (k : Fin 4 → ℝ), IsProbabilityMeasure ν ∧ (∀ i, 0 < k i) ∧
      0 < condCov (survMass ν k 1) (atLeast Finset.univ 2) 0 1 := by
  obtain ⟨ν, hν, h⟩ := exists_dose_law (L := 4) ![1 / 2, 1 / 2] (by decide +kernel) (by decide +kernel)
    (fun j _ => ![1 / 10, 9 / 10] j) (fun _ => 1) ![Real.toNNReal (Real.log (10 / 9)), Real.toNNReal (Real.log 10)] (by
      intro j _
      fin_cases j
      · have := Real.exp_log (show (0 : ℝ) < 10 / 9 by norm_num)
        simp only [Fin.zero_eta, Matrix.cons_val_zero, one_mul, Real.coe_toNNReal _ (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 10 / 9)),
          Real.exp_neg, this]
        norm_num
      · have := Real.exp_log (show (0 : ℝ) < 10 by norm_num)
        simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul,
          Real.coe_toNNReal _ (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 10)), Real.exp_neg, this]
        norm_num)
  refine ⟨ν, _, hν, fun _ => one_pos, ?_⟩
  rw [h, condCov_cast]
  exact_mod_cast (by decide +kernel : 0 < condCovQ (mixQ (L := 4) ![1 / 2, 1 / 2] (fun j _ => ![1 / 10, 9 / 10] j)) (atLeast Finset.univ 2) 0 1)

/-! ## Theorem 3.5(3): an inclusive cap with a positive covariance -/

theorem thm3_5_inclusive_cap_positive_proved :
    ∃ (ν : Measure ℝ≥0) (k : Fin 3 → ℝ), IsProbabilityMeasure ν ∧ (∀ i, 0 < k i) ∧
      0 < condCov (survMass ν k 1) (Finset.univ.filter fun x =>
        0 ≤ hits x ((Finset.univ.erase 0).erase 1) ∧ hits x Finset.univ ≤ 2) 0 1 := by
  obtain ⟨ν, hν, h⟩ := exists_dose_law (L := 3) ![1 / 2, 1 / 2] (by decide +kernel) (by decide +kernel)
    (fun j _ => ![0, 1 / 2] j) (fun _ => 1) ![0, Real.toNNReal (Real.log 2)] (by
      intro j _
      fin_cases j
      · simp
      · have := Real.exp_log (show (0 : ℝ) < 2 by norm_num)
        simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul,
          Real.coe_toNNReal _ (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)), Real.exp_neg, this]
        norm_num)
  refine ⟨ν, _, hν, fun _ => one_pos, ?_⟩
  rw [h, condCov_cast]
  exact_mod_cast (by decide +kernel : 0 < condCovQ (mixQ (L := 3) ![1 / 2, 1 / 2] (fun j _ => ![0, 1 / 2] j))
    (Finset.univ.filter fun x => 0 ≤ hits x ((Finset.univ.erase 0).erase 1) ∧ hits x Finset.univ ≤ 2) 0 1)

/-! ## Corollary 3.11: a rigid RNA with a negative bridge product -/

def pooled2Q (X Y : Finset (Fin L)) (wt : Fin L → ℚ) (K : Fin L → Fin L → ℚ) : ℚ := ∑ i ∈ X, ∑ j ∈ Y, wt i * wt j * K i j

lemma pooled2_cast (X Y : Finset (Fin L)) (wt : Fin L → ℚ) (w : (Fin L → Bool) → ℚ) (A : Finset (Fin L → Bool)) :
    pooled2 X Y (fun i => (wt i : ℝ)) (condCov (fun x => (w x : ℝ)) A) = (pooled2Q X Y wt (condCovQ w A) : ℝ) := by
  simp only [pooled2, pooled2Q, condCov_cast]
  push_cast
  rfl

theorem cor3_11_rigid_negative_bridge_proved :
    ∃ (ν : Measure ℝ≥0) (k wt : Fin 6 → ℝ), IsProbabilityMeasure ν ∧ (∀ i, 0 < k i) ∧
      pooled2 {0, 1} {2, 3} wt (cChem ν k 1) * pooled2 {0, 1} {4, 5} wt (cChem ν k 1) *
        pooled2 {2, 3} {4, 5} wt (cChem ν k 1) < 0 := by
  obtain ⟨ν, hν, h⟩ := exists_dose_law (L := 6) ![1 / 3, 1 / 3, 1 / 3] (by decide +kernel) (by decide +kernel)
    (fun j i => 1 - 1 / 2 ^ (![1, 2, 1, 2, 1, 2] i * (j : ℕ))) (fun i => ((![1, 2, 1, 2, 1, 2] i : ℕ) : ℝ))
    (fun j => (j : ℕ) * Real.toNNReal (Real.log 2)) (by
      intro j i
      have := exp_log_nat 2 two_pos (![1, 2, 1, 2, 1, 2] i * (j : ℕ))
      rw [NNReal.coe_mul, NNReal.coe_natCast, Real.coe_toNNReal _ (Real.log_nonneg one_le_two), ← mul_assoc, ← Nat.cast_mul, this]
      push_cast
      ring)
  refine ⟨ν, fun i => ((![1, 2, 1, 2, 1, 2] i : ℕ) : ℝ), fun i => ((![-4, 3, 1, -1, 1, 1] : Fin 6 → ℚ) i : ℝ), hν, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp
  · have e : cChem ν (fun i => ((![1, 2, 1, 2, 1, 2] i : ℕ) : ℝ)) 1 = condCov (survMass ν _ 1) Finset.univ := rfl
    rw [e, h, pooled2_cast, pooled2_cast, pooled2_cast]
    exact_mod_cast (by decide +kernel :
      pooled2Q {0, 1} {2, 3} ![-4, 3, 1, -1, 1, 1] (condCovQ (mixQ (L := 6) ![1 / 3, 1 / 3, 1 / 3]
          (fun j i => 1 - 1 / 2 ^ (![1, 2, 1, 2, 1, 2] i * (j : ℕ)))) Finset.univ) *
        pooled2Q {0, 1} {4, 5} ![-4, 3, 1, -1, 1, 1] (condCovQ (mixQ (L := 6) ![1 / 3, 1 / 3, 1 / 3]
          (fun j i => 1 - 1 / 2 ^ (![1, 2, 1, 2, 1, 2] i * (j : ℕ)))) Finset.univ) *
        pooled2Q {2, 3} {4, 5} ![-4, 3, 1, -1, 1, 1] (condCovQ (mixQ (L := 6) ![1 / 3, 1 / 3, 1 / 3]
          (fun j i => 1 - 1 / 2 ^ (![1, 2, 1, 2, 1, 2] i * (j : ℕ)))) Finset.univ) < 0)

/-! ## Theorem 3.5(3)(b): independent background sites are not enough -/

/-- Four fair sites, and one background call at site 1 exactly when site 0 carries no adduct. -/
def dependentJointQ (xe : (Fin 4 → Bool) × (Fin 4 → Bool)) : ℚ :=
  if xe.2 = ![false, !xe.1 0, false, false] then 1 / 16 else 0

def prodBernQ (p : Fin L → ℚ) (x : Fin L → Bool) : ℚ := ∏ l, if x l then p l else 1 - p l

lemma prodBern_cast (p : Fin L → ℚ) (x : Fin L → Bool) : prodBern (fun i => (p i : ℝ)) x = (prodBernQ p x : ℝ) := by
  rw [prodBern, prodBernQ]
  push_cast
  exact Finset.prod_congr rfl fun i _ => by cases x i <;> simp

def maskedQ (J : (Fin L → Bool) × (Fin L → Bool) → ℚ) (y : Fin L → Bool) : ℚ :=
  ∑ x, ∑ e, if (fun l => x l || e l) = y then J (x, e) else 0

lemma masked_cast (J : (Fin L → Bool) × (Fin L → Bool) → ℚ) : maskedLaw (fun xe => (J xe : ℝ)) = fun y => (maskedQ J y : ℝ) := by
  funext y
  rw [maskedLaw, maskedQ, Fintype.sum_prod_type]
  push_cast
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun e _ => by split_ifs <;> simp

theorem thm3_5_dependent_background_proved :
    ∃ (J : (Fin 4 → Bool) × (Fin 4 → Bool) → ℝ) (p e : Fin 4 → ℝ), (∀ xe, 0 ≤ J xe) ∧
      (∀ i, 0 < p i ∧ p i < 1) ∧ (∀ i, 0 ≤ e i ∧ e i ≤ 1) ∧
      (∀ x, ∑ b, J (x, b) = prodBern p x) ∧ (∀ b, ∑ x, J (x, b) = prodBern e b) ∧
      condCov (maskedLaw J) (atLeast ((Finset.univ.erase 0).erase 1) 2) 0 1 < 0 := by
  refine ⟨fun xe => (dependentJointQ xe : ℝ), fun _ => ((1 / 2 : ℚ) : ℝ), fun i => ((![0, 1 / 2, 0, 0] : Fin 4 → ℚ) i : ℝ),
    fun xe => ?_, fun i => by norm_num, fun i => by fin_cases i <;> norm_num, fun x => ?_, fun b => ?_, ?_⟩
  · dsimp only [dependentJointQ]
    split_ifs <;> norm_num
  · rw [prodBern_cast (fun _ => 1 / 2) x]
    beta_reduce
    exact_mod_cast (by decide +kernel : ∀ x, ∑ b, dependentJointQ (x, b) = prodBernQ (fun _ => 1 / 2) x) x
  · rw [prodBern_cast ![0, 1 / 2, 0, 0] b]
    beta_reduce
    exact_mod_cast (by decide +kernel : ∀ b, ∑ x, dependentJointQ (x, b) = prodBernQ ![0, 1 / 2, 0, 0] b) b
  · rw [masked_cast, condCov_cast]
    exact_mod_cast (by decide +kernel :
      condCovQ (maskedQ dependentJointQ) (atLeast ((Finset.univ.erase 0).erase 1) 2) 0 1 < 0)

end RnaCone
