-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RnaCone.Defs
public import RnaCone.Proofs.Containment
public import RnaCone.Proofs.Coupling
public import RnaCone.Proofs.Observed
public import RnaCone.Proofs.Program
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From the model of Section 2 to the laws of the theorems, and Theorem 3.2(1) under the null `H₀`

The laws of the surviving reads are written as products over the sites. Here they are derived from the model: independent adducts, an
independent background, observed calls `max(X, E)` and read-through with probability `q_l` for every called site.
-/

public section

namespace RnaCone

open MeasureTheory
open scoped NNReal

variable {L : ℕ}

/-- Summing out `(X, E)` over the pairs with `max(X, E) = y` factors over the sites. -/
private lemma maskedLaw_prod (F : Fin L → Bool → Bool → ℝ) (y : Fin L → Bool) :
    maskedLaw (fun xe => ∏ l, F l (xe.1 l) (xe.2 l)) y = ∏ l, ∑ p : Bool × Bool, if (p.1 || p.2) = y l then F l p.1 p.2 else 0 := by
  rw [Fintype.prod_sum, maskedLaw]
  refine (Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin L) (fun _ => Bool) fun _ => Bool) _ _ fun f => ?_).symm
  rw [Finset.prod_ite_zero]
  simp only [Finset.mem_univ, true_imp_iff, funext_iff]
  rfl

theorem def2_1_read_laws_proved (k q e r : Fin L → ℝ) (c : ℝ) (d : ℝ≥0) (y : Fin L → Bool) :
    survWeight k q d y = prodBern (fun l => adductProb k l d) y * readThrough q y ∧
      stateMass c r y = prodBern r y * readThrough (fun _ => c) y ∧
      obsPostWeight k q e d y =
        maskedLaw (fun xe => prodBern (fun l => adductProb k l d) xe.1 * readThrough q xe.1 * prodBern e xe.2) y ∧
      obsPreWeight k q e d y = maskedLaw (fun xe => prodBern (fun l => adductProb k l d) xe.1 * prodBern e xe.2 *
        readThrough q fun l => xe.1 l || xe.2 l) y := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [survWeight, prodBern, readThrough, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun l _ => by cases y l <;> simp [mul_comm]
  · rw [stateMass, prodBern, readThrough, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun l _ => by cases y l <;> simp [mul_comm]
  · let F : Fin L → Bool → Bool → ℝ := fun l a b => (if a then adductProb k l d else 1 - adductProb k l d) * (if a then q l else 1) *
      (if b then e l else 1 - e l)
    have h : (fun xe : (Fin L → Bool) × (Fin L → Bool) => prodBern (fun l => adductProb k l d) xe.1 * readThrough q xe.1 * prodBern e xe.2) =
        fun xe => ∏ l, F l (xe.1 l) (xe.2 l) := by
      funext xe
      simp only [F, prodBern, readThrough, Finset.prod_mul_distrib]
    rw [h, maskedLaw_prod F, obsPostWeight]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [Fintype.sum_prod_type]
    simp only [F]
    cases y l <;> simp
    ring
  · let F : Fin L → Bool → Bool → ℝ := fun l a b => (if a then adductProb k l d else 1 - adductProb k l d) * (if b then e l else 1 - e l) *
      (if a || b then q l else 1)
    have h : (fun xe : (Fin L → Bool) × (Fin L → Bool) => prodBern (fun l => adductProb k l d) xe.1 * prodBern e xe.2 *
          readThrough q fun l => xe.1 l || xe.2 l) = fun xe => ∏ l, F l (xe.1 l) (xe.2 l) := by
      funext xe
      simp only [F, prodBern, readThrough, Finset.prod_mul_distrib]
    rw [h, maskedLaw_prod F, obsPreWeight]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [Fintype.sum_prod_type]
    simp only [F]
    cases y l <;> simp [adductProb] <;> ring

private lemma readThrough_pos (q : Fin L → ℝ) (hq : ∀ l, 0 < q l ∧ q l ≤ 1) (x : Fin L → Bool) : 0 < readThrough q x :=
  Finset.prod_pos fun l _ => by split_ifs; exacts [(hq l).1, one_pos]

private lemma readThrough_or (q : Fin L → ℝ) (hq : ∀ l, 0 < q l ∧ q l ≤ 1) (x e : Fin L → Bool) :
    readThrough q (fun l => x l || e l) = readThrough q x * readThrough q e * psiCoupling q x e := by
  simp only [readThrough, psiCoupling, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  have h0 := (hq l).1.ne'
  have h (a b : Bool) : (if (a || b) = true then q l else 1) = (if a = true then q l else 1) * (if b = true then q l else 1) *
      if (a && b) = true then (q l)⁻¹ else 1 := by cases a <;> cases b <;> simp [h0]
  exact h (x l) (e l)

private lemma survivor_total_pos (q : Fin L → ℝ) (hq : ∀ l, 0 < q l ∧ q l ≤ 1) (ρ : (Fin L → Bool) → ℝ) (h0 : ∀ x, 0 ≤ ρ x)
    (h1 : ∑ x, ρ x = 1) : 0 < ∑ x, ρ x * readThrough q x := by
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1.trans_ne one_ne_zero)
  exact Finset.sum_pos' (fun y _ => mul_nonneg (h0 y) (readThrough_pos q hq y).le)
    ⟨x, Finset.mem_univ x, mul_pos ((h0 x).lt_of_ne' hx) (readThrough_pos q hq x)⟩

theorem thm3_4_pre_law_proved (ρX ρE : (Fin L → Bool) → ℝ) (q : Fin L → ℝ) (hX : ∀ x, 0 ≤ ρX x) (hX1 : ∑ x, ρX x = 1)
    (hE : ∀ e, 0 ≤ ρE e) (hE1 : ∑ e, ρE e = 1) (hq : ∀ l, 0 < q l ∧ q l ≤ 1) :
    ((∀ x, 0 ≤ survivorLaw q ρX x) ∧ ∑ x, survivorLaw q ρX x = 1) ∧ ((∀ e, 0 ≤ survivorLaw q ρE e) ∧ ∑ e, survivorLaw q ρE e = 1) ∧
      ∀ x e, preLaw (survivorLaw q ρX) (survivorLaw q ρE) q (x, e) = ρX x * ρE e * readThrough q (fun l => x l || e l) /
        ∑ xe : (Fin L → Bool) × (Fin L → Bool), ρX xe.1 * ρE xe.2 * readThrough q fun l => xe.1 l || xe.2 l := by
  have law (ρ : (Fin L → Bool) → ℝ) (h0 : ∀ x, 0 ≤ ρ x) (h1 : ∑ x, ρ x = 1) :
      (∀ x, 0 ≤ survivorLaw q ρ x) ∧ ∑ x, survivorLaw q ρ x = 1 := by
    have hp := survivor_total_pos q hq ρ h0 h1
    exact ⟨fun x => div_nonneg (mul_nonneg (h0 x) (readThrough_pos q hq x).le) hp.le, by
      simp only [survivorLaw]
      rw [← Finset.sum_div, div_self hp.ne']⟩
  refine ⟨law ρX hX hX1, law ρE hE hE1, fun x e => ?_⟩
  have hZX := (survivor_total_pos q hq ρX hX hX1).ne'
  have hZE := (survivor_total_pos q hq ρE hE hE1).ne'
  have key (x e : Fin L → Bool) : survivorLaw q ρX x * survivorLaw q ρE e * psiCoupling q x e =
      ρX x * ρE e * readThrough q (fun l => x l || e l) * ((∑ y, ρX y * readThrough q y) * ∑ y, ρE y * readThrough q y)⁻¹ := by
    rw [readThrough_or q hq, survivorLaw, survivorLaw]
    field_simp
  rw [preLaw]
  simp only [key]
  rw [← Finset.sum_mul, mul_div_mul_right _ _ (inv_ne_zero (mul_ne_zero hZX hZE))]

theorem rem3_3_population_proved (w : (Fin L → Bool) → ℝ) (hw : ∀ x, 0 ≤ w x) (_hpos : 0 < massOf w Finset.univ) :
    (Matrix.of fun i j => condCov w Finset.univ i j).PosSemidef ∧
      (∀ i, condCov w Finset.univ i i = bernCap (fun l => condE w Finset.univ fun x => ind (x l)) i) ∧
      ((∀ i j, i ≠ j → 0 ≤ condCov w Finset.univ i j) →
        InFdnn (bernCap fun l => condE w Finset.univ fun x => ind (x l)) (Matrix.of fun i j => condCov w Finset.univ i j)) := by
  have hd (i) : condCov w Finset.univ i i = bernCap (fun l => condE w Finset.univ fun x => ind (x l)) i := ObsEngine.cov_diag w _ i
  refine ⟨condCov_psd w hw, hd, fun h => ⟨⟨condCov_psd w hw, fun i j => ?_⟩, fun i => (hd i).le⟩⟩
  rw [Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    obtain ⟨h0, h1⟩ := condE_mem w hw Finset.univ (fun x => ind (x i)) (fun x => ind_nonneg _) fun x => ind_le_one _
    rw [hd]
    exact mul_nonneg h0 (sub_nonneg.mpr h1)
  · exact h i j hij

theorem thm3_2_caps_proved (phat sp : Fin L → ℝ) (z : ℝ) (i : Fin L) :
    (max 0 (phat i - z * sp i) < min 1 (phat i + z * sp i) → 0 < uCap phat sp z i ∧
      ∃ p ∈ Set.Icc (phat i - z * sp i) (phat i + z * sp i) ∩ Set.Icc 0 1, uCap phat sp z i = p * (1 - p)) ∧
      (0 ≤ phat i ∧ phat i ≤ 1 → 0 < z * sp i → max 0 (phat i - z * sp i) < min 1 (phat i + z * sp i)) ∧
      ∀ p, 0 < p ∧ p < 1 → 0 < z * sp i → |p - phat i| ≤ z * sp i → max 0 (phat i - z * sp i) < min 1 (phat i + z * sp i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    obtain ⟨p, hp1, hp2⟩ := exists_between h
    rw [max_lt_iff] at hp1
    rw [lt_min_iff] at hp2
    have hmem : p ∈ Set.Icc (phat i - z * sp i) (phat i + z * sp i) ∩ Set.Icc 0 1 := ⟨⟨hp1.2.le, hp2.2.le⟩, ⟨hp1.1.le, hp2.1.le⟩⟩
    have hc : IsCompact ((fun p : ℝ => p * (1 - p)) '' (Set.Icc (phat i - z * sp i) (phat i + z * sp i) ∩ Set.Icc 0 1)) :=
      (isCompact_Icc.inter isCompact_Icc).image (by fun_prop)
    refine ⟨(mul_pos hp1.1 (sub_pos.mpr hp2.1)).trans_le (le_csSup hc.bddAbove ⟨p, hmem, rfl⟩), ?_⟩
    obtain ⟨s, hs, he⟩ := hc.sSup_mem ⟨_, p, hmem, rfl⟩
    exact ⟨s, hs, he.symm⟩
  · rintro ⟨h0, h1⟩ hz
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    refine ⟨⟨one_pos, ?_⟩, ?_, ?_⟩ <;> linarith
  · rintro p ⟨h0, h1⟩ hz hb
    obtain ⟨b1, b2⟩ := abs_le.mp hb
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    refine ⟨⟨one_pos, ?_⟩, ?_, ?_⟩ <;> linarith

/-- What Theorem 3.1 gives for a set of pairs of different sites. -/
private lemma null_representation (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (k q : Fin L → ℝ) (hk : ∀ i, 0 ≤ k i)
    (hq : ∀ i, 0 < q i ∧ q i ≤ 1) (P : Finset (Fin L × Fin L)) (hP : ∀ ij ∈ P, ij.1 < ij.2) :
    (∀ i, 0 ≤ pChem ν k q i ∧ pChem ν k q i ≤ 1) ∧ ∃ S : Matrix (Fin L) (Fin L) ℝ, InFdnn (bernCap (pChem ν k q)) S ∧
      ∀ ij ∈ P, S ij.1 ij.2 = cChem ν k q ij.1 ij.2 := by
  obtain ⟨S, hS, h⟩ := thm3_1_proved ν k q hk hq
  exact ⟨fun i => condE_mem _ (survMass_nonneg ν hk hq) _ _ (fun x => ind_nonneg _) fun x => ind_le_one _,
    S, hS, fun ij hij => h _ _ (hP ij hij).ne⟩

private lemma clipped_nonempty (phat sp : Fin L → ℝ) (z : ℝ) (p : Fin L → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (h : ∀ i, |p i - phat i| ≤ z * sp i) (i : Fin L) :
    (Set.Icc (phat i - z * sp i) (phat i + z * sp i) ∩ Set.Icc 0 1).Nonempty := by
  obtain ⟨h1, h2⟩ := abs_le.mp (h i)
  exact ⟨p i, ⟨by linarith, by linarith⟩, hp i⟩

theorem thm3_2_null_type_one_proved (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (k q : Fin L → ℝ) (hk : ∀ i, 0 ≤ k i)
    (hq : ∀ i, 0 < q i ∧ q i ≤ 1) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Finset (Fin L × Fin L))
    (hP : ∀ ij ∈ P, ij.1 < ij.2) (Chat sig : Ω → Fin L → Fin L → ℝ) (phat sp : Ω → Fin L → ℝ)
    (_hsp : ∀ ω i, 0 < sp ω i) (_hsig : ∀ ω, ∀ ij ∈ P, 0 < sig ω ij.1 ij.2) (z α : ℝ) (hz : 0 ≤ z) (_hα : 0 ≤ α)
    (hmeas : MeasurableSet {ω | (∀ i, |pChem ν k q i - phat ω i| ≤ z * sp ω i) ∧
      ∀ ij ∈ P, |cChem ν k q ij.1 ij.2 - Chat ω ij.1 ij.2| ≤ z * sig ω ij.1 ij.2})
    (hcover : ENNReal.ofReal (1 - α) ≤ μ {ω | (∀ i, |pChem ν k q i - phat ω i| ≤ z * sp ω i) ∧
      ∀ ij ∈ P, |cChem ν k q ij.1 ij.2 - Chat ω ij.1 ij.2| ≤ z * sig ω ij.1 ij.2}) :
    μ {ω | (∃ i, Set.Icc (phat ω i - z * sp ω i) (phat ω i + z * sp ω i) ∩ Set.Icc 0 1 = ∅) ∨
        z < tStar P (Chat ω) (sig ω) (uCap (phat ω) (sp ω) z)} ≤ ENNReal.ofReal α := by
  obtain ⟨hp, hS⟩ := null_representation ν k q hk hq P hP
  set E := {ω | (∀ i, |pChem ν k q i - phat ω i| ≤ z * sp ω i) ∧ ∀ ij ∈ P, |cChem ν k q ij.1 ij.2 - Chat ω ij.1 ij.2| ≤ z * sig ω ij.1 ij.2} with hE
  have hsub : {ω | (∃ i, Set.Icc (phat ω i - z * sp ω i) (phat ω i + z * sp ω i) ∩ Set.Icc 0 1 = ∅) ∨
      z < tStar P (Chat ω) (sig ω) (uCap (phat ω) (sp ω) z)} ⊆ Eᶜ := by
    intro ω hω hbox
    rcases hω with ⟨i, hi⟩ | hω
    · exact (clipped_nonempty (phat ω) (sp ω) z _ hp hbox.1 i).ne_empty hi
    · exact absurd hω (not_lt.mpr (tStar_uCap_le P (Chat ω) (sig ω) (phat ω) (sp ω) z z hz _ _ hp hbox.1 hbox.2 hS))
  refine (measure_mono hsub).trans ?_
  rw [prob_compl_eq_one_sub hmeas, tsub_le_iff_right]
  calc (1 : ENNReal) = ENNReal.ofReal (α + (1 - α)) := by rw [show α + (1 - α) = 1 by ring, ENNReal.ofReal_one]
    _ ≤ ENNReal.ofReal α + ENNReal.ofReal (1 - α) := ENNReal.ofReal_add_le
    _ ≤ ENNReal.ofReal α + μ E := by gcongr

theorem thm3_2_null_union_bound_proved (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (k q : Fin L → ℝ) (hk : ∀ i, 0 ≤ k i)
    (hq : ∀ i, 0 < q i ∧ q i ≤ 1) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (P : Finset (Fin L × Fin L))
    (hP : ∀ ij ∈ P, ij.1 < ij.2) (Chat sig : Ω → Fin L → Fin L → ℝ) (phat sp : Ω → Fin L → ℝ)
    (_hsp : ∀ ω i, 0 < sp ω i) (_hsig : ∀ ω, ∀ ij ∈ P, 0 < sig ω ij.1 ij.2) (z₀ z' α₀ α' : ℝ) (_hz₀ : 0 ≤ z₀) (hz' : 0 ≤ z')
    (_hα₀ : 0 ≤ α₀) (_hα' : 0 ≤ α')
    (hp_miss : μ {ω | ¬ ∀ i, |pChem ν k q i - phat ω i| ≤ z₀ * sp ω i} ≤ ENNReal.ofReal α₀)
    (hC_miss : μ {ω | ¬ ∀ ij ∈ P, |cChem ν k q ij.1 ij.2 - Chat ω ij.1 ij.2| ≤ z' * sig ω ij.1 ij.2} ≤ ENNReal.ofReal α') :
    μ {ω | (∃ i, Set.Icc (phat ω i - z₀ * sp ω i) (phat ω i + z₀ * sp ω i) ∩ Set.Icc 0 1 = ∅) ∨
        z' < tStar P (Chat ω) (sig ω) (uCap (phat ω) (sp ω) z₀)} ≤ ENNReal.ofReal α' + ENNReal.ofReal α₀ := by
  obtain ⟨hp, hS⟩ := null_representation ν k q hk hq P hP
  refine ((measure_mono fun ω hω => ?_).trans (measure_union_le _ _)).trans (add_le_add hC_miss hp_miss)
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
  rcases hω with ⟨i, hi⟩ | hω
  · exact (clipped_nonempty (phat ω) (sp ω) z₀ _ hp hc.2 i).ne_empty hi
  · exact absurd hω (not_lt.mpr (tStar_uCap_le P (Chat ω) (sig ω) (phat ω) (sp ω) z₀ z' hz' _ _ hp hc.2 hc.1 hS))

end RnaCone
