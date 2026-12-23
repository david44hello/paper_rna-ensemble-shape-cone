-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RnaCone.Defs
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Proofs for Theorem 3.2 (Slater point, attainment, calibration, read-filter boundary lemma)
-/

public section

namespace RnaCone

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

variable {L : ℕ}

/-! ### Slater point -/

theorem slaterPoint_apply' (ε : ℝ) (i j : Fin L) :
    (slaterPoint ε : Matrix (Fin L) (Fin L) ℝ) i j = (if i = j then ε else 0) + ε := by
  unfold slaterPoint
  by_cases h : i = j
  · subst h; simp
  · simp [h]

theorem thm3_2_slater_proved (u : Fin L → ℝ) (ε : ℝ) (hε : 0 < ε) (hu : ∀ i, 2 * ε < u i) :
    (slaterPoint ε : Matrix (Fin L) (Fin L) ℝ).PosDef ∧
      (∀ i j, 0 < (slaterPoint ε : Matrix (Fin L) (Fin L) ℝ) i j) ∧
      ∀ i, (slaterPoint ε : Matrix (Fin L) (Fin L) ℝ) i i < u i := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (ε • (1 : Matrix (Fin L) (Fin L) ℝ)).PosDef := Matrix.PosDef.one.smul hε
    have hJ : (Matrix.of fun _ _ => (1 : ℝ) : Matrix (Fin L) (Fin L) ℝ).PosSemidef := by
      have := Matrix.posSemidef_vecMulVec_self_star (fun _ : Fin L => (1 : ℝ))
      convert this using 1
      ext i j
      simp [Matrix.vecMulVec]
    exact h1.add_posSemidef (hJ.smul hε.le)
  · intro i j
    rw [slaterPoint_apply']
    split_ifs <;> linarith
  · intro i
    rw [slaterPoint_apply', if_pos rfl]
    linarith [hu i]

/-! ### Feasibility helpers -/

theorem tStar_le_of_feasible (P : Finset (Fin L × Fin L)) (Chat sig : Fin L → Fin L → ℝ)
    (u : Fin L → ℝ) (t : ℝ) (ht : 0 ≤ t) (S : Matrix (Fin L) (Fin L) ℝ) (hS : InFdnn u S)
    (hP : ∀ ij ∈ P, |S ij.1 ij.2 - Chat ij.1 ij.2| ≤ t * sig ij.1 ij.2) :
    tStar P Chat sig u ≤ t :=
  csInf_le ⟨0, fun _ h => h.1⟩ ⟨ht, S, hS, hP⟩

theorem tStarFree_le_of_feasible (P : Finset (Fin L × Fin L)) (Chat sig : Fin L → Fin L → ℝ)
    (t : ℝ) (ht : 0 ≤ t) (S : Matrix (Fin L) (Fin L) ℝ) (hS : InKdnn S)
    (hP : ∀ ij ∈ P, |S ij.1 ij.2 - Chat ij.1 ij.2| ≤ t * sig ij.1 ij.2) :
    tStarFree P Chat sig ≤ t :=
  csInf_le ⟨0, fun _ h => h.1⟩ ⟨ht, S, hS, hP⟩

theorem bern_le_quarter (x : ℝ) : x * (1 - x) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (x - 1 / 2)]

theorem bern_le_uCap (phat sp : Fin L → ℝ) (z : ℝ) (i : Fin L) (x : ℝ)
    (hx : 0 ≤ x ∧ x ≤ 1) (hbox : |x - phat i| ≤ z * sp i) :
    x * (1 - x) ≤ uCap phat sp z i := by
  unfold uCap
  refine le_csSup ⟨1 / 4, ?_⟩ ⟨x, ⟨?_, hx⟩, rfl⟩
  · rintro _ ⟨q, _, rfl⟩
    exact bern_le_quarter q
  · rw [abs_le] at hbox
    constructor <;> linarith [hbox.1, hbox.2]

/-- The coverage step with possibly different levels for the caps (`z₀`) and the covariance
box (`z`). -/
theorem tStar_uCap_le (P : Finset (Fin L × Fin L)) (Chat sig : Fin L → Fin L → ℝ)
    (phat sp : Fin L → ℝ) (z₀ z : ℝ) (hz : 0 ≤ z) (p : Fin L → ℝ) (C : Fin L → Fin L → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hboxp : ∀ i, |p i - phat i| ≤ z₀ * sp i)
    (hboxC : ∀ ij ∈ P, |C ij.1 ij.2 - Chat ij.1 ij.2| ≤ z * sig ij.1 ij.2)
    (hH0 : ∃ S : Matrix (Fin L) (Fin L) ℝ, InFdnn (bernCap p) S ∧
      ∀ ij ∈ P, S ij.1 ij.2 = C ij.1 ij.2) :
    tStar P Chat sig (uCap phat sp z₀) ≤ z := by
  obtain ⟨S, hS, hSC⟩ := hH0
  refine tStar_le_of_feasible P Chat sig _ z hz S
    ⟨hS.1, fun i => (hS.2 i).trans (bern_le_uCap phat sp z₀ i (p i) (hp i) (hboxp i))⟩ ?_
  intro ij hij
  rw [hSC ij hij]
  exact hboxC ij hij

theorem thm3_2_on_coverage_proved (P : Finset (Fin L × Fin L)) (Chat sig : Fin L → Fin L → ℝ)
    (phat sp : Fin L → ℝ) (z : ℝ) (hz : 0 ≤ z) (p : Fin L → ℝ) (C : Fin L → Fin L → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hboxp : ∀ i, |p i - phat i| ≤ z * sp i)
    (hboxC : ∀ ij ∈ P, |C ij.1 ij.2 - Chat ij.1 ij.2| ≤ z * sig ij.1 ij.2)
    (hH0 : ∃ S : Matrix (Fin L) (Fin L) ℝ, InFdnn (bernCap p) S ∧
      ∀ ij ∈ P, S ij.1 ij.2 = C ij.1 ij.2) :
    tStar P Chat sig (uCap phat sp z) ≤ z :=
  tStar_uCap_le P Chat sig phat sp z z hz p C hp hboxp hboxC hH0

theorem thm3_2_type_one_proved {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (P : Finset (Fin L × Fin L)) (Chat sig : Ω → Fin L → Fin L → ℝ) (phat sp : Ω → Fin L → ℝ)
    (_hsp : ∀ ω i, 0 < sp ω i) (_hsig : ∀ ω, ∀ ij ∈ P, 0 < sig ω ij.1 ij.2) (z α : ℝ) (hz : 0 ≤ z) (_hα : 0 ≤ α) (p : Fin L → ℝ) (C : Fin L → Fin L → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hH0 : ∃ S : Matrix (Fin L) (Fin L) ℝ, InFdnn (bernCap p) S ∧
      ∀ ij ∈ P, S ij.1 ij.2 = C ij.1 ij.2)
    (hmeas : MeasurableSet {ω | (∀ i, |p i - phat ω i| ≤ z * sp ω i) ∧
      ∀ ij ∈ P, |C ij.1 ij.2 - Chat ω ij.1 ij.2| ≤ z * sig ω ij.1 ij.2})
    (hcover : ENNReal.ofReal (1 - α) ≤ μ {ω | (∀ i, |p i - phat ω i| ≤ z * sp ω i) ∧
      ∀ ij ∈ P, |C ij.1 ij.2 - Chat ω ij.1 ij.2| ≤ z * sig ω ij.1 ij.2}) :
    μ {ω | z < tStar P (Chat ω) (sig ω) (uCap (phat ω) (sp ω) z)} ≤ ENNReal.ofReal α := by
  set E := {ω | (∀ i, |p i - phat ω i| ≤ z * sp ω i) ∧
      ∀ ij ∈ P, |C ij.1 ij.2 - Chat ω ij.1 ij.2| ≤ z * sig ω ij.1 ij.2} with hE
  have hsub : {ω | z < tStar P (Chat ω) (sig ω) (uCap (phat ω) (sp ω) z)} ⊆ Eᶜ := by
    intro ω hω hEω
    have := tStar_uCap_le P (Chat ω) (sig ω) (phat ω) (sp ω) z z hz p C hp hEω.1 hEω.2 hH0
    exact absurd hω (not_lt.2 this)
  calc μ {ω | z < tStar P (Chat ω) (sig ω) (uCap (phat ω) (sp ω) z)} ≤ μ Eᶜ := measure_mono hsub
    _ = 1 - μ E := prob_compl_eq_one_sub hmeas
    _ ≤ ENNReal.ofReal α := by
      rw [tsub_le_iff_right]
      calc (1 : ENNReal) = ENNReal.ofReal (α + (1 - α)) := by
            rw [show α + (1 - α) = 1 by ring, ENNReal.ofReal_one]
        _ ≤ ENNReal.ofReal α + ENNReal.ofReal (1 - α) := ENNReal.ofReal_add_le
        _ ≤ ENNReal.ofReal α + μ E := by gcongr

theorem thm3_2_union_bound_proved {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P : Finset (Fin L × Fin L)) (Chat sig : Ω → Fin L → Fin L → ℝ) (phat sp : Ω → Fin L → ℝ)
    (_hsp : ∀ ω i, 0 < sp ω i) (_hsig : ∀ ω, ∀ ij ∈ P, 0 < sig ω ij.1 ij.2) (z₀ z' α₀ α' : ℝ) (_hz₀ : 0 ≤ z₀) (hz' : 0 ≤ z') (p : Fin L → ℝ)
    (C : Fin L → Fin L → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hH0 : ∃ S : Matrix (Fin L) (Fin L) ℝ, InFdnn (bernCap p) S ∧
      ∀ ij ∈ P, S ij.1 ij.2 = C ij.1 ij.2)
    (hp_miss : μ {ω | ¬ ∀ i, |p i - phat ω i| ≤ z₀ * sp ω i} ≤ ENNReal.ofReal α₀)
    (hC_miss : μ {ω | ¬ ∀ ij ∈ P, |C ij.1 ij.2 - Chat ω ij.1 ij.2| ≤ z' * sig ω ij.1 ij.2} ≤
      ENNReal.ofReal α') :
    μ {ω | z' < tStar P (Chat ω) (sig ω) (uCap (phat ω) (sp ω) z₀)} ≤
      ENNReal.ofReal α' + ENNReal.ofReal α₀ := by
  have hsub : {ω | z' < tStar P (Chat ω) (sig ω) (uCap (phat ω) (sp ω) z₀)} ⊆
      {ω | ¬ ∀ ij ∈ P, |C ij.1 ij.2 - Chat ω ij.1 ij.2| ≤ z' * sig ω ij.1 ij.2} ∪
        {ω | ¬ ∀ i, |p i - phat ω i| ≤ z₀ * sp ω i} := by
    intro ω hω
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
    obtain ⟨hC, hp'⟩ := hc
    exact absurd hω (not_lt.2
      (tStar_uCap_le P (Chat ω) (sig ω) (phat ω) (sp ω) z₀ z' hz' p C hp hp' hC hH0))
  calc μ {ω | z' < tStar P (Chat ω) (sig ω) (uCap (phat ω) (sp ω) z₀)}
      ≤ μ ({ω | ¬ ∀ ij ∈ P, |C ij.1 ij.2 - Chat ω ij.1 ij.2| ≤ z' * sig ω ij.1 ij.2} ∪
        {ω | ¬ ∀ i, |p i - phat ω i| ≤ z₀ * sp ω i}) := measure_mono hsub
    _ ≤ μ {ω | ¬ ∀ ij ∈ P, |C ij.1 ij.2 - Chat ω ij.1 ij.2| ≤ z' * sig ω ij.1 ij.2} +
        μ {ω | ¬ ∀ i, |p i - phat ω i| ≤ z₀ * sp ω i} := measure_union_le _ _
    _ ≤ ENNReal.ofReal α' + ENNReal.ofReal α₀ := add_le_add hC_miss hp_miss

theorem thm3_2_universal_caps_proved (P : Finset (Fin L × Fin L)) (Chat sig : Fin L → Fin L → ℝ)
    (z : ℝ) (hz : 0 ≤ z) (p : Fin L → ℝ) (C : Fin L → Fin L → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hboxC : ∀ ij ∈ P, |C ij.1 ij.2 - Chat ij.1 ij.2| ≤ z * sig ij.1 ij.2)
    (hH0 : ∃ S : Matrix (Fin L) (Fin L) ℝ, InFdnn (bernCap p) S ∧
      ∀ ij ∈ P, S ij.1 ij.2 = C ij.1 ij.2) :
    tStar P Chat sig (fun _ => 1 / 4) ≤ z ∧ tStarFree P Chat sig ≤ z := by
  obtain ⟨S, hS, hSC⟩ := hH0
  have hfeas : ∀ ij ∈ P, |S ij.1 ij.2 - Chat ij.1 ij.2| ≤ z * sig ij.1 ij.2 := by
    intro ij hij
    rw [hSC ij hij]
    exact hboxC ij hij
  refine ⟨tStar_le_of_feasible P Chat sig _ z hz S
    ⟨hS.1, fun i => (hS.2 i).trans (bern_le_quarter (p i))⟩ hfeas,
    tStarFree_le_of_feasible P Chat sig z hz S hS.1 hfeas⟩

theorem hits_le_hits_or (x e : Fin L → Bool) :
    hits x Finset.univ ≤ hits (fun l => x l || e l) Finset.univ := by
  unfold hits
  refine Finset.card_le_card fun l hl => ?_
  simp only [Finset.mem_filter] at hl ⊢
  exact ⟨hl.1, by simp [hl.2]⟩

theorem thm3_2_tau_chem_le_obs_proved {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X E : Ω → Fin L → Bool) (Mmax : ℕ) :
    μ {ω | Mmax < hits (X ω) Finset.univ} ≤
      μ {ω | Mmax < hits (fun l => X ω l || E ω l) Finset.univ} :=
  measure_mono fun ω hω => lt_of_lt_of_le hω (hits_le_hits_or (X ω) (E ω))

/-! ### Attainment: compactness of `F_DNN(u)` -/

theorem continuous_entry (i j : Fin L) :
    Continuous fun S : Matrix (Fin L) (Fin L) ℝ => S i j :=
  (continuous_apply j).comp (continuous_apply i)

theorem psd_two_mul_entry_le {S : Matrix (Fin L) (Fin L) ℝ} (hS : S.PosSemidef) (i j : Fin L) :
    2 * S i j ≤ S i i + S j j := by
  by_cases hij : i = j
  · subst hij; linarith
  have hsym : S j i = S i j := by simpa using hS.isHermitian.apply i j
  have h := hS.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ) - Pi.single j 1)
  simp [dotProduct, Matrix.mulVec, Pi.single_apply, sub_mul, mul_sub, Finset.sum_sub_distrib,
    hij, Ne.symm hij] at h
  linarith

theorem isClosed_Fdnn (u : Fin L → ℝ) :
    IsClosed {S : Matrix (Fin L) (Fin L) ℝ | InFdnn u S} := by
  have h1 : IsClosed {S : Matrix (Fin L) (Fin L) ℝ | ∀ i j, 0 ≤ S i j} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_le continuous_const (continuous_entry i j)
  have h2 : IsClosed {S : Matrix (Fin L) (Fin L) ℝ | ∀ i, S i i ≤ u i} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (continuous_entry i i) continuous_const
  exact (Matrix.posSemidef_is_closed.inter h1).inter h2

theorem isCompact_Fdnn (u : Fin L → ℝ) (hu : ∀ i, 0 ≤ u i) :
    IsCompact {S : Matrix (Fin L) (Fin L) ℝ | InFdnn u S} := by
  have hbox : IsCompact ((Set.univ.pi fun _ : Fin L => Set.univ.pi fun _ : Fin L =>
      Set.Icc (0 : ℝ) (∑ k, u k)) : Set (Matrix (Fin L) (Fin L) ℝ)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine IsCompact.of_isClosed_subset hbox (isClosed_Fdnn u) ?_
  intro S hS i _ j _
  have hle : ∀ k, u k ≤ ∑ k, u k := fun k =>
    Finset.single_le_sum (fun k _ => hu k) (Finset.mem_univ k)
  have h2 := psd_two_mul_entry_le hS.1.1 i j
  exact ⟨hS.1.2 i j, by linarith [hS.2 i, hS.2 j, hle i, hle j]⟩

theorem isClosed_boxP (P : Finset (Fin L × Fin L)) (Chat sig : Fin L → Fin L → ℝ) (c : ℝ) :
    IsClosed {S : Matrix (Fin L) (Fin L) ℝ |
      ∀ ij ∈ P, |S ij.1 ij.2 - Chat ij.1 ij.2| ≤ c * sig ij.1 ij.2} := by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun ij => isClosed_iInter fun _ =>
    isClosed_le (continuous_abs.comp ((continuous_entry ij.1 ij.2).sub continuous_const))
      continuous_const

theorem thm3_2_attained_proved (P : Finset (Fin L × Fin L)) (Chat sig : Fin L → Fin L → ℝ)
    (u : Fin L → ℝ) (hu : ∀ i, 0 < u i) (hsig : ∀ ij ∈ P, 0 < sig ij.1 ij.2) :
    0 ≤ tStar P Chat sig u ∧ ∃ S : Matrix (Fin L) (Fin L) ℝ, InFdnn u S ∧
      ∀ ij ∈ P, |S ij.1 ij.2 - Chat ij.1 ij.2| ≤ tStar P Chat sig u * sig ij.1 ij.2 := by
  set T : Set ℝ := {t : ℝ | 0 ≤ t ∧ ∃ S : Matrix (Fin L) (Fin L) ℝ, InFdnn u S ∧
    ∀ ij ∈ P, |S ij.1 ij.2 - Chat ij.1 ij.2| ≤ t * sig ij.1 ij.2} with hT
  have htS : tStar P Chat sig u = sInf T := rfl
  have hne : T.Nonempty := by
    refine ⟨∑ ij ∈ P, |Chat ij.1 ij.2| / sig ij.1 ij.2,
      Finset.sum_nonneg fun ij hij => div_nonneg (abs_nonneg _) (hsig ij hij).le, 0,
      ⟨⟨Matrix.PosSemidef.zero, fun i j => le_refl _⟩, fun i => (hu i).le⟩, ?_⟩
    intro ij hij
    have hle : |Chat ij.1 ij.2| / sig ij.1 ij.2 ≤ ∑ ij ∈ P, |Chat ij.1 ij.2| / sig ij.1 ij.2 :=
      Finset.single_le_sum (f := fun ij : Fin L × Fin L => |Chat ij.1 ij.2| / sig ij.1 ij.2)
        (fun ij hij => div_nonneg (abs_nonneg _) (hsig ij hij).le) hij
    rw [div_le_iff₀ (hsig ij hij)] at hle
    simpa using hle
  have h0 : 0 ≤ sInf T := le_csInf hne fun t ht => ht.1
  refine ⟨htS ▸ h0, ?_⟩
  rw [htS]
  let F : ℕ → Set (Matrix (Fin L) (Fin L) ℝ) := fun n =>
    {S | InFdnn u S} ∩ {S | ∀ ij ∈ P,
      |S ij.1 ij.2 - Chat ij.1 ij.2| ≤ (sInf T + 1 / ((n : ℝ) + 1)) * sig ij.1 ij.2}
  have hcl : ∀ n, IsClosed (F n) := fun n =>
    (isClosed_Fdnn u).inter (isClosed_boxP P Chat sig _)
  have hmono : ∀ n, F (n + 1) ⊆ F n := by
    intro n S hS
    refine ⟨hS.1, fun ij hij => (hS.2 ij hij).trans
      (mul_le_mul_of_nonneg_right ?_ (hsig ij hij).le)⟩
    have : 1 / (((n + 1 : ℕ) : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
    linarith
  have hnonempty : ∀ n, (F n).Nonempty := by
    intro n
    have hlt : sInf T < sInf T + 1 / ((n : ℝ) + 1) := lt_add_of_pos_right _ (by positivity)
    obtain ⟨t, ⟨_, S, hS, hP⟩, htlt⟩ := exists_lt_of_csInf_lt hne hlt
    exact ⟨S, hS, fun ij hij =>
      (hP ij hij).trans (mul_le_mul_of_nonneg_right htlt.le (hsig ij hij).le)⟩
  have hcpt : IsCompact (F 0) :=
    (isCompact_Fdnn u fun i => (hu i).le).of_isClosed_subset (hcl 0) Set.inter_subset_left
  obtain ⟨S, hS⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F hmono hnonempty hcpt hcl
  rw [Set.mem_iInter] at hS
  refine ⟨S, (hS 0).1, fun ij hij => ?_⟩
  have hlim : Tendsto (fun n : ℕ => (sInf T + 1 / ((n : ℝ) + 1)) * sig ij.1 ij.2) atTop
      (𝓝 ((sInf T + 0) * sig ij.1 ij.2)) :=
    (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat).mul_const _
  rw [add_zero] at hlim
  exact ge_of_tendsto' hlim fun n => (hS n).2 ij hij

/-! ### Read-filter boundary lemma -/

section FilterBound

variable {Ω : Type*} [MeasurableSpace Ω]

theorem integral_cond_eq' (μ : Measure Ω) (A : Set Ω) (f : Ω → ℝ) :
    ∫ ω, f ω ∂μ[|A] = (μ.real A)⁻¹ * ∫ ω in A, f ω ∂μ := by
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    Measure.real]

theorem integrable_of_abs_le_one' (ν : Measure Ω) [IsFiniteMeasure ν] {f : Ω → ℝ}
    (hf : Measurable f) (hb : ∀ ω, |f ω| ≤ 1) : Integrable f ν :=
  Integrable.of_bound hf.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hb ω)

theorem memLp_of_abs_le_one' (ν : Measure Ω) [IsFiniteMeasure ν] {f : Ω → ℝ}
    (hf : Measurable f) (hb : ∀ ω, |f ω| ≤ 1) : MemLp f 2 ν :=
  MemLp.of_bound hf.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hb ω)

theorem abs_setIntegral_le_measureReal (μ : Measure Ω) [IsFiniteMeasure μ] (s : Set Ω)
    {f : Ω → ℝ} (hb : ∀ ω, |f ω| ≤ 1) : |∫ ω in s, f ω ∂μ| ≤ μ.real s := by
  have h := norm_setIntegral_le_of_norm_le_const (μ := μ) (s := s) (f := f) (C := 1)
    (measure_lt_top μ s) (fun ω _ => by rw [Real.norm_eq_abs]; exact hb ω)
  rw [Real.norm_eq_abs, one_mul] at h
  exact h

theorem cond_mean_mem (μ : Measure Ω) (A : Set Ω) [IsProbabilityMeasure μ[|A]] {f : Ω → ℝ}
    (hf : Measurable f) (hb : ∀ ω, 0 ≤ f ω ∧ f ω ≤ 1) :
    0 ≤ ∫ ω, f ω ∂μ[|A] ∧ ∫ ω, f ω ∂μ[|A] ≤ 1 := by
  have hb' : ∀ ω, |f ω| ≤ 1 := fun ω => abs_le.2 ⟨by linarith [(hb ω).1], (hb ω).2⟩
  refine ⟨integral_nonneg fun ω => (hb ω).1, ?_⟩
  have := integral_mono (μ := μ[|A]) (integrable_of_abs_le_one' _ hf hb')
    (integrable_const (1 : ℝ)) (fun ω => (hb ω).2)
  simpa using this

/-- The law of total covariance over `{A, Aᶜ}`, in the bounded form used by the paper:
`|μ(A) Cov(f, g | A) - Cov(f, g)| ≤ μ(Aᶜ) (1 + μ(Aᶜ))` for `[0, 1]`-valued `f, g`. -/
theorem cov_cond_bound (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Set Ω)
    (hA : MeasurableSet A) (hA0 : 0 < μ.real A) (f g : Ω → ℝ) (hfm : Measurable f)
    (hgm : Measurable g) (hf : ∀ ω, 0 ≤ f ω ∧ f ω ≤ 1) (hg : ∀ ω, 0 ≤ g ω ∧ g ω ≤ 1) :
    |μ.real A * covariance f g μ[|A] - covariance f g μ| ≤ μ.real Aᶜ * (1 + μ.real Aᶜ) := by
  have hμA : μ A ≠ 0 := by
    intro h
    have : μ.real A = 0 := by simp [Measure.real, h]
    linarith
  have : IsProbabilityMeasure μ[|A] := cond_isProbabilityMeasure hμA
  obtain ⟨a, ha⟩ : ∃ a, ∫ ω, f ω ∂μ[|A] = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, ∫ ω, g ω ∂μ[|A] = b := ⟨_, rfl⟩
  have ha01 := cond_mean_mem μ A hfm hf
  have hb01 := cond_mean_mem μ A hgm hg
  rw [ha] at ha01
  rw [hb] at hb01
  have hF : ∀ ω, |f ω - a| ≤ 1 := fun ω =>
    abs_le.2 ⟨by linarith [(hf ω).1, ha01.2], by linarith [(hf ω).2, ha01.1]⟩
  have hG : ∀ ω, |g ω - b| ≤ 1 := fun ω =>
    abs_le.2 ⟨by linarith [(hg ω).1, hb01.2], by linarith [(hg ω).2, hb01.1]⟩
  have hFm : Measurable fun ω => f ω - a := hfm.sub measurable_const
  have hGm : Measurable fun ω => g ω - b := hgm.sub measurable_const
  have hFG : ∀ ω, |(f ω - a) * (g ω - b)| ≤ 1 := fun ω => by
    rw [abs_mul]
    nlinarith [hF ω, hG ω, abs_nonneg (f ω - a), abs_nonneg (g ω - b)]
  have hFGm : Measurable fun ω => (f ω - a) * (g ω - b) := hFm.mul hGm
  -- conditional covariance as a set integral over `A`
  have h1 : covariance f g μ[|A] =
      (μ.real A)⁻¹ * ∫ ω in A, (f ω - a) * (g ω - b) ∂μ := by
    rw [covariance, ha, hb, integral_cond_eq']
  -- unconditional covariance after centring at the conditional means
  have h2 : covariance f g μ =
      (∫ ω, (f ω - a) * (g ω - b) ∂μ) - (∫ ω, (f ω - a) ∂μ) * (∫ ω, (g ω - b) ∂μ) := by
    rw [← covariance_sub_const_left (integrable_of_abs_le_one' μ hfm
        fun ω => abs_le.2 ⟨by linarith [(hf ω).1], (hf ω).2⟩) a,
      ← covariance_sub_const_right (integrable_of_abs_le_one' μ hgm
        fun ω => abs_le.2 ⟨by linarith [(hg ω).1], (hg ω).2⟩) b,
      covariance_eq_sub (memLp_of_abs_le_one' μ hFm hF) (memLp_of_abs_le_one' μ hGm hG)]
    rfl
  have h3 : ∫ ω, (f ω - a) * (g ω - b) ∂μ =
      (∫ ω in A, (f ω - a) * (g ω - b) ∂μ) + ∫ ω in Aᶜ, (f ω - a) * (g ω - b) ∂μ :=
    (integral_add_compl hA (integrable_of_abs_le_one' μ hFGm hFG)).symm
  -- the centred means vanish on `A`
  have hFA : ∫ ω in A, (f ω - a) ∂μ = 0 := by
    have hc : ∫ ω, (f ω - a) ∂μ[|A] = 0 := by
      rw [integral_sub (integrable_of_abs_le_one' _ hfm
        fun ω => abs_le.2 ⟨by linarith [(hf ω).1], (hf ω).2⟩) (integrable_const a), ha,
        integral_const, probReal_univ, one_smul, sub_self]
    rw [integral_cond_eq'] at hc
    rcases mul_eq_zero.1 hc with h | h
    · exact absurd h (inv_ne_zero hA0.ne')
    · exact h
  have hGA : ∫ ω in A, (g ω - b) ∂μ = 0 := by
    have hc : ∫ ω, (g ω - b) ∂μ[|A] = 0 := by
      rw [integral_sub (integrable_of_abs_le_one' _ hgm
        fun ω => abs_le.2 ⟨by linarith [(hg ω).1], (hg ω).2⟩) (integrable_const b), hb,
        integral_const, probReal_univ, one_smul, sub_self]
    rw [integral_cond_eq'] at hc
    rcases mul_eq_zero.1 hc with h | h
    · exact absurd h (inv_ne_zero hA0.ne')
    · exact h
  have h4 : ∫ ω, (f ω - a) ∂μ = ∫ ω in Aᶜ, (f ω - a) ∂μ := by
    rw [← integral_add_compl hA (integrable_of_abs_le_one' μ hFm hF), hFA, zero_add]
  have h5 : ∫ ω, (g ω - b) ∂μ = ∫ ω in Aᶜ, (g ω - b) ∂μ := by
    rw [← integral_add_compl hA (integrable_of_abs_le_one' μ hGm hG), hGA, zero_add]
  have hγ := abs_setIntegral_le_measureReal μ Aᶜ hFG
  have hδf := abs_setIntegral_le_measureReal μ Aᶜ hF
  have hδg := abs_setIntegral_le_measureReal μ Aᶜ hG
  rw [h1, h2, h3, h4, h5]
  set m := μ.real A
  set t := μ.real Aᶜ
  set IA := ∫ ω in A, (f ω - a) * (g ω - b) ∂μ
  set γ := ∫ ω in Aᶜ, (f ω - a) * (g ω - b) ∂μ
  set δf := ∫ ω in Aᶜ, (f ω - a) ∂μ
  set δg := ∫ ω in Aᶜ, (g ω - b) ∂μ
  have ht0 : 0 ≤ t := measureReal_nonneg
  have hal : m * (m⁻¹ * IA) - (IA + γ - δf * δg) = δf * δg - γ := by
    rw [← mul_assoc, mul_inv_cancel₀ hA0.ne', one_mul]
    ring
  rw [hal]
  have hp : |δf * δg| ≤ t * t := by
    rw [abs_mul]
    exact mul_le_mul hδf hδg (abs_nonneg _) ht0
  rw [abs_le] at hp hγ ⊢
  constructor <;> nlinarith [hp.1, hp.2, hγ.1, hγ.2]

theorem bern_filter_ineq (τ a β : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ τ) :
    ((1 - τ) * a + β) * (1 - ((1 - τ) * a + β)) ≤ (1 - τ) * (a * (1 - a)) + τ := by
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hβ1) (sub_nonneg.2 ha1))
      (by linarith : (0 : ℝ) ≤ 1 + a),
    mul_nonneg (mul_nonneg ha0 hβ0) (by linarith : (0 : ℝ) ≤ 2 - a),
    sq_nonneg (β - τ * a)]

end FilterBound

theorem thm3_2_filter_bound_proved {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : Set Ω) (hA : MeasurableSet A) (X : Fin L → Ω → ℝ)
    (hXm : ∀ i, Measurable (X i)) (hX : ∀ i ω, 0 ≤ X i ω ∧ X i ω ≤ 1)
    (τ : ℝ) (hτ : μ.real Aᶜ = τ) (hτ1 : τ < 1) (S : Matrix (Fin L) (Fin L) ℝ)
    (hS : InFdnn (bernCap fun i => ∫ ω, X i ω ∂μ) S)
    (hSoff : ∀ i j, i ≠ j → S i j = covariance (X i) (X j) μ) :
    ((1 - τ)⁻¹ • S).PosSemidef ∧ (∀ i j, 0 ≤ ((1 - τ)⁻¹ • S) i j) ∧
      (∀ i, ((1 - τ)⁻¹ • S) i i ≤
        (∫ ω, X i ω ∂μ[|A]) * (1 - ∫ ω, X i ω ∂μ[|A]) + τ / (1 - τ)) ∧
      ∀ i j, i ≠ j →
        |covariance (X i) (X j) μ[|A] - ((1 - τ)⁻¹ • S) i j| ≤ τ * (1 + τ) / (1 - τ) := by
  have hm : μ.real A = 1 - τ := by rw [← hτ, probReal_compl_eq_one_sub hA]; ring
  have hm0 : 0 < 1 - τ := by linarith
  have hne : (1 - τ) ≠ 0 := hm0.ne'
  have hinv0 : 0 ≤ (1 - τ)⁻¹ := inv_nonneg.2 hm0.le
  have hμA : μ A ≠ 0 := by
    intro h
    have : μ.real A = 0 := by simp [Measure.real, h]
    linarith
  have : IsProbabilityMeasure μ[|A] := cond_isProbabilityMeasure hμA
  refine ⟨hS.1.1.smul hinv0, fun i j => ?_, fun i => ?_, fun i j hij => ?_⟩
  · rw [Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg hinv0 (hS.1.2 i j)
  · -- diagonal bound
    have hb' : ∀ ω, |X i ω| ≤ 1 := fun ω =>
      abs_le.2 ⟨by linarith [(hX i ω).1], (hX i ω).2⟩
    have hint : Integrable (X i) μ := integrable_of_abs_le_one' μ (hXm i) hb'
    obtain ⟨a, ha⟩ : ∃ a, ∫ ω, X i ω ∂μ[|A] = a := ⟨_, rfl⟩
    have ha01 := cond_mean_mem μ A (hXm i) (hX i)
    rw [ha] at ha01
    rw [ha]
    have hα : ∫ ω in A, X i ω ∂μ = (1 - τ) * a := by
      rw [← ha, integral_cond_eq', hm, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    have hβ0 : 0 ≤ ∫ ω in Aᶜ, X i ω ∂μ := setIntegral_nonneg hA.compl fun ω _ => (hX i ω).1
    have hβ1 : ∫ ω in Aᶜ, X i ω ∂μ ≤ τ := by
      have := abs_setIntegral_le_measureReal μ Aᶜ hb'
      rw [hτ] at this
      exact (le_abs_self _).trans this
    have hp : ∫ ω, X i ω ∂μ = (1 - τ) * a + ∫ ω in Aᶜ, X i ω ∂μ := by
      rw [← integral_add_compl hA hint, hα]
    have hSii : S i i ≤ (∫ ω, X i ω ∂μ) * (1 - ∫ ω, X i ω ∂μ) := hS.2 i
    rw [hp] at hSii
    have key := bern_filter_ineq τ a _ ha01.1 ha01.2 hβ0 hβ1
    rw [Matrix.smul_apply, smul_eq_mul]
    calc (1 - τ)⁻¹ * S i i ≤ (1 - τ)⁻¹ * ((1 - τ) * (a * (1 - a)) + τ) :=
          mul_le_mul_of_nonneg_left (hSii.trans key) hinv0
      _ = a * (1 - a) + τ / (1 - τ) := by
          rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hne, one_mul, div_eq_inv_mul]
  · -- off-diagonal bound
    rw [Matrix.smul_apply, smul_eq_mul, hSoff i j hij]
    have hb := cov_cond_bound μ A hA (by rw [hm]; exact hm0) (X i) (X j) (hXm i) (hXm j)
      (hX i) (hX j)
    rw [hm, hτ] at hb
    have heq : covariance (X i) (X j) μ[|A] - (1 - τ)⁻¹ * covariance (X i) (X j) μ =
        (1 - τ)⁻¹ * ((1 - τ) * covariance (X i) (X j) μ[|A] - covariance (X i) (X j) μ) := by
      rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    rw [heq, abs_mul, abs_of_nonneg hinv0, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hb hinv0

end RnaCone
