-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RnaCone.Proofs.SurvivorLaw
public import RnaCone.Proofs.BlockMoments
public import RnaCone.Proofs.PanelDesign
public import RnaCone.Proofs.FiniteCases
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Theorem 3.12: the sparse regime

The thinned rate of a site with the rate `c μ` is `μ` times a function that is differentiable at `0`. So the exact formulas for the
variance and the third cumulant of three blocks are `μ³` times functions that are differentiable at `0`. Their values at `0` are the
leading terms of the paper, and differentiability gives the factor `1 + O(μ)`.
-/

@[expose] public section

namespace RnaCone

open Filter Topology Asymptotics

variable {L : ℕ}

/-! ## Averages that agree -/

section Congr

variable {u t : (Fin L → Bool) → ℝ} (h : ∀ f, condE u Finset.univ f = condE t Finset.univ f)
include h

lemma condVar_congr (f : (Fin L → Bool) → ℝ) : condVar u Finset.univ f = condVar t Finset.univ f := by
  simp only [condVar, h]

lemma blockStat_congr (wt : Fin L → ℝ) (X : Finset (Fin L)) : blockStat u wt X = blockStat t wt X := by
  funext x
  simp only [blockStat, h]

lemma condCum3_congr : condCum3 u Finset.univ = condCum3 t Finset.univ := by
  funext i j k
  simp only [condCum3, h]

end Congr

/-! ## The rates divided by `μ` -/

/-- The thinned rate of a site with the rate `c μ`, divided by `μ`. -/
noncomputable def slope (q c μ : ℝ) : ℝ := q * c / (1 - (1 - q) * (c * μ))

lemma thinRate_eq_slope (q c μ : ℝ) : thinRate q (c * μ) = μ * slope q c μ := by
  unfold thinRate slope
  ring

lemma slope_zero (q c : ℝ) : slope q c 0 = q * c := by simp [slope]

lemma differentiableAt_slope (q c : ℝ) : DifferentiableAt ℝ (slope q c) 0 := by
  unfold slope
  exact DifferentiableAt.div (by fun_prop) (by fun_prop) (by simp)

/-- The contrast of a block, divided by `μ`. -/
noncomputable def contrastSlope (q : ℝ) (s c₁ c₂ : Fin L → ℝ) (X : Finset (Fin L)) (μ : ℝ) : ℝ :=
  ∑ i ∈ X, s i * (slope q (c₁ i) μ - slope q (c₂ i) μ)

/-- The second moment of a block, divided by `μ`. -/
noncomputable def secondSlope (q e : ℝ) (s c c₁ c₂ : Fin L → ℝ) (X : Finset (Fin L)) (μ : ℝ) : ℝ :=
  ∑ i ∈ X, slope q (c i) μ * (1 - μ * slope q (c i) μ) + μ * (e * contrastSlope q s c₁ c₂ X μ) ^ 2

lemma blockContrast_eq (q : ℝ) (s c₁ c₂ : Fin L → ℝ) (X : Finset (Fin L)) (μ : ℝ) :
    blockContrast s (fun i => thinRate q (c₁ i * μ)) (fun i => thinRate q (c₂ i * μ)) X = μ * contrastSlope q s c₁ c₂ X μ := by
  rw [blockContrast, contrastSlope, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [thinRate_eq_slope, thinRate_eq_slope]; ring

lemma blockSecond_eq (q e : ℝ) (s c c₁ c₂ : Fin L → ℝ) (X : Finset (Fin L)) (μ : ℝ) :
    blockSecond s (fun i => thinRate q (c i * μ)) (fun i => thinRate q (c₁ i * μ)) (fun i => thinRate q (c₂ i * μ)) e X =
      μ * secondSlope q e s c c₁ c₂ X μ := by
  rw [blockSecond, blockContrast_eq, secondSlope, mul_add, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by rw [thinRate_eq_slope]; ring
  · ring

lemma differentiableAt_contrastSlope (q : ℝ) (s c₁ c₂ : Fin L → ℝ) (X : Finset (Fin L)) :
    DifferentiableAt ℝ (contrastSlope q s c₁ c₂ X) 0 := by
  unfold contrastSlope
  exact DifferentiableAt.fun_sum fun i _ =>
    ((differentiableAt_slope q (c₁ i)).sub (differentiableAt_slope q (c₂ i))).const_mul (s i)

lemma differentiableAt_secondSlope (q e : ℝ) (s c c₁ c₂ : Fin L → ℝ) (X : Finset (Fin L)) :
    DifferentiableAt ℝ (secondSlope q e s c c₁ c₂ X) 0 := by
  unfold secondSlope
  refine DifferentiableAt.add (DifferentiableAt.fun_sum fun i _ => ?_)
    (differentiableAt_id.mul (((differentiableAt_contrastSlope q s c₁ c₂ X).const_mul e).pow 2))
  exact (differentiableAt_slope q (c i)).mul ((differentiableAt_const 1).sub (differentiableAt_id.mul (differentiableAt_slope q (c i))))

lemma secondSlope_zero (q e : ℝ) (s c c₁ c₂ : Fin L → ℝ) (X : Finset (Fin L)) :
    secondSlope q e s c c₁ c₂ X 0 = q * ∑ i ∈ X, c i := by
  simp [secondSlope, slope_zero, Finset.mul_sum]

/-! ## Variance and cumulant divided by `μ³` -/

/-- The third cumulant of three blocks, divided by `μ³`. -/
noncomputable def cumulantSlope (w q : ℝ) (s c₁ c₂ : Fin L → ℝ) (A B C : Finset (Fin L)) (μ : ℝ) : ℝ :=
  w * (1 - w) * (1 - 2 * w) * (contrastSlope q s c₁ c₂ A μ * contrastSlope q s c₁ c₂ B μ * contrastSlope q s c₁ c₂ C μ)

/-- The variance of `u_A u_B u_C`, divided by `μ³`. -/
noncomputable def varianceSlope (w q : ℝ) (s c₁ c₂ : Fin L → ℝ) (A B C : Finset (Fin L)) (μ : ℝ) : ℝ :=
  w * (secondSlope q (1 - w) s c₁ c₁ c₂ A μ * secondSlope q (1 - w) s c₁ c₁ c₂ B μ * secondSlope q (1 - w) s c₁ c₁ c₂ C μ) +
    (1 - w) * (secondSlope q (-w) s c₂ c₁ c₂ A μ * secondSlope q (-w) s c₂ c₁ c₂ B μ * secondSlope q (-w) s c₂ c₁ c₂ C μ) -
    μ ^ 3 * cumulantSlope w q s c₁ c₂ A B C μ ^ 2

lemma differentiableAt_cumulantSlope (w q : ℝ) (s c₁ c₂ : Fin L → ℝ) (A B C : Finset (Fin L)) :
    DifferentiableAt ℝ (cumulantSlope w q s c₁ c₂ A B C) 0 := by
  unfold cumulantSlope
  exact (((differentiableAt_contrastSlope q s c₁ c₂ A).mul (differentiableAt_contrastSlope q s c₁ c₂ B)).mul
    (differentiableAt_contrastSlope q s c₁ c₂ C)).const_mul _

lemma differentiableAt_varianceSlope (w q : ℝ) (s c₁ c₂ : Fin L → ℝ) (A B C : Finset (Fin L)) :
    DifferentiableAt ℝ (varianceSlope w q s c₁ c₂ A B C) 0 := by
  have d (e : ℝ) (c : Fin L → ℝ) (X : Finset (Fin L)) := differentiableAt_secondSlope q e s c c₁ c₂ X
  unfold varianceSlope
  exact (((((d _ _ A).mul (d _ _ B)).mul (d _ _ C)).const_mul w).add
    ((((d _ _ A).mul (d _ _ B)).mul (d _ _ C)).const_mul (1 - w))).sub
    ((differentiableAt_id.pow 3).mul ((differentiableAt_cumulantSlope w q s c₁ c₂ A B C).pow 2))

section Switch

variable {w δ q : ℝ} {s : Fin L → ℝ} {R A B C : Finset (Fin L)}

lemma sum_coefOne {X : Finset (Fin L)} (hX : X ⊆ R) : ∑ i ∈ X, coefOne w δ s R i = ∑ i ∈ X, (1 + s i * (1 - w) * δ) :=
  Finset.sum_congr rfl fun i hi => by rw [coefOne, ite_eq_left (hX hi)]

lemma sum_coefTwo {X : Finset (Fin L)} (hX : X ⊆ R) : ∑ i ∈ X, coefTwo w δ s R i = ∑ i ∈ X, (1 - s i * w * δ) :=
  Finset.sum_congr rfl fun i hi => by rw [coefTwo, ite_eq_left (hX hi)]

lemma contrastSlope_zero (hs : ∀ i, s i ^ 2 = 1) {X : Finset (Fin L)} (hX : X ⊆ R) :
    contrastSlope q s (coefOne w δ s R) (coefTwo w δ s R) X 0 = X.card * (q * δ) := by
  rw [contrastSlope, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [slope_zero, slope_zero, coefOne, coefTwo, ite_eq_left (hX hi), ite_eq_left (hX hi)]
  linear_combination (q * δ) * hs i

lemma cumulantSlope_zero (hs : ∀ i, s i ^ 2 = 1) (hA : A ⊆ R) (hB : B ⊆ R) (hC : C ⊆ R) :
    cumulantSlope w q s (coefOne w δ s R) (coefTwo w δ s R) A B C 0 =
      (1 - 2 * w) * (w * (1 - w)) * (A.card * B.card * C.card) * (q * δ) ^ 3 := by
  rw [cumulantSlope, contrastSlope_zero hs hA, contrastSlope_zero hs hB, contrastSlope_zero hs hC]
  ring

lemma varianceSlope_zero (hA : A ⊆ R) (hB : B ⊆ R) (hC : C ⊆ R) (nA : A.Nonempty) (nB : B.Nonempty) (nC : C.Nonempty) :
    varianceSlope w q s (coefOne w δ s R) (coefTwo w δ s R) A B C 0 =
      A.card * B.card * C.card * cThree w δ s A B C * q ^ 3 := by
  have ha : (A.card : ℝ) ≠ 0 := by exact_mod_cast nA.card_pos.ne'
  have hb : (B.card : ℝ) ≠ 0 := by exact_mod_cast nB.card_pos.ne'
  have hc : (C.card : ℝ) ≠ 0 := by exact_mod_cast nC.card_pos.ne'
  rw [cThree, mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero ha hb) hc)]
  simp only [varianceSlope, secondSlope_zero, sum_coefOne hA, sum_coefOne hB, sum_coefOne hC, sum_coefTwo hA, sum_coefTwo hB,
    sum_coefTwo hC]
  ring

/-- For small `μ` the exact variance and cumulant of the surviving reads are `μ³` times the two slopes. -/
lemma eventually_exact (hs : ∀ i, s i ^ 2 = 1) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (v : ℝ → ℝ)
    (hv : ∀ᶠ μ in 𝓝[>] 0, (0 < v μ ∧ v μ < 1) ∧ survFraction (v μ) q (rateOne w δ s R μ) (rateTwo w δ s R μ) = w) :
    ∀ᶠ μ in 𝓝[>] (0 : ℝ),
      condVar (switchMass (v μ) q (rateOne w δ s R μ) (rateTwo w δ s R μ)) Finset.univ
          (fun x => blockStat (switchMass (v μ) q (rateOne w δ s R μ) (rateTwo w δ s R μ)) s A x *
            blockStat (switchMass (v μ) q (rateOne w δ s R μ) (rateTwo w δ s R μ)) s B x *
            blockStat (switchMass (v μ) q (rateOne w δ s R μ) (rateTwo w δ s R μ)) s C x) =
        μ ^ 3 * varianceSlope w q s (coefOne w δ s R) (coefTwo w δ s R) A B C μ ∧
      pooled3 A B C s (condCum3 (switchMass (v μ) q (rateOne w δ s R μ) (rateTwo w δ s R μ)) Finset.univ) =
        μ ^ 3 * cumulantSlope w q s (coefOne w δ s R) (coefTwo w δ s R) A B C μ := by
  filter_upwards [hv, eventually_factor_pos q (coefOne w δ s R), eventually_factor_pos q (coefTwo w δ s R)] with μ hμ h1 h2
  obtain ⟨hv01, hfrac⟩ := hμ
  rw [rateOne_eq, rateTwo_eq] at hfrac ⊢
  have hlaw := survivor_law (v μ) q _ _ (fun i => (h1 i).ne') (fun i => (h2 i).ne') (massOf_switchMass_pos hv01 h1 h2).ne'
  rw [hfrac] at hlaw
  constructor
  · rw [condVar_congr hlaw, blockStat_congr hlaw, blockStat_congr hlaw, blockStat_congr hlaw,
      var_three_blocks w _ _ s hs hAB hAC hBC]
    simp only [blockSecond_eq, blockContrast_eq, varianceSlope, cumulantSlope]
    ring
  · rw [condCum3_congr hlaw, pooled_three_blocks w _ _ s hAB hAC hBC]
    simp only [blockContrast_eq, cumulantSlope]
    ring

end Switch

/-! ## The theorems -/

/-- A quotient `f(μ) / f(0)` with `f` differentiable at `0`. -/
lemma isBigO_quotient {f F : ℝ → ℝ} (hf : DifferentiableAt ℝ f 0) (h0 : f 0 ≠ 0) (h : ∀ᶠ μ in 𝓝[>] 0, F μ = f μ / f 0) :
    (fun μ => F μ - 1) =O[𝓝[>] 0] fun μ => μ := by
  refine isBigO_of_differentiableAt (hf.div_const (f 0)) (h.mono fun μ hμ => ?_)
  rw [hμ, div_self h0]

/-- The surrogate ratio is the leading signal over the square root of the leading variance per surviving read. -/
lemma snrSurrogate_eq_lead (w δ Lact : ℝ) {c q N₀ m μ : ℝ} (hc : 0 < c) (hq : 0 < q) (hN : 0 < N₀) (hm : 0 < m) (hμ : 0 < μ) :
    snrSurrogate w δ c q N₀ m Lact μ =
      |1 - 2 * w| * (w * (1 - w)) * m * (q * δ * μ) ^ 3 / √(m * c * q ^ 3 * μ ^ 3 / survReads N₀ q Lact μ) := by
  have hÑ : 0 < survReads N₀ q Lact μ := mul_pos hN (Real.exp_pos _)
  unfold snrSurrogate
  generalize survReads N₀ q Lact μ = n at *
  have hx := rpow_three_halves_sq (mul_pos hq hμ)
  have hx0 : 0 < (q * μ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (mul_pos hq hμ) _
  generalize (q * μ) ^ (3 / 2 : ℝ) = x at *
  have h1 := Real.sq_sqrt hm.le
  have h2 := Real.sq_sqrt hc.le
  have h3 := Real.sq_sqrt hÑ.le
  have p1 := Real.sqrt_pos.mpr hm
  have p2 := Real.sqrt_pos.mpr hc
  have p3 := Real.sqrt_pos.mpr hÑ
  have hroot : √(m * c * q ^ 3 * μ ^ 3 / n) = √m * √c * x / √n := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ √m * √c * x / √n)]
    congr 1
    rw [div_pow, mul_pow, mul_pow, h1, h2, h3, hx]
    ring
  have hsig : (q * δ * μ) ^ 3 = δ ^ 3 * x ^ 2 := by rw [hx]; ring
  rw [hroot, hsig]
  nth_rewrite 2 [← h1]
  field_simp

section Final

variable (w δ q : ℝ) (s : Fin L → ℝ) (R A B C : Finset (Fin L)) (v : ℝ → ℝ)

lemma sign_sq (hs : ∀ i, s i = 1 ∨ s i = -1) (i : Fin L) : s i ^ 2 = 1 := by
  rcases hs i with h | h <;> rw [h] <;> norm_num

lemma lead_pos (hw : 0 < w ∧ w < 1) (hq : 0 < q ∧ q < 1) (hδ : 0 < δ ∧ δ < 1 / w ∧ δ < 1 / (1 - w))
    (hs : ∀ i, s i = 1 ∨ s i = -1) (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) :
    0 < (A.card * B.card * C.card * cThree w δ s A B C * q ^ 3 : ℝ) := by
  have h1 := thm3_12_c3_pos_proved w δ hw hδ.1 hδ.2.1 hδ.2.2 s hs A B C hA hB hC
  have h2 : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have h3 : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  have h4 : (0 : ℝ) < C.card := by exact_mod_cast hC.card_pos
  have h5 := hq.1
  positivity

theorem thm3_12_variance_proved (hw : 0 < w ∧ w < 1) (hq : 0 < q ∧ q < 1) (hδ : 0 < δ ∧ δ < 1 / w ∧ δ < 1 / (1 - w))
    (hs : ∀ i, s i = 1 ∨ s i = -1) (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) (hAR : A ⊆ R) (hBR : B ⊆ R)
    (hCR : C ⊆ R) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hv : ∀ᶠ μ in 𝓝[>] 0, (0 < v μ ∧ v μ < 1) ∧ survFraction (v μ) q (rateOne w δ s R μ) (rateTwo w δ s R μ) = w) :
    (fun μ =>
      let u := switchMass (v μ) q (rateOne w δ s R μ) (rateTwo w δ s R μ)
      condVar u Finset.univ (fun x => blockStat u s A x * blockStat u s B x * blockStat u s C x) /
        (A.card * B.card * C.card * cThree w δ s A B C * q ^ 3 * μ ^ 3) - 1) =O[𝓝[>] 0] fun μ => μ := by
  have h0 := varianceSlope_zero (w := w) (δ := δ) (q := q) (s := s) hAR hBR hCR hA hB hC
  have hlead := lead_pos w δ q s A B C hw hq hδ hs hA hB hC
  refine isBigO_quotient (differentiableAt_varianceSlope w q s (coefOne w δ s R) (coefTwo w δ s R) A B C)
    (by rw [h0]; exact hlead.ne') ?_
  filter_upwards [eventually_exact (sign_sq s hs) hAB hAC hBC v hv, self_mem_nhdsWithin] with μ hex hμ
  have hμ3 : μ ^ 3 ≠ 0 := pow_ne_zero 3 (ne_of_gt hμ)
  rw [hex.1, h0, mul_comm (μ ^ 3), mul_div_mul_right _ _ hμ3]

theorem thm3_12_snr_proved (hw : 0 < w ∧ w < 1) (hw2 : w ≠ 1 / 2) (hq : 0 < q ∧ q < 1)
    (hδ : 0 < δ ∧ δ < 1 / w ∧ δ < 1 / (1 - w)) (hs : ∀ i, s i = 1 ∨ s i = -1) (hA : A.Nonempty) (hB : B.Nonempty)
    (hC : C.Nonempty) (hAR : A ⊆ R) (hBR : B ⊆ R) (hCR : C ⊆ R) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (N₀ : ℝ) (hN : 0 < N₀)
    (hv : ∀ᶠ μ in 𝓝[>] 0, (0 < v μ ∧ v μ < 1) ∧ survFraction (v μ) q (rateOne w δ s R μ) (rateTwo w δ s R μ) = w) :
    ((fun μ =>
      let u := switchMass (v μ) q (rateOne w δ s R μ) (rateTwo w δ s R μ)
      |pooled3 A B C s (condCum3 u Finset.univ)| /
        (|1 - 2 * w| * (w * (1 - w)) * (A.card * B.card * C.card) * (q * δ * μ) ^ 3) - 1) =O[𝓝[>] 0] fun μ => μ) ∧
    (fun μ =>
      let u := switchMass (v μ) q (rateOne w δ s R μ) (rateTwo w δ s R μ)
      |pooled3 A B C s (condCum3 u Finset.univ)| /
          √(condVar u Finset.univ (fun x => blockStat u s A x * blockStat u s B x * blockStat u s C x) /
            survReads N₀ q R.card μ) /
        snrSurrogate w δ (cThree w δ s A B C) q N₀ (A.card * B.card * C.card) R.card μ - 1) =O[𝓝[>] 0] fun μ => μ := by
  have hsq := sign_sq s hs
  have hm : (0 : ℝ) < A.card * B.card * C.card := by
    have h2 : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
    have h3 : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
    have h4 : (0 : ℝ) < C.card := by exact_mod_cast hC.card_pos
    positivity
  have hw1 : 0 < w * (1 - w) := mul_pos hw.1 (by linarith [hw.2])
  have h2w : 1 - 2 * w ≠ 0 := fun h => hw2 (by linarith)
  have hqδ : 0 < q * δ := mul_pos hq.1 hδ.1
  have hc3 := thm3_12_c3_pos_proved w δ hw hδ.1 hδ.2.1 hδ.2.2 s hs A B C hA hB hC
  -- the two slopes and their values at `0`
  obtain ⟨K, hK⟩ : ∃ K, K = cumulantSlope w q s (coefOne w δ s R) (coefTwo w δ s R) A B C := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = varianceSlope w q s (coefOne w δ s R) (coefTwo w δ s R) A B C := ⟨_, rfl⟩
  have dK : DifferentiableAt ℝ K 0 := hK ▸ differentiableAt_cumulantSlope w q s _ _ A B C
  have dG : DifferentiableAt ℝ G 0 := hG ▸ differentiableAt_varianceSlope w q s _ _ A B C
  have K0 : K 0 = (1 - 2 * w) * (w * (1 - w)) * (A.card * B.card * C.card) * (q * δ) ^ 3 := by
    rw [hK, cumulantSlope_zero hsq hAR hBR hCR]
  have G0 : G 0 = A.card * B.card * C.card * cThree w δ s A B C * q ^ 3 := by rw [hG, varianceSlope_zero hAR hBR hCR hA hB hC]
  have K0' : K 0 ≠ 0 := by
    rw [K0]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2w hw1.ne') hm.ne') (pow_ne_zero 3 hqδ.ne')
  have G0' : 0 < G 0 := by rw [G0]; exact lead_pos w δ q s A B C hw hq hδ hs hA hB hC
  have absK0 : |K 0| = |1 - 2 * w| * (w * (1 - w)) * (A.card * B.card * C.card) * (q * δ) ^ 3 := by
    rw [K0, abs_mul, abs_mul, abs_mul, abs_of_pos hw1, abs_of_pos hm, abs_of_pos (pow_pos hqδ 3)]
  have hex := eventually_exact hsq hAB hAC hBC v hv
  rw [← hK, ← hG] at hex
  -- for small `μ` both quotients are positive
  have posK : ∀ᶠ μ in 𝓝[>] (0 : ℝ), 0 < K μ / K 0 := by
    have h : Tendsto (fun μ => K μ / K 0) (𝓝[>] 0) (𝓝 (K 0 / K 0)) :=
      (dK.continuousAt.tendsto.div_const _).mono_left nhdsWithin_le_nhds
    exact h.eventually_const_lt (by rw [div_self K0']; exact one_pos)
  have posG : ∀ᶠ μ in 𝓝[>] (0 : ℝ), 0 < G μ / G 0 := by
    have h : Tendsto (fun μ => G μ / G 0) (𝓝[>] 0) (𝓝 (G 0 / G 0)) :=
      (dG.continuousAt.tendsto.div_const _).mono_left nhdsWithin_le_nhds
    exact h.eventually_const_lt (by rw [div_self G0'.ne']; exact one_pos)
  -- the signal
  have hsignal : ∀ᶠ μ in 𝓝[>] (0 : ℝ),
      |pooled3 A B C s (condCum3 (switchMass (v μ) q (rateOne w δ s R μ) (rateTwo w δ s R μ)) Finset.univ)| =
        K μ / K 0 * (|1 - 2 * w| * (w * (1 - w)) * (A.card * B.card * C.card) * (q * δ * μ) ^ 3) := by
    filter_upwards [hex, posK, self_mem_nhdsWithin] with μ h1 h2 hμ
    have hμ' : 0 < μ := hμ
    have h3 : |K μ| = K μ / K 0 * |K 0| := by
      rw [← abs_of_pos h2, abs_div, div_mul_cancel₀ _ (abs_ne_zero.mpr K0')]
    rw [h1.2, abs_mul, abs_of_pos (pow_pos hμ' 3), h3, absK0]
    ring
  constructor
  · refine isBigO_quotient dK K0' ?_
    filter_upwards [hsignal, self_mem_nhdsWithin] with μ h1 hμ
    have hμ' : 0 < μ := hμ
    have hne : |1 - 2 * w| * (w * (1 - w)) * (A.card * B.card * C.card) * (q * δ * μ) ^ 3 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (abs_ne_zero.mpr h2w) hw1.ne') hm.ne') (pow_ne_zero 3 (mul_pos hqδ hμ').ne')
    beta_reduce
    rw [h1, mul_div_cancel_right₀ _ hne]
  · have hd : DifferentiableAt ℝ (fun μ => K μ / K 0 / √(G μ / G 0)) 0 := by
      have h1 : G 0 / G 0 ≠ 0 := by rw [div_self G0'.ne']; exact one_ne_zero
      refine (dK.div_const _).div ((dG.div_const _).sqrt h1) ?_
      rw [div_self G0'.ne', Real.sqrt_one]
      exact one_ne_zero
    refine isBigO_of_differentiableAt hd ?_
    filter_upwards [hsignal, hex, posG, self_mem_nhdsWithin] with μ h1 h2 h3 hμ
    have hμ' : 0 < μ := hμ
    have hÑ : 0 < survReads N₀ q R.card μ := mul_pos hN (Real.exp_pos _)
    have hne : |1 - 2 * w| * (w * (1 - w)) * (A.card * B.card * C.card) * (q * δ * μ) ^ 3 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (abs_ne_zero.mpr h2w) hw1.ne') hm.ne') (pow_ne_zero 3 (mul_pos hqδ hμ').ne')
    have hV : 0 < A.card * B.card * C.card * cThree w δ s A B C * q ^ 3 * μ ^ 3 / survReads N₀ q R.card μ := by
      rw [← G0]
      positivity
    have hvar : μ ^ 3 * G μ / survReads N₀ q R.card μ = G μ / G 0 *
        (A.card * B.card * C.card * cThree w δ s A B C * q ^ 3 * μ ^ 3 / survReads N₀ q R.card μ) := by
      rw [← G0]
      field_simp
    have hV' := (Real.sqrt_pos.mpr hV).ne'
    have hG' := (Real.sqrt_pos.mpr h3).ne'
    dsimp only
    rw [h1, h2.1, hvar, Real.sqrt_mul h3.le, snrSurrogate_eq_lead w δ R.card hc3 hq.1 hN hm hμ', div_self K0', div_self G0'.ne',
      Real.sqrt_one, div_one]
    congr 1
    generalize |1 - 2 * w| * (w * (1 - w)) * (A.card * B.card * C.card) * (q * δ * μ) ^ 3 = S at *
    generalize √(A.card * B.card * C.card * cThree w δ s A B C * q ^ 3 * μ ^ 3 / survReads N₀ q R.card μ) = r at *
    field_simp

end Final

end RnaCone
