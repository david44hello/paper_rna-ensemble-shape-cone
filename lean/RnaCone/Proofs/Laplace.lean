-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RnaCone.Defs.Model
public import RnaCone.Defs.Program
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Algebra.Order.Round
public import Mathlib.Order.Filter.AtTopBot.Field

/-!
# Theorem 3.7: the Laplace-frailty survival obstruction (proofs)

Laplace transform of the dose law (strictly decreasing, continuous, bijective onto `(a, 1]`),
the frailty identity `M_S = 𝓛_ν(∑_{i ∈ S} k_i)` at `q = 1`, isoreactivity monotonicity, the
point-mass rigidity, the finite-RT-dropoff envelope and the grid-discretization bounds.
-/

public section

namespace RnaCone

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

variable {L : ℕ}

/-! ## Product-Bernoulli moments -/

/-- `∑_x (∏_{i ∈ S} φ(x_i)) ∏_l Bern(p_l)(x_l) = ∏_{i ∈ S} (φ(1) p_i + φ(0) (1 - p_i))`. -/
lemma sum_prod_mul_prodBern (p : Fin L → ℝ) (φ : Bool → ℝ) (S : Finset (Fin L)) :
    ∑ x : Fin L → Bool, (∏ i ∈ S, φ (x i)) * prodBern p x =
      ∏ i ∈ S, (φ true * p i + φ false * (1 - p i)) := by
  classical
  let G : Fin L → Bool → ℝ := fun i b =>
    (if i ∈ S then φ b else 1) * (if b then p i else 1 - p i)
  have key : ∀ x : Fin L → Bool, (∏ i ∈ S, φ (x i)) * prodBern p x = ∏ i, G i (x i) := by
    intro x
    simp only [G, Finset.prod_mul_distrib, Fintype.prod_ite_mem, prodBern]
  calc ∑ x : Fin L → Bool, (∏ i ∈ S, φ (x i)) * prodBern p x
      = ∑ x : Fin L → Bool, ∏ i, G i (x i) := Finset.sum_congr rfl fun x _ => key x
    _ = ∏ i, ∑ b, G i b := (Fintype.prod_sum G).symm
    _ = ∏ i, (if i ∈ S then (φ true * p i + φ false * (1 - p i)) else 1) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Fintype.sum_bool]
        simp only [G]
        by_cases hi : i ∈ S <;> simp [hi]
    _ = ∏ i ∈ S, (φ true * p i + φ false * (1 - p i)) := Fintype.prod_ite_mem _ _

lemma prodBern_mem (p : Fin L → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (x : Fin L → Bool) :
    0 ≤ prodBern p x ∧ prodBern p x ≤ 1 := by
  unfold prodBern
  have h : ∀ i, 0 ≤ (if x i then p i else 1 - p i) ∧ (if x i then p i else 1 - p i) ≤ 1 := by
    intro i
    have := hp i
    split_ifs <;> constructor <;> linarith [this.1, this.2]
  exact ⟨Finset.prod_nonneg fun i _ => (h i).1,
    Finset.prod_le_one₀ (fun i _ => (h i).1) fun i _ => (h i).2⟩

/-- Under a product-Bernoulli law, distinct sites are uncorrelated. -/
lemma condCov_prodBern (p : Fin L → ℝ) (i j : Fin L) (hij : i ≠ j) :
    condCov (prodBern p) Finset.univ i j = 0 := by
  have h0 : massOf (prodBern p) Finset.univ = 1 := by
    have := sum_prod_mul_prodBern p ind ∅
    simp only [Finset.prod_empty, one_mul] at this
    rw [massOf, this]
  have h1 : ∀ l, ∑ x : Fin L → Bool, ind (x l) * prodBern p x = p l := by
    intro l
    have := sum_prod_mul_prodBern p ind {l}
    simp only [Finset.prod_singleton] at this
    rw [this]
    simp [ind]
  have h2 : ∑ x : Fin L → Bool, ind (x i) * ind (x j) * prodBern p x = p i * p j := by
    have := sum_prod_mul_prodBern p ind {i, j}
    simp only [Finset.prod_pair hij] at this
    rw [this]
    simp [ind]
  unfold condCov condE
  rw [h0, h1, h1, h2]
  ring

/-! ## The weights at `q = 1` -/

lemma survWeight_one (k : Fin L → ℝ) (d : ℝ≥0) (x : Fin L → Bool) :
    survWeight k 1 d x = prodBern (fun i => adductProb k i d) x := by
  simp [survWeight, prodBern]

lemma adductProb_mem (k : Fin L → ℝ) (hk : ∀ i, 0 ≤ k i) (d : ℝ≥0) (i : Fin L) :
    0 ≤ adductProb k i d ∧ adductProb k i d ≤ 1 := by
  unfold adductProb
  have h1 : Real.exp (-(k i * d)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (hk i) d.coe_nonneg))
  have h2 := Real.exp_pos (-(k i * d))
  constructor <;> linarith

lemma sum_survWeight_one (k : Fin L → ℝ) (d : ℝ≥0) (S : Finset (Fin L)) :
    ∑ x : Fin L → Bool, (∏ i ∈ S, (1 - ind (x i))) * survWeight k 1 d x =
      Real.exp (-((∑ i ∈ S, k i) * d)) := by
  simp_rw [survWeight_one]
  rw [sum_prod_mul_prodBern _ (fun b => 1 - ind b) S]
  have e : -((∑ i ∈ S, k i) * (d : ℝ)) = ∑ i ∈ S, -(k i * d) := by
    rw [Finset.sum_mul, Finset.sum_neg_distrib]
  rw [e, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [ind, adductProb]

lemma survWeight_one_continuous (k : Fin L → ℝ) (x : Fin L → Bool) :
    Continuous fun d : ℝ≥0 => survWeight k 1 d x := by
  unfold survWeight adductProb
  refine continuous_finsetProd _ fun i _ => ?_
  by_cases h : x i = true <;> simp only [h, ↓reduceIte, Bool.false_eq_true] <;> fun_prop

lemma survWeight_one_integrable (ν : Measure ℝ≥0) [IsFiniteMeasure ν] (k : Fin L → ℝ)
    (hk : ∀ i, 0 ≤ k i) (x : Fin L → Bool) : Integrable (fun d => survWeight k 1 d x) ν := by
  refine Integrable.of_bound (survWeight_one_continuous k x).aestronglyMeasurable 1
    (ae_of_all _ fun d => ?_)
  rw [survWeight_one, Real.norm_eq_abs, abs_le]
  have := prodBern_mem _ (adductProb_mem k hk d) x
  constructor <;> linarith [this.1, this.2]

/-! ## Elementary facts on `e^{-s d}` and the Laplace transform -/

lemma exp_neg_mul_le_one {s : ℝ} (hs : 0 ≤ s) (d : ℝ≥0) : Real.exp (-(s * d)) ≤ 1 :=
  Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hs d.coe_nonneg))

lemma norm_exp_neg_mul_le_one {s : ℝ} (hs : 0 ≤ s) (d : ℝ≥0) : ‖Real.exp (-(s * d))‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact exp_neg_mul_le_one hs d

lemma integrable_exp_neg (ν : Measure ℝ≥0) [IsFiniteMeasure ν] {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun d : ℝ≥0 => Real.exp (-(s * d))) ν :=
  Integrable.of_bound
    (by fun_prop : Continuous fun d : ℝ≥0 => Real.exp (-(s * (d : ℝ)))).aestronglyMeasurable 1
    (ae_of_all _ fun d => norm_exp_neg_mul_le_one hs d)

lemma laplace_zero (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] : laplace ν 0 = 1 := by
  simp [laplace]

lemma laplace_pos (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] {s : ℝ} (hs : 0 ≤ s) :
    0 < laplace ν s := by
  unfold laplace
  rw [integral_pos_iff_support_of_nonneg (fun d => (Real.exp_pos _).le) (integrable_exp_neg ν hs)]
  have : Function.support (fun d : ℝ≥0 => Real.exp (-(s * d))) = Set.univ :=
    Set.eq_univ_of_forall fun d => (Real.exp_pos _).ne'
  rw [this, measure_univ]
  exact one_pos

/-- A strict integral comparison when the strict inequality holds off the zero dose. -/
lemma integral_lt_of_lt_off_zero (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (ha : ν {0} < 1)
    {f g : ℝ≥0 → ℝ} (hf : Integrable f ν) (hg : Integrable g ν) (hle : ∀ d, f d ≤ g d)
    (hlt : ∀ d, d ≠ 0 → f d < g d) : ∫ d, f d ∂ν < ∫ d, g d ∂ν := by
  rw [← sub_pos, ← integral_sub hg hf,
    integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun d => sub_nonneg.2 (hle d)) (hg.sub hf)]
  have hc : ν {0}ᶜ ≠ 0 := by
    intro h
    rw [prob_compl_eq_zero_iff (measurableSet_singleton 0)] at h
    rw [h] at ha
    exact lt_irrefl _ ha
  refine pos_iff_ne_zero.2 fun h => hc (measure_mono_null (fun d hd => ?_) h)
  exact (sub_pos.2 (hlt d hd)).ne'

lemma laplace_strictAntiOn (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (ha : ν {0} < 1) :
    StrictAntiOn (laplace ν) (Set.Ici 0) := by
  intro s hs t ht hst
  have hs' : 0 ≤ s := hs
  have ht' : 0 ≤ t := ht
  refine integral_lt_of_lt_off_zero ν ha (integrable_exp_neg ν ht') (integrable_exp_neg ν hs')
    (fun d => ?_) (fun d hd => ?_)
  · exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hst.le d.coe_nonneg))
  · have hd' : (0 : ℝ) < d := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hd)
    exact Real.exp_lt_exp.2 (neg_lt_neg (mul_lt_mul_of_pos_right hst hd'))

lemma laplace_continuousOn (ν : Measure ℝ≥0) [IsFiniteMeasure ν] :
    ContinuousOn (laplace ν) (Set.Ici 0) := by
  show ContinuousOn (fun s : ℝ => ∫ d, Real.exp (-(s * (d : ℝ))) ∂ν) (Set.Ici 0)
  refine continuousOn_of_dominated (bound := fun _ => 1) (fun s _ => ?_)
    (fun s hs => ae_of_all _ fun d => norm_exp_neg_mul_le_one hs d) (integrable_const 1)
    (ae_of_all _ fun d => ?_)
  · exact (by fun_prop : Continuous fun d : ℝ≥0 => Real.exp (-(s * (d : ℝ)))).aestronglyMeasurable
  · exact (by fun_prop : Continuous fun s : ℝ => Real.exp (-(s * (d : ℝ)))).continuousOn

lemma laplace_tendsto (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] :
    Tendsto (laplace ν) atTop (𝓝 (ν.real {0})) := by
  rw [← integral_indicator_one (measurableSet_singleton 0)]
  show Tendsto (fun s : ℝ => ∫ d, Real.exp (-(s * (d : ℝ))) ∂ν) atTop _
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_ (integrable_const 1)
    (ae_of_all _ fun d => ?_)
  · exact Eventually.of_forall fun s =>
      (by fun_prop : Continuous fun d : ℝ≥0 => Real.exp (-(s * (d : ℝ)))).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop 0] with s hs
    exact ae_of_all _ fun d => norm_exp_neg_mul_le_one hs d
  · by_cases hd : d = 0
    · subst hd
      simp
    · have hd' : (0 : ℝ) < d := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hd)
      have hind : Set.indicator ({0} : Set ℝ≥0) (1 : ℝ≥0 → ℝ) d = 0 := by
        simp [Set.indicator, hd]
      rw [hind]
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hd')

lemma laplace_gt (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (ha : ν {0} < 1) {s : ℝ}
    (hs : 0 ≤ s) : ν.real {0} < laplace ν s := by
  rw [← integral_indicator_one (measurableSet_singleton 0)]
  refine integral_lt_of_lt_off_zero ν ha
    ((integrable_const (1 : ℝ)).indicator (measurableSet_singleton 0)) (integrable_exp_neg ν hs)
    (fun d => ?_) (fun d hd => ?_)
  · by_cases hd : d = 0
    · subst hd
      simp
    · simp only [Set.indicator, Set.mem_singleton_iff, hd, ite_false]
      exact (Real.exp_pos _).le
  · simp only [Set.indicator, Set.mem_singleton_iff, hd, ite_false]
    exact Real.exp_pos _

/-! ## `M_S^chem` at `q = 1` -/

lemma survMass_dirac (k q : Fin L → ℝ) (d₀ : ℝ≥0) (x : Fin L → Bool) :
    survMass (Measure.dirac d₀) k q x = survWeight k q d₀ x := by
  unfold survMass
  exact integral_dirac _ _

lemma sum_mul_survMass_one (ν : Measure ℝ≥0) [IsFiniteMeasure ν] (k : Fin L → ℝ)
    (hk : ∀ i, 0 ≤ k i) (S : Finset (Fin L)) :
    ∑ x : Fin L → Bool, (∏ i ∈ S, (1 - ind (x i))) * survMass ν k 1 x =
      laplace ν (∑ i ∈ S, k i) := by
  have hint : ∀ x ∈ (Finset.univ : Finset (Fin L → Bool)),
      Integrable (fun d => (∏ i ∈ S, (1 - ind (x i))) * survWeight k 1 d x) ν :=
    fun x _ => (survWeight_one_integrable ν k hk x).const_mul _
  unfold survMass laplace
  calc ∑ x : Fin L → Bool, (∏ i ∈ S, (1 - ind (x i))) * ∫ d, survWeight k 1 d x ∂ν
      = ∑ x : Fin L → Bool, ∫ d, (∏ i ∈ S, (1 - ind (x i))) * survWeight k 1 d x ∂ν :=
        Finset.sum_congr rfl fun x _ => (integral_const_mul _ _).symm
    _ = ∫ d, ∑ x : Fin L → Bool, (∏ i ∈ S, (1 - ind (x i))) * survWeight k 1 d x ∂ν :=
        (integral_finsetSum _ hint).symm
    _ = ∫ d, Real.exp (-((∑ i ∈ S, k i) * d)) ∂ν := by
        congr 1
        funext d
        exact sum_survWeight_one k d S

lemma mChem_one_eq (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (k : Fin L → ℝ)
    (hk : ∀ i, 0 ≤ k i) (S : Finset (Fin L)) : mChem ν k 1 S = laplace ν (∑ i ∈ S, k i) := by
  have hden : massOf (survMass ν k 1) Finset.univ = 1 := by
    have := sum_mul_survMass_one ν k hk ∅
    simp only [Finset.prod_empty, one_mul, Finset.sum_empty] at this
    rw [massOf, this, laplace_zero]
  unfold mChem condE
  rw [hden, div_one, sum_mul_survMass_one ν k hk S]

lemma eq_dirac_of_ae_eq (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (d₀ : ℝ≥0)
    (hae : ∀ᵐ d ∂ν, d = d₀) : ν = Measure.dirac d₀ := by
  have h0 : ν {d₀}ᶜ = 0 := ae_iff.1 hae
  have h2 : ν {d₀} = 1 := (prob_compl_eq_zero_iff (measurableSet_singleton d₀)).1 h0
  have hr : ν.restrict {d₀} = ν := Measure.restrict_eq_self_of_ae_mem (s := {d₀}) hae
  calc ν = ν.restrict {d₀} := hr.symm
    _ = ν {d₀} • Measure.dirac d₀ := Measure.restrict_singleton _ _
    _ = Measure.dirac d₀ := by rw [h2, one_smul]

/-! ## Point-mass rigidity -/

lemma exp_neg_mul_anti {c : ℝ} (hc : 0 ≤ c) {d d' : ℝ≥0} (h : d ≤ d') :
    Real.exp (-(c * d')) ≤ Real.exp (-(c * d)) :=
  Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 h) hc))

lemma exp_neg_mul_inj {c : ℝ} (hc : 0 < c) {d d' : ℝ≥0}
    (h : Real.exp (-(c * d)) = Real.exp (-(c * d'))) : d = d' := by
  have h1 : c * (d : ℝ) = c * d' := by
    have := Real.exp_injective h
    linarith
  exact NNReal.coe_injective (mul_left_cancel₀ hc.ne' h1)

/-- Zero covariance of the two strictly decreasing functions `e^{-a D}`, `e^{-b D}` forces
`D = d₀` almost surely, where `e^{-a d₀} = E[e^{-a D}]`. -/
lemma ae_eq_of_cov_zero (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (d₀ : ℝ≥0) (hd₀ : Real.exp (-(a * d₀)) = laplace ν a)
    (heq : laplace ν (a + b) = laplace ν a * laplace ν b) : ∀ᵐ d ∂ν, d = d₀ := by
  obtain ⟨m, hm⟩ : ∃ m, m = laplace ν a := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = Real.exp (-(b * (d₀ : ℝ))) := ⟨_, rfl⟩
  have I_ab := integrable_exp_neg ν (add_nonneg ha.le hb.le)
  have I_a := integrable_exp_neg ν ha.le
  have I_b := integrable_exp_neg ν hb.le
  have hexp : (fun d : ℝ≥0 => (Real.exp (-(a * d)) - m) * (Real.exp (-(b * d)) - c)) =
      fun d : ℝ≥0 => Real.exp (-((a + b) * d)) - m * Real.exp (-(b * d)) -
        c * Real.exp (-(a * d)) + m * c := by
    funext d
    rw [show -((a + b) * (d : ℝ)) = -(a * d) + -(b * d) by ring, Real.exp_add]
    ring
  have hI : Integrable (fun d : ℝ≥0 => Real.exp (-((a + b) * d)) - m * Real.exp (-(b * d)) -
      c * Real.exp (-(a * d)) + m * c) ν :=
    ((I_ab.sub (I_b.const_mul m)).sub (I_a.const_mul c)).add (integrable_const (m * c))
  have J1 : Integrable (fun d : ℝ≥0 => m * Real.exp (-(b * d))) ν := I_b.const_mul m
  have J2 : Integrable (fun d : ℝ≥0 => c * Real.exp (-(a * d))) ν := I_a.const_mul c
  have J3 : Integrable (fun d : ℝ≥0 => Real.exp (-((a + b) * d)) - m * Real.exp (-(b * d))) ν :=
    I_ab.sub J1
  have J4 : Integrable (fun d : ℝ≥0 => Real.exp (-((a + b) * d)) - m * Real.exp (-(b * d)) -
      c * Real.exp (-(a * d))) ν := J3.sub J2
  have hint : ∫ d, (Real.exp (-(a * d)) - m) * (Real.exp (-(b * d)) - c) ∂ν = 0 := by
    rw [hexp, integral_add J4 (integrable_const (m * c)), integral_sub J3 J2,
      integral_sub I_ab J1, integral_const_mul, integral_const_mul, integral_const]
    have e1 : ∫ d : ℝ≥0, Real.exp (-((a + b) * d)) ∂ν = laplace ν (a + b) := rfl
    have e2 : ∫ d : ℝ≥0, Real.exp (-(b * d)) ∂ν = laplace ν b := rfl
    have e3 : ∫ d : ℝ≥0, Real.exp (-(a * d)) ∂ν = laplace ν a := rfl
    rw [e1, e2, e3, heq, ← hm]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    ring
  have hnn : ∀ d : ℝ≥0, 0 ≤ (Real.exp (-(a * d)) - m) * (Real.exp (-(b * d)) - c) := by
    intro d
    rw [hm, ← hd₀, hc]
    rcases le_total d d₀ with h | h
    · exact mul_nonneg (sub_nonneg.2 (exp_neg_mul_anti ha.le h))
        (sub_nonneg.2 (exp_neg_mul_anti hb.le h))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (exp_neg_mul_anti ha.le h))
        (sub_nonpos.2 (exp_neg_mul_anti hb.le h))
  have hzero : ∀ d : ℝ≥0,
      (Real.exp (-(a * d)) - m) * (Real.exp (-(b * d)) - c) = 0 → d = d₀ := by
    intro d hd
    rw [hm, ← hd₀, hc] at hd
    rcases mul_eq_zero.1 hd with h | h
    · exact exp_neg_mul_inj ha (sub_eq_zero.1 h)
    · exact exp_neg_mul_inj hb (sub_eq_zero.1 h)
  have hIH : Integrable (fun d : ℝ≥0 => (Real.exp (-(a * d)) - m) * (Real.exp (-(b * d)) - c))
      ν := by
    rw [hexp]
    exact hI
  have hae := (integral_eq_zero_iff_of_nonneg (fun d => hnn d) hIH).1 hint
  filter_upwards [hae] with d hd
  exact hzero d hd

lemma point_mass_of_laplace (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (h₁ : laplace ν a < 1) (h₂ : laplace ν b < 1)
    (heq : laplace ν (a + b) = laplace ν a * laplace ν b) : ∃ d₀ : ℝ≥0, ν = Measure.dirac d₀ := by
  have ha' : 0 < a := lt_of_le_of_ne ha fun h => by
    rw [← h, laplace_zero] at h₁
    exact lt_irrefl _ h₁
  have hb' : 0 < b := lt_of_le_of_ne hb fun h => by
    rw [← h, laplace_zero] at h₂
    exact lt_irrefl _ h₂
  have hm := laplace_pos ν ha
  have hlog : 0 ≤ -Real.log (laplace ν a) / a :=
    div_nonneg (neg_nonneg.2 (Real.log_nonpos hm.le h₁.le)) ha
  refine ⟨(-Real.log (laplace ν a) / a).toNNReal,
    eq_dirac_of_ae_eq ν _ (ae_eq_of_cov_zero ν ha' hb' _ ?_ heq)⟩
  rw [Real.coe_toNNReal _ hlog, mul_div_cancel₀ _ ha'.ne', neg_neg, Real.exp_log hm]

/-! ## Grid-discretization helper -/

lemma abs_exp_neg_sub_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x]
    exact this hy hx (not_le.1 hxy).le
  rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 (neg_le_neg hxy))),
    abs_of_nonpos (sub_nonpos.2 hxy)]
  have h1 : Real.exp (-y) = Real.exp (-x) * Real.exp (-(y - x)) := by
    rw [← Real.exp_add]
    ring_nf
  have h2 : 1 - (y - x) ≤ Real.exp (-(y - x)) := by
    have := Real.add_one_le_exp (-(y - x))
    linarith
  have h3 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h4 : 0 < Real.exp (-x) := Real.exp_pos _
  have h5 : Real.exp (-x) * (1 - Real.exp (-(y - x))) ≤ Real.exp (-x) * (y - x) :=
    mul_le_mul_of_nonneg_left (by linarith) h4.le
  have h6 : Real.exp (-x) * (y - x) ≤ y - x := mul_le_of_le_one_left (by linarith) h3
  rw [h1]
  nlinarith

/-! ## The rows of Theorem 3.7 -/

theorem thm3_7_laplace_proved (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (ha : ν {0} < 1) :
    StrictAntiOn (laplace ν) (Set.Ici 0) ∧ ContinuousOn (laplace ν) (Set.Ici 0) ∧
      laplace ν 0 = 1 ∧ Tendsto (laplace ν) atTop (𝓝 (ν.real {0})) ∧
      Set.BijOn (laplace ν) (Set.Ici 0) (Set.Ioc (ν.real {0}) 1) ∧
      StrictAntiOn (Function.invFunOn (laplace ν) (Set.Ici 0)) (Set.Ioc (ν.real {0}) 1) := by
  have hsa := laplace_strictAntiOn ν ha
  have hcont := laplace_continuousOn ν
  have hsurj : Set.SurjOn (laplace ν) (Set.Ici 0) (Set.Ioc (ν.real {0}) 1) := by
    rintro y ⟨hy1, hy2⟩
    obtain ⟨t, ht, ht0⟩ := (((laplace_tendsto ν).eventually (Iio_mem_nhds hy1)).and
      (eventually_ge_atTop 0)).exists
    have hsub := intermediate_value_Icc' ht0 (hcont.mono Set.Icc_subset_Ici_self)
    rw [laplace_zero] at hsub
    obtain ⟨s, hs, hfs⟩ := hsub ⟨le_of_lt ht, hy2⟩
    exact ⟨s, hs.1, hfs⟩
  refine ⟨hsa, hcont, laplace_zero ν, laplace_tendsto ν, ⟨fun s hs => ?_, hsa.injOn, hsurj⟩, ?_⟩
  · refine ⟨laplace_gt ν ha hs, ?_⟩
    rw [← laplace_zero ν]
    exact hsa.antitoneOn Set.self_mem_Ici hs hs
  · intro y₁ hy₁ y₂ hy₂ hlt
    have e₁ := Function.invFunOn_pos (hsurj hy₁)
    have e₂ := Function.invFunOn_pos (hsurj hy₂)
    refine (hsa.lt_iff_gt e₁.1 e₂.1).1 ?_
    rw [e₁.2, e₂.2]
    exact hlt

theorem thm3_7_degenerate_proved (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (ha : ν {0} = 1)
    (k : Fin L → ℝ) (S : Finset (Fin L)) :
    mChem ν k 1 S = 1 := by
  have hae : ∀ᵐ d ∂ν, d = 0 :=
    ae_iff.2 ((prob_compl_eq_zero_iff (measurableSet_singleton 0)).2 ha)
  have hν := eq_dirac_of_ae_eq ν 0 hae
  subst hν
  unfold mChem condE massOf
  simp only [survMass_dirac]
  have h1 := sum_survWeight_one k 0 S
  have h0 := sum_survWeight_one k 0 ∅
  simp only [Finset.prod_empty, one_mul] at h0
  rw [h1, h0]
  simp

theorem thm3_7_frailty_proved (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (ha : ν {0} < 1)
    (k : Fin L → ℝ) (hk : ∀ i, 0 ≤ k i) (S : Finset (Fin L)) :
    mChem ν k 1 S = laplace ν (∑ i ∈ S, k i) ∧
      mChem ν k 1 S = laplace ν (∑ i ∈ S,
        Function.invFunOn (laplace ν) (Set.Ici 0) (mChem ν k 1 {i})) := by
  refine ⟨mChem_one_eq ν k hk S, ?_⟩
  rw [mChem_one_eq ν k hk S]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mChem_one_eq ν k hk {i}, Finset.sum_singleton]
  exact ((laplace_strictAntiOn ν ha).injOn.leftInvOn_invFunOn (hk i)).symm

theorem thm3_7_isoreactivity_proved (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (k : Fin L → ℝ)
    (hk : ∀ i, 0 ≤ k i) (i₁ i₂ j₁ j₂ : Fin L) (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂)
    (h₁ : mChem ν k 1 {i₁} ≤ mChem ν k 1 {j₁}) (h₂ : mChem ν k 1 {i₂} ≤ mChem ν k 1 {j₂}) :
    mChem ν k 1 {i₁, i₂} ≤ mChem ν k 1 {j₁, j₂} := by
  rcases (prob_le_one : ν {0} ≤ 1).lt_or_eq with ha | ha
  · have hsa := laplace_strictAntiOn ν ha
    simp only [mChem_one_eq ν k hk, Finset.sum_singleton, Finset.sum_pair hi,
      Finset.sum_pair hj] at h₁ h₂ ⊢
    have e₁ : k j₁ ≤ k i₁ := (hsa.le_iff_ge (hk i₁) (hk j₁)).1 h₁
    have e₂ : k j₂ ≤ k i₂ := (hsa.le_iff_ge (hk i₂) (hk j₂)).1 h₂
    exact hsa.antitoneOn (add_nonneg (hk j₁) (hk j₂)) (add_nonneg (hk i₁) (hk i₂))
      (add_le_add e₁ e₂)
  · rw [thm3_7_degenerate_proved ν ha, thm3_7_degenerate_proved ν ha]

theorem thm3_7_point_mass_proved (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (k : Fin L → ℝ)
    (hk : ∀ i, 0 ≤ k i) (j₁ j₂ : Fin L) (hj : j₁ ≠ j₂) (h₁ : mChem ν k 1 {j₁} < 1)
    (h₂ : mChem ν k 1 {j₂} < 1)
    (heq : mChem ν k 1 {j₁, j₂} = mChem ν k 1 {j₁} * mChem ν k 1 {j₂}) :
    (∃ d₀ : ℝ≥0, ν = Measure.dirac d₀) ∧ ∀ i₁ i₂, i₁ ≠ i₂ → cChem ν k 1 i₁ i₂ = 0 := by
  obtain ⟨d₀, hν⟩ : ∃ d₀ : ℝ≥0, ν = Measure.dirac d₀ := by
    simp only [mChem_one_eq ν k hk, Finset.sum_singleton, Finset.sum_pair hj] at h₁ h₂ heq
    exact point_mass_of_laplace ν (hk j₁) (hk j₂) h₁ h₂ heq
  refine ⟨⟨d₀, hν⟩, fun i₁ i₂ hi => ?_⟩
  subst hν
  have hw : survMass (Measure.dirac d₀) k 1 = prodBern (fun i => adductProb k i d₀) :=
    funext fun x => by rw [survMass_dirac, survWeight_one]
  unfold cChem
  rw [hw]
  exact condCov_prodBern _ i₁ i₂ hi

theorem thm3_7_envelope_proved (k q d : ℝ) (hk : 0 ≤ k) (hd : 0 ≤ d) (hq : 0 < q ∧ q ≤ 1) :
    1 - q * (1 - Real.exp (-(k * d))) / (1 - (1 - q) * (1 - Real.exp (-(k * d)))) =
        Real.exp (-(k * d)) / (1 - (1 - q) * (1 - Real.exp (-(k * d)))) ∧
      0 ≤ (1 - q * (1 - Real.exp (-(k * d))) / (1 - (1 - q) * (1 - Real.exp (-(k * d))))) /
          Real.exp (-(k * d)) - 1 ∧
      (1 - q * (1 - Real.exp (-(k * d))) / (1 - (1 - q) * (1 - Real.exp (-(k * d))))) /
          Real.exp (-(k * d)) - 1 ≤ (1 - q) * (1 - Real.exp (-(k * d))) / q := by
  obtain ⟨hq0, hq1⟩ := hq
  have he0 : 0 < Real.exp (-(k * d)) := Real.exp_pos _
  have he1 : Real.exp (-(k * d)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hk hd))
  generalize Real.exp (-(k * d)) = e at he0 he1 ⊢
  have hr : 0 ≤ (1 - q) * (1 - e) := mul_nonneg (by linarith) (by linarith)
  have hD : q ≤ 1 - (1 - q) * (1 - e) := by nlinarith
  have hDpos : 0 < 1 - (1 - q) * (1 - e) := lt_of_lt_of_le hq0 hD
  have hD1 : 1 - (1 - q) * (1 - e) ≤ 1 := by linarith
  generalize hDdef : 1 - (1 - q) * (1 - e) = D at hD hDpos hD1 ⊢
  have key : 1 - q * (1 - e) / D = e / D := by
    rw [eq_div_iff hDpos.ne', sub_mul, div_mul_cancel₀ _ hDpos.ne']
    linarith
  have hrat : e / D / e - 1 = (1 - q) * (1 - e) / D := by
    rw [div_div, mul_comm D e, ← div_div, div_self he0.ne', eq_div_iff hDpos.ne',
      sub_mul, div_mul_cancel₀ _ hDpos.ne']
    linarith
  refine ⟨key, ?_, ?_⟩
  · rw [key, hrat]
    exact div_nonneg hr hDpos.le
  · rw [key, hrat]
    exact div_le_div_of_nonneg_left hr hq0 hD

theorem thm3_7_dose_grid_proved (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (g : ℝ≥0 → ℝ≥0)
    (hg : Measurable g) (Δ : ℝ) (hgΔ : ∀ d, |(g d : ℝ) - d| ≤ Δ / 2) (k : ℝ) (hk : 0 ≤ k) :
    |laplace ν k - laplace (ν.map g) k| ≤ k * Δ / 2 := by
  have hmap : laplace (ν.map g) k = ∫ d, Real.exp (-(k * (g d : ℝ))) ∂ν := by
    unfold laplace
    exact integral_map hg.aemeasurable
      (by fun_prop : Continuous fun d : ℝ≥0 => Real.exp (-(k * (d : ℝ)))).aestronglyMeasurable
  have I2 : Integrable (fun d : ℝ≥0 => Real.exp (-(k * (g d : ℝ)))) ν :=
    Integrable.of_bound
      (by fun_prop : Measurable fun d : ℝ≥0 => Real.exp (-(k * (g d : ℝ)))).aestronglyMeasurable
      1 (ae_of_all _ fun d => norm_exp_neg_mul_le_one hk (g d))
  rw [hmap]
  unfold laplace
  rw [← integral_sub (integrable_exp_neg ν hk) I2]
  have hb : ∀ᵐ d : ℝ≥0 ∂ν,
      ‖Real.exp (-(k * (d : ℝ))) - Real.exp (-(k * (g d : ℝ)))‖ ≤ k * Δ / 2 := by
    refine ae_of_all _ fun d => ?_
    rw [Real.norm_eq_abs]
    calc |Real.exp (-(k * (d : ℝ))) - Real.exp (-(k * (g d : ℝ)))|
        ≤ |k * (d : ℝ) - k * (g d : ℝ)| :=
          abs_exp_neg_sub_le (mul_nonneg hk d.coe_nonneg) (mul_nonneg hk (g d).coe_nonneg)
      _ = k * |(g d : ℝ) - d| := by rw [← mul_sub, abs_mul, abs_of_nonneg hk, abs_sub_comm]
      _ ≤ k * (Δ / 2) := mul_le_mul_of_nonneg_left (hgΔ d) hk
      _ = k * Δ / 2 := by ring
  have := norm_integral_le_of_norm_le_const hb
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at this
  exact this

theorem thm3_7_uniform_grid_proved (Δ : ℝ) (hΔ : 0 < Δ) (d : ℝ) (hd : 0 ≤ d) :
    0 ≤ Δ * round (d / Δ) ∧ |Δ * round (d / Δ) - d| ≤ Δ / 2 := by
  have hx : 0 ≤ d / Δ := div_nonneg hd hΔ.le
  constructor
  · apply mul_nonneg hΔ.le
    have : (0 : ℤ) ≤ round (d / Δ) := by
      rw [round_eq]
      exact Int.floor_nonneg.2 (by linarith)
    exact_mod_cast this
  · have h := abs_sub_round (d / Δ)
    have e : Δ * round (d / Δ) - d = -(Δ * (d / Δ - round (d / Δ))) := by
      rw [mul_sub, mul_div_cancel₀ d hΔ.ne']
      ring
    rw [e, abs_neg, abs_mul, abs_of_pos hΔ]
    calc Δ * |d / Δ - round (d / Δ)| ≤ Δ * (1 / 2) := mul_le_mul_of_nonneg_left h hΔ.le
      _ = Δ / 2 := by ring

theorem thm3_7_rate_grid_proved (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (hρ : ∀ᵐ k ∂ρ, 0 ≤ k)
    (g : ℝ → ℝ) (hg : Measurable g) (hg0 : ∀ k, 0 ≤ k → 0 ≤ g k) (Δ : ℝ)
    (hgΔ : ∀ k, |g k - k| ≤ Δ / 2) (d dmax : ℝ) (hd : 0 ≤ d) (hdmax : d ≤ dmax) :
    |(∫ k, Real.exp (-(k * d)) ∂ρ) - ∫ k, Real.exp (-(g k * d)) ∂ρ| ≤ dmax * Δ / 2 := by
  have hΔ : 0 ≤ Δ := by
    have := hgΔ 0
    linarith [abs_nonneg (g 0 - 0)]
  have I1 : Integrable (fun k => Real.exp (-(k * d))) ρ := by
    refine Integrable.of_bound
      (by fun_prop : Continuous fun k : ℝ => Real.exp (-(k * d))).aestronglyMeasurable 1 ?_
    filter_upwards [hρ] with k hk
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hk hd))
  have I2 : Integrable (fun k => Real.exp (-(g k * d))) ρ := by
    refine Integrable.of_bound
      (by fun_prop : Measurable fun k : ℝ => Real.exp (-(g k * d))).aestronglyMeasurable 1 ?_
    filter_upwards [hρ] with k hk
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (hg0 k hk) hd))
  rw [← integral_sub I1 I2]
  have hb : ∀ᵐ k ∂ρ, ‖Real.exp (-(k * d)) - Real.exp (-(g k * d))‖ ≤ dmax * Δ / 2 := by
    filter_upwards [hρ] with k hk
    rw [Real.norm_eq_abs]
    calc |Real.exp (-(k * d)) - Real.exp (-(g k * d))| ≤ |k * d - g k * d| :=
          abs_exp_neg_sub_le (mul_nonneg hk hd) (mul_nonneg (hg0 k hk) hd)
      _ = |g k - k| * d := by rw [← sub_mul, abs_mul, abs_of_nonneg hd, abs_sub_comm]
      _ ≤ (Δ / 2) * dmax := mul_le_mul (hgΔ k) hdmax hd (by linarith)
      _ = dmax * Δ / 2 := by ring
  have := norm_integral_le_of_norm_le_const hb
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at this
  exact this

end RnaCone
