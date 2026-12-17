-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RnaCone.Defs.Model
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Algebra.Order.Star.Real

/-!
# Theorem 3.1 and Theorem 3.5(3)(a): the read covariance under `H₀` lies in `F_DNN`

Route (the paper's): for each dose `d` the survival weight is a product over sites; flipping the
call at a site `i` (an involution of the reads) shows that, against any event that does not look
at site `i`, the weight of `X_i = 1` is the fraction `t_i(d) = q_i r_i / (q_i r_i + 1 - r_i)` of
the total. So all moments are integrals of `t_i`, `t_j`, `t_i t_j` against one nonnegative weight
`m(d)`, and the covariance is a Chebyshev (comonotone) covariance, nonnegative because each `t_i`
is nondecreasing in the dose. Positive semidefiniteness is the Gram form `Bᵀ D B`.
-/

@[expose] public section

namespace RnaCone

open MeasureTheory
open scoped NNReal

variable {L : ℕ}

/-! ## Calls and the site flip -/

lemma ind_mul_self (b : Bool) : ind b * ind b = ind b := by cases b <;> simp [ind]

lemma ind_nonneg (b : Bool) : 0 ≤ ind b := by cases b <;> simp [ind]

lemma ind_le_one (b : Bool) : ind b ≤ 1 := by cases b <;> simp [ind]

lemma update_flip_involutive (i : Fin L) (x : Fin L → Bool) :
    Function.update (Function.update x i (!x i)) i (!(Function.update x i (!x i)) i) = x := by
  funext l
  by_cases h : l = i
  · subst h; simp
  · simp [Function.update_of_ne h]

/-- Flip the call at site `i`. -/
def flipAt (i : Fin L) : Equiv.Perm (Fin L → Bool) where
  toFun x := Function.update x i (!x i)
  invFun x := Function.update x i (!x i)
  left_inv x := update_flip_involutive i x
  right_inv x := update_flip_involutive i x

lemma flipAt_apply (i : Fin L) (x : Fin L → Bool) :
    flipAt i x = Function.update x i (!x i) := rfl

lemma flipAt_apply_self (i : Fin L) (x : Fin L → Bool) : flipAt i x i = !x i := by
  rw [flipAt_apply]
  simp

lemma flipAt_apply_ne {i l : Fin L} (h : l ≠ i) (x : Fin L → Bool) : flipAt i x l = x l := by
  rw [flipAt_apply]
  exact Function.update_of_ne h _ _

/-- A product weight over the sites. -/
def pw (F : Fin L → Bool → ℝ) (x : Fin L → Bool) : ℝ := ∏ l, F l (x l)

/-- The key identity: against an event and a test function that do not look at site `i`,
`(F_i(1) + F_i(0)) * Σ c 1{x_i} w = F_i(1) * Σ c w` for a product weight `w`. -/
lemma flip_key (F : Fin L → Bool → ℝ) (A : Finset (Fin L → Bool)) (c : (Fin L → Bool) → ℝ)
    (i : Fin L) (hA : ∀ x, x ∈ A ↔ flipAt i x ∈ A) (hc : ∀ x, c (flipAt i x) = c x) :
    (F i true + F i false) * ∑ x ∈ A, c x * ind (x i) * pw F x =
      F i true * ∑ x ∈ A, c x * pw F x := by
  let R : (Fin L → Bool) → ℝ := fun x => ∏ l ∈ Finset.univ.erase i, F l (x l)
  have hpw : ∀ x, pw F x = F i (x i) * R x := fun x =>
    (Finset.mul_prod_erase Finset.univ (fun l => F l (x l)) (Finset.mem_univ i)).symm
  have hR : ∀ x, R (flipAt i x) = R x := fun x =>
    Finset.prod_congr rfl (fun l hl => by rw [flipAt_apply_ne (Finset.ne_of_mem_erase hl)])
  have hU : ∑ x ∈ A, ind (x i) * (c x * R x) = ∑ x ∈ A, (1 - ind (x i)) * (c x * R x) := by
    refine Finset.sum_equiv (flipAt i) hA (fun x _ => ?_)
    rw [hc, hR, flipAt_apply_self]
    cases x i <;> simp [ind]
  have h1 : ∑ x ∈ A, c x * ind (x i) * pw F x = F i true * ∑ x ∈ A, ind (x i) * (c x * R x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [hpw]
    cases x i
    · simp [ind]
    · simp [ind]; ring
  have h2 : ∑ x ∈ A, c x * pw F x = F i true * ∑ x ∈ A, ind (x i) * (c x * R x) +
      F i false * ∑ x ∈ A, (1 - ind (x i)) * (c x * R x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [hpw]
    cases x i <;> simp [ind] <;> ring
  rw [h1, h2, ← hU]
  ring

/-! ## The adduct probability and the read-through fraction -/

lemma containment_adductProb_mem {k : Fin L → ℝ} {l : Fin L} (hk : 0 ≤ k l) (d : ℝ≥0) :
    0 ≤ adductProb k l d ∧ adductProb k l d ≤ 1 := by
  unfold adductProb
  have h1 : Real.exp (-(k l * d)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hk d.2))
  have h2 : 0 < Real.exp (-(k l * d)) := Real.exp_pos _
  constructor <;> linarith

lemma adductProb_mono {k : Fin L → ℝ} {l : Fin L} (hk : 0 ≤ k l) : Monotone (adductProb k l) := by
  intro d e hde
  unfold adductProb
  have h : k l * d ≤ k l * e := mul_le_mul_of_nonneg_left (by exact_mod_cast hde) hk
  have := Real.exp_le_exp.mpr (neg_le_neg h)
  linarith

lemma adductProb_cont (k : Fin L → ℝ) (l : Fin L) : Continuous (adductProb k l) := by
  unfold adductProb
  exact continuous_const.sub
    (Real.continuous_exp.comp ((continuous_const.mul NNReal.continuous_coe).neg))

/-- The per-site factor of the survival weight. -/
noncomputable def fac (k q : Fin L → ℝ) (d : ℝ≥0) (l : Fin L) (b : Bool) : ℝ :=
  if b then q l * adductProb k l d else 1 - adductProb k l d

lemma survWeight_eq_pw (k q : Fin L → ℝ) (d : ℝ≥0) (x : Fin L → Bool) :
    survWeight k q d x = pw (fac k q d) x := rfl

lemma fac_true (k q : Fin L → ℝ) (d : ℝ≥0) (l : Fin L) :
    fac k q d l true = q l * adductProb k l d := by simp [fac]

lemma fac_false (k q : Fin L → ℝ) (d : ℝ≥0) (l : Fin L) :
    fac k q d l false = 1 - adductProb k l d := by simp [fac]

lemma surv_pos {k q : Fin L → ℝ} {l : Fin L} (hk : 0 ≤ k l) (hq : 0 < q l ∧ q l ≤ 1)
    (d : ℝ≥0) : 0 < q l * adductProb k l d + (1 - adductProb k l d) := by
  obtain ⟨h0, h1⟩ := containment_adductProb_mem hk d
  nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hq.2)]

/-- The read-through fraction `t_l(d) = q_l r_l / (q_l r_l + 1 - r_l)`. -/
noncomputable def tr (k q : Fin L → ℝ) (l : Fin L) (d : ℝ≥0) : ℝ :=
  q l * adductProb k l d / (q l * adductProb k l d + (1 - adductProb k l d))

lemma tr_mono {k q : Fin L → ℝ} {l : Fin L} (hk : 0 ≤ k l) (hq : 0 < q l ∧ q l ≤ 1) :
    Monotone (tr k q l) := by
  intro d e hde
  have hr := adductProb_mono hk hde
  unfold tr
  rw [div_le_div_iff₀ (surv_pos hk hq d) (surv_pos hk hq e)]
  nlinarith [mul_le_mul_of_nonneg_left hr hq.1.le]

/-! ## Integrability of the survival weight -/

lemma survWeight_bound {k q : Fin L → ℝ} (hk : ∀ i, 0 ≤ k i) (hq : ∀ i, 0 < q i ∧ q i ≤ 1)
    (d : ℝ≥0) (x : Fin L → Bool) : 0 ≤ survWeight k q d x ∧ survWeight k q d x ≤ 1 := by
  have hf : ∀ l, 0 ≤ (if x l then q l * adductProb k l d else 1 - adductProb k l d) ∧
      (if x l then q l * adductProb k l d else 1 - adductProb k l d) ≤ 1 := by
    intro l
    obtain ⟨h0, h1⟩ := containment_adductProb_mem (hk l) d
    obtain ⟨hq0, hq1⟩ := hq l
    split_ifs
    · exact ⟨mul_nonneg hq0.le h0, by nlinarith⟩
    · exact ⟨by linarith, by linarith⟩
  unfold survWeight
  exact ⟨Finset.prod_nonneg (fun l _ => (hf l).1),
    Finset.prod_le_one₀ (fun l _ => (hf l).1) (fun l _ => (hf l).2)⟩

lemma survWeight_cont (k q : Fin L → ℝ) (x : Fin L → Bool) :
    Continuous (fun d => survWeight k q d x) := by
  unfold survWeight
  refine continuous_finsetProd _ (fun l _ => ?_)
  split_ifs
  · exact continuous_const.mul (adductProb_cont k l)
  · exact continuous_const.sub (adductProb_cont k l)

lemma survWeight_integrable (ν : Measure ℝ≥0) [IsFiniteMeasure ν] {k q : Fin L → ℝ}
    (hk : ∀ i, 0 ≤ k i) (hq : ∀ i, 0 < q i ∧ q i ≤ 1) (x : Fin L → Bool) :
    Integrable (fun d => survWeight k q d x) ν :=
  Integrable.of_bound (survWeight_cont k q x).aestronglyMeasurable 1
    (ae_of_all _ (fun d => by
      rw [Real.norm_eq_abs, abs_of_nonneg (survWeight_bound hk hq d x).1]
      exact (survWeight_bound hk hq d x).2))

lemma survMass_nonneg (ν : Measure ℝ≥0) {k q : Fin L → ℝ}
    (hk : ∀ i, 0 ≤ k i) (hq : ∀ i, 0 < q i ∧ q i ≤ 1) (x : Fin L → Bool) :
    0 ≤ survMass ν k q x :=
  integral_nonneg (fun d => (survWeight_bound hk hq d x).1)

/-! ## Per-dose sums over an event -/

/-- `Σ_{x ∈ A} c(x) P(X = x, S = 1 | D = d)`. -/
noncomputable def dsum (k q : Fin L → ℝ) (A : Finset (Fin L → Bool)) (c : (Fin L → Bool) → ℝ)
    (d : ℝ≥0) : ℝ :=
  ∑ x ∈ A, c x * survWeight k q d x

lemma dsum_ind {k q : Fin L → ℝ} (hk : ∀ i, 0 ≤ k i) (hq : ∀ i, 0 < q i ∧ q i ≤ 1)
    (A : Finset (Fin L → Bool)) (c : (Fin L → Bool) → ℝ) (i : Fin L)
    (hA : ∀ x, x ∈ A ↔ flipAt i x ∈ A) (hc : ∀ x, c (flipAt i x) = c x) (d : ℝ≥0) :
    dsum k q A (fun x => c x * ind (x i)) d = tr k q i d * dsum k q A c d := by
  have key := flip_key (fac k q d) A c i hA hc
  rw [fac_true, fac_false] at key
  have hs := surv_pos (hk i) (hq i) d
  unfold dsum tr
  simp only [survWeight_eq_pw]
  rw [div_mul_eq_mul_div, eq_div_iff hs.ne']
  linear_combination key

lemma dsum_one_nonneg {k q : Fin L → ℝ} (hk : ∀ i, 0 ≤ k i) (hq : ∀ i, 0 < q i ∧ q i ≤ 1)
    (A : Finset (Fin L → Bool)) (d : ℝ≥0) : 0 ≤ dsum k q A (fun _ => 1) d :=
  Finset.sum_nonneg (fun x _ => by rw [one_mul]; exact (survWeight_bound hk hq d x).1)

lemma dsum_integrable (ν : Measure ℝ≥0) [IsFiniteMeasure ν] {k q : Fin L → ℝ}
    (hk : ∀ i, 0 ≤ k i) (hq : ∀ i, 0 < q i ∧ q i ≤ 1) (A : Finset (Fin L → Bool))
    (c : (Fin L → Bool) → ℝ) : Integrable (dsum k q A c) ν := by
  unfold dsum
  exact integrable_finsetSum A (fun x _ => (survWeight_integrable ν hk hq x).const_mul (c x))

lemma sum_survMass (ν : Measure ℝ≥0) [IsFiniteMeasure ν] {k q : Fin L → ℝ}
    (hk : ∀ i, 0 ≤ k i) (hq : ∀ i, 0 < q i ∧ q i ≤ 1) (A : Finset (Fin L → Bool))
    (c : (Fin L → Bool) → ℝ) :
    ∑ x ∈ A, c x * survMass ν k q x = ∫ d, dsum k q A c d ∂ν := by
  unfold dsum survMass
  rw [integral_finsetSum A (fun x _ => (survWeight_integrable ν hk hq x).const_mul (c x))]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [integral_const_mul]

lemma condE_eq (ν : Measure ℝ≥0) [IsFiniteMeasure ν] {k q : Fin L → ℝ}
    (hk : ∀ i, 0 ≤ k i) (hq : ∀ i, 0 < q i ∧ q i ≤ 1) (A : Finset (Fin L → Bool))
    (f : (Fin L → Bool) → ℝ) :
    condE (survMass ν k q) A f =
      (∫ d, dsum k q A f d ∂ν) / ∫ d, dsum k q A (fun _ => 1) d ∂ν := by
  unfold condE massOf
  rw [sum_survMass ν hk hq A f, ← sum_survMass ν hk hq A (fun _ => 1)]
  simp

/-! ## Chebyshev's inequality for two nondecreasing functions of the dose -/

lemma cheb {ν : Measure ℝ≥0} (f g m : ℝ≥0 → ℝ) (hf : Monotone f) (hg : Monotone g)
    (hm : ∀ d, 0 ≤ m d) (hI : Integrable m ν) (hI1 : Integrable (fun d => f d * m d) ν)
    (hI2 : Integrable (fun d => g d * m d) ν) (hI12 : Integrable (fun d => f d * g d * m d) ν) :
    (∫ d, f d * m d ∂ν) * (∫ d, g d * m d ∂ν) ≤
      (∫ d, m d ∂ν) * (∫ d, f d * g d * m d ∂ν) := by
  have inner : ∀ e, ∫ d, (f d - f e) * (g d - g e) * (m d * m e) ∂ν =
      m e * ((∫ d, f d * g d * m d ∂ν) - g e * (∫ d, f d * m d ∂ν) -
        f e * (∫ d, g d * m d ∂ν) + f e * g e * (∫ d, m d ∂ν)) := by
    intro e
    have h : (fun d => (f d - f e) * (g d - g e) * (m d * m e)) = fun d => m e *
        (f d * g d * m d - g e * (f d * m d) - f e * (g d * m d) + f e * g e * m d) := by
      funext d; ring
    have i1 : Integrable (fun d => f d * g d * m d - g e * (f d * m d)) ν :=
      hI12.sub (hI1.const_mul _)
    have i2 : Integrable
        (fun d => f d * g d * m d - g e * (f d * m d) - f e * (g d * m d)) ν :=
      i1.sub (hI2.const_mul _)
    rw [h, integral_const_mul, integral_add i2 (hI.const_mul _),
      integral_sub i1 (hI2.const_mul _), integral_sub hI12 (hI1.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul]
  have outer : ∫ e, m e * ((∫ d, f d * g d * m d ∂ν) - g e * (∫ d, f d * m d ∂ν) -
        f e * (∫ d, g d * m d ∂ν) + f e * g e * (∫ d, m d ∂ν)) ∂ν =
      2 * ((∫ d, m d ∂ν) * (∫ d, f d * g d * m d ∂ν) -
        (∫ d, f d * m d ∂ν) * (∫ d, g d * m d ∂ν)) := by
    have h : (fun e => m e * ((∫ d, f d * g d * m d ∂ν) - g e * (∫ d, f d * m d ∂ν) -
        f e * (∫ d, g d * m d ∂ν) + f e * g e * (∫ d, m d ∂ν))) = fun e =>
        (∫ d, f d * g d * m d ∂ν) * m e - (∫ d, f d * m d ∂ν) * (g e * m e) -
          (∫ d, g d * m d ∂ν) * (f e * m e) + (∫ d, m d ∂ν) * (f e * g e * m e) := by
      funext e; ring
    have i1 : Integrable (fun e => (∫ d, f d * g d * m d ∂ν) * m e -
        (∫ d, f d * m d ∂ν) * (g e * m e)) ν :=
      (hI.const_mul _).sub (hI2.const_mul _)
    have i2 : Integrable (fun e => (∫ d, f d * g d * m d ∂ν) * m e -
        (∫ d, f d * m d ∂ν) * (g e * m e) - (∫ d, g d * m d ∂ν) * (f e * m e)) ν :=
      i1.sub (hI1.const_mul _)
    rw [h, integral_add i2 (hI12.const_mul _), integral_sub i1 (hI1.const_mul _),
      integral_sub (hI.const_mul _) (hI2.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
    ring
  have hnn : 0 ≤ ∫ e, ∫ d, (f d - f e) * (g d - g e) * (m d * m e) ∂ν ∂ν := by
    refine integral_nonneg (fun e => integral_nonneg (fun d => ?_))
    have hfg : 0 ≤ (f d - f e) * (g d - g e) := by
      rcases le_total d e with h | h
      · nlinarith [hf h, hg h]
      · nlinarith [hf h, hg h]
    exact mul_nonneg hfg (mul_nonneg (hm d) (hm e))
  simp only [inner] at hnn
  rw [outer] at hnn
  linarith

/-! ## The core: nonnegative conditional covariance for events not looking at `i, j` -/

lemma ratio_nonneg (M N1 N2 N11 : ℝ) (hM : 0 ≤ M) (h : N1 * N2 ≤ M * N11) :
    0 ≤ N11 / M - N1 / M * (N2 / M) := by
  rcases hM.eq_or_lt with h0 | hpos
  · subst h0; simp
  · rw [div_mul_div_comm, sub_nonneg, div_le_div_iff₀ (mul_pos hpos hpos) hpos]
    nlinarith [mul_le_mul_of_nonneg_right h hpos.le]

lemma condCov_nonneg_core (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (k q : Fin L → ℝ)
    (hk : ∀ i, 0 ≤ k i) (hq : ∀ i, 0 < q i ∧ q i ≤ 1) (i j : Fin L) (hij : i ≠ j)
    (A : Finset (Fin L → Bool))
    (hA : ∀ x y : Fin L → Bool, (∀ l, l ≠ i → l ≠ j → x l = y l) → (x ∈ A ↔ y ∈ A)) :
    0 ≤ condCov (survMass ν k q) A i j := by
  have hAi : ∀ x, x ∈ A ↔ flipAt i x ∈ A := fun x =>
    hA x _ (fun l hli _ => (flipAt_apply_ne hli x).symm)
  have hAj : ∀ x, x ∈ A ↔ flipAt j x ∈ A := fun x =>
    hA x _ (fun l _ hlj => (flipAt_apply_ne hlj x).symm)
  have e1 : ∀ d, dsum k q A (fun x => ind (x i)) d =
      tr k q i d * dsum k q A (fun _ => 1) d := fun d => by
    have := dsum_ind hk hq A (fun _ => 1) i hAi (fun _ => rfl) d
    simpa using this
  have e2 : ∀ d, dsum k q A (fun x => ind (x j)) d =
      tr k q j d * dsum k q A (fun _ => 1) d := fun d => by
    have := dsum_ind hk hq A (fun _ => 1) j hAj (fun _ => rfl) d
    simpa using this
  have e12 : ∀ d, dsum k q A (fun x => ind (x i) * ind (x j)) d =
      tr k q i d * tr k q j d * dsum k q A (fun _ => 1) d := fun d => by
    have := dsum_ind hk hq A (fun x => ind (x j)) i hAi
      (fun x => by rw [flipAt_apply_ne (Ne.symm hij)]) d
    have hc : (fun x : Fin L → Bool => ind (x i) * ind (x j)) =
        fun x => ind (x j) * ind (x i) := funext fun x => mul_comm _ _
    rw [hc, this, e2 d]
    ring
  have I1 : Integrable (fun d => tr k q i d * dsum k q A (fun _ => 1) d) ν :=
    (dsum_integrable ν hk hq A _).congr (ae_of_all _ e1)
  have I2 : Integrable (fun d => tr k q j d * dsum k q A (fun _ => 1) d) ν :=
    (dsum_integrable ν hk hq A _).congr (ae_of_all _ e2)
  have I12 : Integrable (fun d => tr k q i d * tr k q j d * dsum k q A (fun _ => 1) d) ν :=
    (dsum_integrable ν hk hq A _).congr (ae_of_all _ e12)
  have hch := cheb (tr k q i) (tr k q j) (dsum k q A (fun _ => 1)) (tr_mono (hk i) (hq i))
    (tr_mono (hk j) (hq j)) (dsum_one_nonneg hk hq A) (dsum_integrable ν hk hq A _) I1 I2 I12
  unfold condCov
  rw [condE_eq ν hk hq, condE_eq ν hk hq, condE_eq ν hk hq]
  simp only [e1, e2, e12]
  exact ratio_nonneg _ _ _ _ (integral_nonneg (dsum_one_nonneg hk hq A)) hch

/-! ## Positive semidefiniteness: the Gram form `Bᵀ D B` -/

lemma sum_cov_expand {α : Type*} [Fintype α] (w a b : α → ℝ) (M ma mb : ℝ) (hM : M ≠ 0)
    (hS : ∑ x, w x = M) :
    ∑ x, (a x - ma) * (w x / M) * (b x - mb) =
      (∑ x, a x * b x * w x) / M - mb * ((∑ x, a x * w x) / M) -
        ma * ((∑ x, b x * w x) / M) + ma * mb := by
  have h1 : ∑ x, w x / M = 1 := by rw [← Finset.sum_div, hS, div_self hM]
  calc ∑ x, (a x - ma) * (w x / M) * (b x - mb)
      = ∑ x, ((a x * b x * w x) / M - mb * (a x * w x / M) - ma * (b x * w x / M) +
          ma * mb * (w x / M)) := Finset.sum_congr rfl (fun x _ => by ring)
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, h1, mul_one,
        ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_div]

lemma cov_expand (w : (Fin L → Bool) → ℝ) (hM : massOf w Finset.univ ≠ 0) (i j : Fin L) :
    condCov w Finset.univ i j = ∑ x, (ind (x i) - condE w Finset.univ (fun y => ind (y i))) *
      (w x / massOf w Finset.univ) * (ind (x j) - condE w Finset.univ (fun y => ind (y j))) := by
  rw [sum_cov_expand w (fun x => ind (x i)) (fun x => ind (x j)) _ _ _ hM rfl]
  simp only [condCov, condE]
  ring

lemma condCov_psd (w : (Fin L → Bool) → ℝ) (hw : ∀ x, 0 ≤ w x) :
    (Matrix.of fun i j => condCov w Finset.univ i j).PosSemidef := by
  have hM0 : 0 ≤ massOf w Finset.univ := Finset.sum_nonneg (fun x _ => hw x)
  rcases hM0.eq_or_lt with h0 | hpos
  · have hz : (Matrix.of fun i j => condCov w Finset.univ i j) = 0 := by
      ext i j
      simp [condCov, condE, ← h0]
    rw [hz]
    exact Matrix.PosSemidef.zero
  · have hd : (0 : (Fin L → Bool) → ℝ) ≤ fun x => w x / massOf w Finset.univ :=
      fun x => div_nonneg (hw x) hpos.le
    have h := (Matrix.PosSemidef.diagonal hd).conjTranspose_mul_mul_same
      (Matrix.of fun (x : Fin L → Bool) (i : Fin L) =>
        ind (x i) - condE w Finset.univ (fun y => ind (y i)))
    convert h using 1
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply]
    exact cov_expand w hpos.ne' i j

/-! ## Bounds on conditional means and the diagonal -/

lemma condE_mem (w : (Fin L → Bool) → ℝ) (hw : ∀ x, 0 ≤ w x) (A : Finset (Fin L → Bool))
    (f : (Fin L → Bool) → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    0 ≤ condE w A f ∧ condE w A f ≤ 1 := by
  unfold condE massOf
  have hden : 0 ≤ ∑ x ∈ A, w x := Finset.sum_nonneg (fun x _ => hw x)
  have hnum : 0 ≤ ∑ x ∈ A, f x * w x :=
    Finset.sum_nonneg (fun x _ => mul_nonneg (hf0 x) (hw x))
  have hle : ∑ x ∈ A, f x * w x ≤ ∑ x ∈ A, w x :=
    Finset.sum_le_sum (fun x _ => by nlinarith [hf1 x, hw x])
  exact ⟨div_nonneg hnum hden, div_le_one_of_le₀ hle hden⟩

lemma cChem_diag (ν : Measure ℝ≥0) (k q : Fin L → ℝ) (i : Fin L) :
    cChem ν k q i i = bernCap (pChem ν k q) i := by
  unfold cChem condCov bernCap pChem
  simp only [ind_mul_self]
  ring

/-! ## Theorem 3.1 -/

theorem thm3_1_proved (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (k q : Fin L → ℝ)
    (hk : ∀ i, 0 ≤ k i) (hq : ∀ i, 0 < q i ∧ q i ≤ 1) :
    ∃ S : Matrix (Fin L) (Fin L) ℝ, InFdnn (bernCap (pChem ν k q)) S ∧
      ∀ i j, i ≠ j → S i j = cChem ν k q i j := by
  refine ⟨Matrix.of fun i j => cChem ν k q i j, ?_, fun i j _ => rfl⟩
  unfold InFdnn InKdnn
  refine ⟨⟨condCov_psd (survMass ν k q) (survMass_nonneg ν hk hq), fun i j => ?_⟩,
    fun i => ?_⟩
  · rw [Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      rw [cChem_diag]
      obtain ⟨h0, h1⟩ := condE_mem (survMass ν k q) (survMass_nonneg ν hk hq) Finset.univ
        (fun x => ind (x i)) (fun x => ind_nonneg _) (fun x => ind_le_one _)
      exact mul_nonneg h0 (sub_nonneg.2 h1)
    · exact condCov_nonneg_core ν k q hk hq i j hij Finset.univ (fun _ _ _ => by simp)
  · rw [Matrix.of_apply, cChem_diag]

/-! ## Theorem 3.5(3)(a) -/

set_option linter.unusedVariables false in
theorem thm3_5_l2o_general_proved (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (k q : Fin L → ℝ)
    (hk : ∀ i, 0 ≤ k i) (hq : ∀ i, 0 < q i ∧ q i ≤ 1) (i j : Fin L) (hij : i ≠ j)
    (A : Finset (Fin L → Bool))
    (hA : ∀ x y : Fin L → Bool, (∀ l, l ≠ i → l ≠ j → x l = y l) → (x ∈ A ↔ y ∈ A))
    (hpos : 0 < massOf (survMass ν k q) A) :
    0 ≤ condCov (survMass ν k q) A i j :=
  condCov_nonneg_core ν k q hk hq i j hij A hA

set_option linter.unusedVariables false in
theorem thm3_5_l2o_proved (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (k q : Fin L → ℝ)
    (hk : ∀ i, 0 ≤ k i) (hq : ∀ i, 0 < q i ∧ q i ≤ 1) (i j : Fin L) (hij : i ≠ j) (m₀ : ℕ)
    (hpos : 0 < massOf (survMass ν k q) (atLeast ((Finset.univ.erase i).erase j) m₀)) :
    0 ≤ condCov (survMass ν k q) (atLeast ((Finset.univ.erase i).erase j) m₀) i j := by
  refine condCov_nonneg_core ν k q hk hq i j hij _ (fun x y hxy => ?_)
  have hh : hits x ((Finset.univ.erase i).erase j) = hits y ((Finset.univ.erase i).erase j) := by
    unfold hits
    rw [Finset.filter_congr (fun l hl => by
      rw [hxy l (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl))
        (Finset.ne_of_mem_erase hl)])]
  simp only [atLeast, Finset.mem_filter, Finset.mem_univ, true_and, hh]

end RnaCone
