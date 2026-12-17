-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RnaCone.Defs.Model
public import RnaCone.Defs.Extra
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FunProp

/-!
# Observed-call L2O nonnegativity and Theorem 3.1 with pre-RT background
(paper, Theorems 3.5(3)(b) and 3.4(2)(a))

One engine covers all three statements. Given the dose `d`, the observed calls are independent
across sites with weights `up l d` (call) and `dn l d` (no call); the call probability
`ρ_l(d) = up / (up + dn)` is nondecreasing in `d`. For an event `A` that ignores the sites
`i, j`, summing out sites `i` and `j` factors the conditional moments as `ρ_i ρ_j G`, `ρ_i G`,
`ρ_j G`, with `G(d)` the dose-conditional weight of `A`; the covariance is then a covariance of
two nondecreasing functions of the dose, nonnegative by Chebyshev's association inequality.
-/

@[expose] public section

namespace RnaCone

open MeasureTheory Finset
open scoped NNReal

variable {L : ℕ}

namespace ObsEngine

/-! ## Flipping one site -/

/-- Flip the call of site `i`. -/
def flipAt (i : Fin L) (y : Fin L → Bool) : Fin L → Bool := Function.update y i (!y i)

lemma flipAt_self (i : Fin L) (y : Fin L → Bool) : flipAt i y i = !y i := by
  simp [flipAt]

lemma flipAt_ne {i l : Fin L} (h : l ≠ i) (y : Fin L → Bool) : flipAt i y l = y l := by
  simp [flipAt, Function.update_of_ne h]

lemma flipAt_flipAt (i : Fin L) (y : Fin L → Bool) : flipAt i (flipAt i y) = y := by
  funext l
  by_cases h : l = i
  · subst h
    simp [flipAt_self]
  · simp [flipAt_ne h]

lemma ind_not (b : Bool) : ind (!b) = 1 - ind b := by cases b <;> simp [ind]

lemma ind_mul_self (b : Bool) : ind b * ind b = ind b := by cases b <;> simp [ind]

/-- The weight of all sites but `i`, times a flip-invariant factor `g`. -/
def restW (w : Fin L → Bool → ℝ) (i : Fin L) (g : (Fin L → Bool) → ℝ) (y : Fin L → Bool) : ℝ :=
  g y * ∏ l ∈ univ.erase i, w l (y l)

/-- Summing out one site of a product law over an event that ignores that site. -/
lemma flip_moment (w : Fin L → Bool → ℝ) (i : Fin L) (A : Finset (Fin L → Bool))
    (hA : ∀ y, flipAt i y ∈ A ↔ y ∈ A) (g : (Fin L → Bool) → ℝ)
    (hg : ∀ y, g (flipAt i y) = g y) :
    (w i true + w i false) * ∑ y ∈ A, ind (y i) * g y * ∏ l, w l (y l) =
      w i true * ∑ y ∈ A, g y * ∏ l, w l (y l) := by
  have hRflip : ∀ y, restW w i g (flipAt i y) = restW w i g y := by
    intro y
    simp only [restW, hg]
    congr 1
    refine prod_congr rfl fun l hl => ?_
    rw [flipAt_ne (ne_of_mem_erase hl)]
  have hsplit : ∀ y, g y * ∏ l, w l (y l) = w i (y i) * restW w i g y := by
    intro y
    rw [restW, ← mul_prod_erase univ (fun l => w l (y l)) (mem_univ i)]
    ring
  have hT : ∑ y ∈ A, (1 - ind (y i)) * restW w i g y = ∑ y ∈ A, ind (y i) * restW w i g y := by
    refine sum_nbij' (flipAt i) (flipAt i) ?_ ?_ ?_ ?_ ?_
    · intro y hy
      exact (hA y).2 hy
    · intro y hy
      exact (hA y).2 hy
    · intro y _
      exact flipAt_flipAt i y
    · intro y _
      exact flipAt_flipAt i y
    · intro y _
      rw [hRflip, flipAt_self, ind_not]
  have h1 : ∑ y ∈ A, ind (y i) * g y * ∏ l, w l (y l) =
      w i true * ∑ y ∈ A, ind (y i) * restW w i g y := by
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_assoc, hsplit]
    cases y i <;> simp [ind]
  have h2 : ∑ y ∈ A, g y * ∏ l, w l (y l) =
      w i true * ∑ y ∈ A, ind (y i) * restW w i g y +
        w i false * ∑ y ∈ A, (1 - ind (y i)) * restW w i g y := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [hsplit]
    cases y i <;> simp [ind]
  rw [h1, h2, hT]
  ring

/-! ## The dose-mixed product law -/

/-- The dose-conditional weight of the call vector `y`. -/
noncomputable def wt (up dn : Fin L → ℝ≥0 → ℝ) (d : ℝ≥0) (y : Fin L → Bool) : ℝ :=
  ∏ l, if y l then up l d else dn l d

/-- The dose-mixed weight of the call vector `y`. -/
noncomputable def genMass (ν : Measure ℝ≥0) (up dn : Fin L → ℝ≥0 → ℝ) (y : Fin L → Bool) : ℝ :=
  ∫ d, wt up dn d y ∂ν

/-- The dose-conditional moment `∑_{y ∈ A} h(y) W(d, y)`. -/
noncomputable def phi (up dn : Fin L → ℝ≥0 → ℝ) (A : Finset (Fin L → Bool))
    (h : (Fin L → Bool) → ℝ) (d : ℝ≥0) : ℝ :=
  ∑ y ∈ A, h y * wt up dn d y

/-- The hypotheses of the engine. -/
structure Hyp (up dn : Fin L → ℝ≥0 → ℝ) : Prop where
  mu : ∀ l, Measurable (up l)
  md : ∀ l, Measurable (dn l)
  u0 : ∀ l d, 0 ≤ up l d
  d0 : ∀ l d, 0 ≤ dn l d
  u1 : ∀ l d, up l d ≤ 1
  d1 : ∀ l d, dn l d ≤ 1
  s0 : ∀ l d, 0 < up l d + dn l d
  mono : ∀ l, Monotone fun d => up l d / (up l d + dn l d)

variable {up dn : Fin L → ℝ≥0 → ℝ}

lemma wt_nonneg (h : Hyp up dn) (d : ℝ≥0) (y : Fin L → Bool) : 0 ≤ wt up dn d y :=
  prod_nonneg fun l _ => by
    split_ifs
    exacts [h.u0 l d, h.d0 l d]

lemma wt_le_one (h : Hyp up dn) (d : ℝ≥0) (y : Fin L → Bool) : wt up dn d y ≤ 1 :=
  prod_le_one₀ (fun l _ => by split_ifs; exacts [h.u0 l d, h.d0 l d])
    (fun l _ => by split_ifs; exacts [h.u1 l d, h.d1 l d])

lemma wt_measurable (h : Hyp up dn) (y : Fin L → Bool) : Measurable fun d => wt up dn d y := by
  unfold wt
  refine Finset.measurable_prod (f := fun l d => if y l then up l d else dn l d) _ fun l _ => ?_
  by_cases hy : y l = true
  · simpa [hy] using h.mu l
  · simpa [hy] using h.md l

lemma wt_integrable (h : Hyp up dn) (ν : Measure ℝ≥0) [IsFiniteMeasure ν] (y : Fin L → Bool) :
    Integrable (fun d => wt up dn d y) ν := by
  refine Integrable.of_bound (wt_measurable h y).aestronglyMeasurable 1 (ae_of_all _ fun d => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (wt_nonneg h d y)]
  exact wt_le_one h d y

lemma phi_integrable (h : Hyp up dn) (ν : Measure ℝ≥0) [IsFiniteMeasure ν]
    (A : Finset (Fin L → Bool)) (g : (Fin L → Bool) → ℝ) :
    Integrable (phi up dn A g) ν := by
  show Integrable (fun d => ∑ y ∈ A, g y * wt up dn d y) ν
  exact integrable_finsetSum A fun y _ => (wt_integrable h ν y).const_mul (g y)

lemma sum_eq_integral (h : Hyp up dn) (ν : Measure ℝ≥0) [IsFiniteMeasure ν]
    (A : Finset (Fin L → Bool)) (g : (Fin L → Bool) → ℝ) :
    ∑ y ∈ A, g y * genMass ν up dn y = ∫ d, phi up dn A g d ∂ν := by
  unfold phi genMass
  rw [integral_finsetSum A fun y _ => (wt_integrable h ν y).const_mul (g y)]
  exact sum_congr rfl fun y _ => (integral_const_mul _ _).symm

lemma phi_flip (up dn : Fin L → ℝ≥0 → ℝ) (d : ℝ≥0) (i : Fin L) (A : Finset (Fin L → Bool))
    (hA : ∀ y, flipAt i y ∈ A ↔ y ∈ A) (g : (Fin L → Bool) → ℝ)
    (hg : ∀ y, g (flipAt i y) = g y) :
    (up i d + dn i d) * phi up dn A (fun y => ind (y i) * g y) d = up i d * phi up dn A g d :=
  flip_moment (fun l b => if b then up l d else dn l d) i A hA g hg

lemma eq_ratio {s u F G : ℝ} (hs : 0 < s) (h : s * F = u * G) : F = u / s * G := by
  rw [div_mul_eq_mul_div, eq_div_iff hs.ne']
  linarith [h, mul_comm s F]

/-! ## Chebyshev's association inequality -/

lemma cheb (ν : Measure ℝ≥0) [IsFiniteMeasure ν] (G Fi Fj Fij ρi ρj : ℝ≥0 → ℝ)
    (hG : ∀ d, 0 ≤ G d) (hFi : ∀ d, Fi d = ρi d * G d) (hFj : ∀ d, Fj d = ρj d * G d)
    (hFij : ∀ d, Fij d = ρi d * ρj d * G d) (hmi : Monotone ρi) (hmj : Monotone ρj)
    (iG : Integrable G ν) (iFi : Integrable Fi ν) (iFj : Integrable Fj ν)
    (iFij : Integrable Fij ν) :
    (∫ d, Fi d ∂ν) * (∫ d, Fj d ∂ν) ≤ (∫ d, G d ∂ν) * (∫ d, Fij d ∂ν) := by
  have hpt : ∀ z : ℝ≥0 × ℝ≥0,
      0 ≤ Fij z.1 * G z.2 + G z.1 * Fij z.2 - Fi z.1 * Fj z.2 - Fj z.1 * Fi z.2 := by
    intro z
    have key : Fij z.1 * G z.2 + G z.1 * Fij z.2 - Fi z.1 * Fj z.2 - Fj z.1 * Fi z.2 =
        G z.1 * G z.2 * ((ρi z.1 - ρi z.2) * (ρj z.1 - ρj z.2)) := by
      rw [hFi z.1, hFi z.2, hFj z.1, hFj z.2, hFij z.1, hFij z.2]
      ring
    rw [key]
    refine mul_nonneg (mul_nonneg (hG _) (hG _)) ?_
    rcases le_total z.1 z.2 with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hmi h)) (sub_nonpos.2 (hmj h))
    · exact mul_nonneg (sub_nonneg.2 (hmi h)) (sub_nonneg.2 (hmj h))
  have hint : ∫ z, (Fij z.1 * G z.2 + G z.1 * Fij z.2 - Fi z.1 * Fj z.2 - Fj z.1 * Fi z.2)
      ∂(ν.prod ν) = (∫ d, Fij d ∂ν) * (∫ d, G d ∂ν) + (∫ d, G d ∂ν) * (∫ d, Fij d ∂ν) -
        (∫ d, Fi d ∂ν) * (∫ d, Fj d ∂ν) - (∫ d, Fj d ∂ν) * (∫ d, Fi d ∂ν) := by
    rw [integral_sub, integral_sub, integral_add, integral_prod_mul Fij G,
      integral_prod_mul G Fij, integral_prod_mul Fi Fj, integral_prod_mul Fj Fi]
    all_goals first
      | exact iFij.mul_prod iG
      | exact iG.mul_prod iFij
      | exact iFi.mul_prod iFj
      | exact iFj.mul_prod iFi
      | exact (iFij.mul_prod iG).add (iG.mul_prod iFij)
      | exact ((iFij.mul_prod iG).add (iG.mul_prod iFij)).sub (iFi.mul_prod iFj)
  have h0 : 0 ≤ ∫ z, (Fij z.1 * G z.2 + G z.1 * Fij z.2 - Fi z.1 * Fj z.2 - Fj z.1 * Fi z.2)
      ∂(ν.prod ν) := integral_nonneg fun z => hpt z
  rw [hint] at h0
  linarith [mul_comm (∫ d, Fij d ∂ν) (∫ d, G d ∂ν), mul_comm (∫ d, Fj d ∂ν) (∫ d, Fi d ∂ν)]

lemma cov_nonneg_of (M Si Sj Sij : ℝ) (hM : 0 ≤ M) (h : Si * Sj ≤ M * Sij) :
    0 ≤ Sij / M - Si / M * (Sj / M) := by
  rcases hM.eq_or_lt with h0 | h0
  · simp [← h0]
  · have e : Sij / M - Si / M * (Sj / M) = (M * Sij - Si * Sj) / M ^ 2 := by
      field_simp
    rw [e]
    exact div_nonneg (by linarith) (sq_nonneg _)

/-- The engine: conditioning on an event that ignores sites `i, j` leaves their covariance
nonnegative. -/
theorem engine (h : Hyp up dn) (ν : Measure ℝ≥0) [IsFiniteMeasure ν] (i j : Fin L) (hij : i ≠ j)
    (A : Finset (Fin L → Bool)) (hAi : ∀ y, flipAt i y ∈ A ↔ y ∈ A)
    (hAj : ∀ y, flipAt j y ∈ A ↔ y ∈ A) :
    0 ≤ condCov (genMass ν up dn) A i j := by
  have hM0 : 0 ≤ massOf (genMass ν up dn) A :=
    sum_nonneg fun y _ => integral_nonneg fun d => wt_nonneg h d y
  have hMint : massOf (genMass ν up dn) A = ∫ d, phi up dn A (fun _ => 1) d ∂ν := by
    rw [← sum_eq_integral h ν A]
    simp [massOf]
  have hSi : ∑ x ∈ A, ind (x i) * genMass ν up dn x =
      ∫ d, phi up dn A (fun x => ind (x i)) d ∂ν := sum_eq_integral h ν A _
  have hSj : ∑ x ∈ A, ind (x j) * genMass ν up dn x =
      ∫ d, phi up dn A (fun x => ind (x j)) d ∂ν := sum_eq_integral h ν A _
  have hSij : ∑ x ∈ A, ind (x i) * ind (x j) * genMass ν up dn x =
      ∫ d, phi up dn A (fun x => ind (x i) * ind (x j)) d ∂ν := sum_eq_integral h ν A _
  have hFi : ∀ d, phi up dn A (fun x => ind (x i)) d =
      up i d / (up i d + dn i d) * phi up dn A (fun _ => 1) d := by
    intro d
    have hf := phi_flip up dn d i A hAi (fun _ => 1) (fun _ => rfl)
    simp only [mul_one] at hf
    exact eq_ratio (h.s0 i d) hf
  have hFj : ∀ d, phi up dn A (fun x => ind (x j)) d =
      up j d / (up j d + dn j d) * phi up dn A (fun _ => 1) d := by
    intro d
    have hf := phi_flip up dn d j A hAj (fun _ => 1) (fun _ => rfl)
    simp only [mul_one] at hf
    exact eq_ratio (h.s0 j d) hf
  have hFij : ∀ d, phi up dn A (fun x => ind (x i) * ind (x j)) d =
      up i d / (up i d + dn i d) * (up j d / (up j d + dn j d)) *
        phi up dn A (fun _ => 1) d := by
    intro d
    have hf := phi_flip up dn d i A hAi (fun x => ind (x j))
      (fun y => by rw [flipAt_ne (Ne.symm hij)])
    rw [eq_ratio (h.s0 i d) hf, hFj d]
    ring
  have key := cheb ν (phi up dn A (fun _ => 1)) (phi up dn A (fun x => ind (x i)))
    (phi up dn A (fun x => ind (x j))) (phi up dn A (fun x => ind (x i) * ind (x j)))
    (fun d => up i d / (up i d + dn i d)) (fun d => up j d / (up j d + dn j d))
    (fun d => sum_nonneg fun y _ => by simpa using wt_nonneg h d y) hFi hFj hFij
    (h.mono i) (h.mono j) (phi_integrable h ν A _) (phi_integrable h ν A _)
    (phi_integrable h ν A _) (phi_integrable h ν A _)
  rw [← hMint, ← hSi, ← hSj, ← hSij] at key
  exact cov_nonneg_of _ _ _ _ hM0 key

/-! ## The covariance matrix is positive semidefinite -/

/-- The centred call `ind (y i) - E[ind (X i) | A]`. -/
noncomputable def cvec (m : (Fin L → Bool) → ℝ) (A : Finset (Fin L → Bool)) (y : Fin L → Bool)
    (i : Fin L) : ℝ :=
  ind (y i) - condE m A (fun z => ind (z i))

lemma cov_expand (m : (Fin L → Bool) → ℝ) (A : Finset (Fin L → Bool)) (i j : Fin L) :
    ∑ y ∈ A, m y / massOf m A * (cvec m A y i * cvec m A y j) = condCov m A i j := by
  by_cases hM : massOf m A = 0
  · simp [cvec, condCov, condE, hM]
  · have hPi : condE m A (fun z => ind (z i)) =
        (∑ y ∈ A, ind (y i) * m y) / massOf m A := rfl
    have hPj : condE m A (fun z => ind (z j)) =
        (∑ y ∈ A, ind (y j) * m y) / massOf m A := rfl
    have hPij : condE m A (fun z => ind (z i) * ind (z j)) =
        (∑ y ∈ A, ind (y i) * ind (y j) * m y) / massOf m A := rfl
    have hone : (∑ y ∈ A, m y) / massOf m A = 1 := div_self hM
    unfold cvec condCov
    calc ∑ y ∈ A, m y / massOf m A * ((ind (y i) - condE m A (fun z => ind (z i))) *
          (ind (y j) - condE m A (fun z => ind (z j))))
        = ∑ y ∈ A, (ind (y i) * ind (y j) * m y / massOf m A -
            condE m A (fun z => ind (z j)) * (ind (y i) * m y / massOf m A) -
            condE m A (fun z => ind (z i)) * (ind (y j) * m y / massOf m A) +
            condE m A (fun z => ind (z i)) * condE m A (fun z => ind (z j)) *
              (m y / massOf m A)) := sum_congr rfl fun y _ => by ring
      _ = (∑ y ∈ A, ind (y i) * ind (y j) * m y) / massOf m A -
            condE m A (fun z => ind (z j)) * ((∑ y ∈ A, ind (y i) * m y) / massOf m A) -
            condE m A (fun z => ind (z i)) * ((∑ y ∈ A, ind (y j) * m y) / massOf m A) +
            condE m A (fun z => ind (z i)) * condE m A (fun z => ind (z j)) *
              ((∑ y ∈ A, m y) / massOf m A) := by
        simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_div]
      _ = _ := by
        rw [hone, ← hPi, ← hPj, ← hPij]
        ring

lemma cov_psd (m : (Fin L → Bool) → ℝ) (hm : ∀ y, 0 ≤ m y) :
    (Matrix.of fun i j => condCov m univ i j).PosSemidef := by
  have hM0 : 0 ≤ massOf m univ := sum_nonneg fun y _ => hm y
  have hS : (Matrix.of fun i j => condCov m univ i j) =
      ∑ y, (m y / massOf m univ) • Matrix.vecMulVec (cvec m univ y) (star (cvec m univ y)) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      star_trivial, smul_eq_mul]
    exact (cov_expand m univ i j).symm
  rw [hS]
  exact Matrix.posSemidef_sum _ fun y _ =>
    (Matrix.posSemidef_vecMulVec_self_star _).smul (div_nonneg (hm y) hM0)

lemma cov_diag (m : (Fin L → Bool) → ℝ) (A : Finset (Fin L → Bool)) (i : Fin L) :
    condCov m A i i =
      condE m A (fun y => ind (y i)) * (1 - condE m A (fun y => ind (y i))) := by
  unfold condCov
  rw [show (fun x : Fin L → Bool => ind (x i) * ind (x i)) = fun x => ind (x i) from
    funext fun x => ind_mul_self _]
  ring

/-! ## The exponential factor -/

lemma expE_le_one {c : ℝ} (hc : 0 ≤ c) (d : ℝ≥0) : Real.exp (-(c * d)) ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc (NNReal.coe_nonneg d)))

lemma expE_anti {c : ℝ} (hc : 0 ≤ c) {d₁ d₂ : ℝ≥0} (h : d₁ ≤ d₂) :
    Real.exp (-(c * d₂)) ≤ Real.exp (-(c * d₁)) :=
  Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr h) hc))

/-! ## The pre-RT regime -/

/-- Pre-RT call weight. -/
noncomputable def preUp (k q e : Fin L → ℝ) (l : Fin L) (d : ℝ≥0) : ℝ :=
  q l * (1 - (1 - e l) * Real.exp (-(k l * d)))

/-- Pre-RT no-call weight. -/
noncomputable def preDn (k _q e : Fin L → ℝ) (l : Fin L) (d : ℝ≥0) : ℝ :=
  (1 - e l) * Real.exp (-(k l * d))

lemma pre_eq (ν : Measure ℝ≥0) (k q e : Fin L → ℝ) :
    obsPreMass ν k q e = genMass ν (preUp k q e) (preDn k q e) := rfl

lemma pre_s0 (k q e : Fin L → ℝ) (_hk : ∀ i, 0 ≤ k i) (hq : ∀ i, 0 < q i ∧ q i ≤ 1)
    (he : ∀ i, 0 ≤ e i ∧ e i ≤ 1) (l : Fin L) (d : ℝ≥0) :
    0 < preUp k q e l d + preDn k q e l d := by
  have h0 := Real.exp_pos (-(k l * d))
  obtain ⟨hq0, hq1⟩ := hq l
  obtain ⟨he0, he1⟩ := he l
  unfold preUp preDn
  have ht0 : 0 ≤ (1 - e l) * Real.exp (-(k l * d)) := mul_nonneg (by linarith) h0.le
  nlinarith [mul_nonneg (sub_nonneg.2 hq1) ht0]

lemma pre_hyp (k q e : Fin L → ℝ) (hk : ∀ i, 0 ≤ k i) (hq : ∀ i, 0 < q i ∧ q i ≤ 1)
    (he : ∀ i, 0 ≤ e i ∧ e i ≤ 1) : Hyp (preUp k q e) (preDn k q e) where
  mu l := by unfold preUp; fun_prop
  md l := by unfold preDn; fun_prop
  u0 l d := by
    have h0 := Real.exp_pos (-(k l * d))
    have h1 := expE_le_one (hk l) d
    obtain ⟨hq0, hq1⟩ := hq l
    obtain ⟨he0, he1⟩ := he l
    unfold preUp
    exact mul_nonneg hq0.le (by nlinarith)
  d0 l d := by
    have h0 := Real.exp_pos (-(k l * d))
    obtain ⟨he0, he1⟩ := he l
    unfold preDn
    exact mul_nonneg (by linarith) h0.le
  u1 l d := by
    have h0 := Real.exp_pos (-(k l * d))
    have h1 := expE_le_one (hk l) d
    obtain ⟨hq0, hq1⟩ := hq l
    obtain ⟨he0, he1⟩ := he l
    unfold preUp
    have ht0 : 0 ≤ (1 - e l) * Real.exp (-(k l * d)) := mul_nonneg (by linarith) h0.le
    have ht1 : (1 - e l) * Real.exp (-(k l * d)) ≤ 1 := by nlinarith
    nlinarith
  d1 l d := by
    have h0 := Real.exp_pos (-(k l * d))
    have h1 := expE_le_one (hk l) d
    obtain ⟨he0, he1⟩ := he l
    unfold preDn
    nlinarith
  s0 := pre_s0 k q e hk hq he
  mono l := by
    intro d₁ d₂ hd
    have hE := expE_anti (hk l) hd
    obtain ⟨hq0, hq1⟩ := hq l
    obtain ⟨he0, he1⟩ := he l
    have hs := pre_s0 k q e hk hq he l
    simp only
    rw [div_le_div_iff₀ (hs d₁) (hs d₂)]
    unfold preUp preDn
    have hid : q l * (1 - (1 - e l) * Real.exp (-(k l * d₂))) *
          (q l * (1 - (1 - e l) * Real.exp (-(k l * d₁))) +
            (1 - e l) * Real.exp (-(k l * d₁))) -
        q l * (1 - (1 - e l) * Real.exp (-(k l * d₁))) *
          (q l * (1 - (1 - e l) * Real.exp (-(k l * d₂))) +
            (1 - e l) * Real.exp (-(k l * d₂))) =
        q l * ((1 - e l) * (Real.exp (-(k l * d₁)) - Real.exp (-(k l * d₂)))) := by ring
    have hnn : 0 ≤ q l * ((1 - e l) * (Real.exp (-(k l * d₁)) - Real.exp (-(k l * d₂)))) :=
      mul_nonneg hq0.le (mul_nonneg (by linarith) (by linarith))
    linarith

/-! ## The post-RT regime -/

/-- Post-RT call weight. -/
noncomputable def postUp (k q e : Fin L → ℝ) (l : Fin L) (d : ℝ≥0) : ℝ :=
  q l * adductProb k l d + (1 - adductProb k l d) * e l

/-- Post-RT no-call weight. -/
noncomputable def postDn (k _q e : Fin L → ℝ) (l : Fin L) (d : ℝ≥0) : ℝ :=
  (1 - adductProb k l d) * (1 - e l)

lemma post_eq (ν : Measure ℝ≥0) (k q e : Fin L → ℝ) :
    obsPostMass ν k q e = genMass ν (postUp k q e) (postDn k q e) := rfl

lemma post_s0 (k q e : Fin L → ℝ) (hk : ∀ i, 0 ≤ k i) (hq : ∀ i, 0 < q i ∧ q i ≤ 1)
    (he : ∀ i, 0 ≤ e i ∧ e i ≤ 1) (l : Fin L) (d : ℝ≥0) :
    0 < postUp k q e l d + postDn k q e l d := by
  have h0 := Real.exp_pos (-(k l * d))
  have h1 := expE_le_one (hk l) d
  obtain ⟨hq0, hq1⟩ := hq l
  obtain ⟨he0, he1⟩ := he l
  unfold postUp postDn adductProb
  nlinarith [mul_nonneg (sub_nonneg.2 hq1) h0.le]

lemma post_hyp (k q e : Fin L → ℝ) (hk : ∀ i, 0 ≤ k i) (hq : ∀ i, 0 < q i ∧ q i ≤ 1)
    (he : ∀ i, 0 ≤ e i ∧ e i ≤ 1) : Hyp (postUp k q e) (postDn k q e) where
  mu l := by unfold postUp adductProb; fun_prop
  md l := by unfold postDn adductProb; fun_prop
  u0 l d := by
    have h0 := Real.exp_pos (-(k l * d))
    have h1 := expE_le_one (hk l) d
    obtain ⟨hq0, hq1⟩ := hq l
    obtain ⟨he0, he1⟩ := he l
    unfold postUp adductProb
    nlinarith [mul_nonneg hq0.le (sub_nonneg.2 h1), mul_nonneg h0.le he0]
  d0 l d := by
    have h0 := Real.exp_pos (-(k l * d))
    obtain ⟨he0, he1⟩ := he l
    unfold postDn adductProb
    nlinarith [mul_nonneg h0.le (sub_nonneg.2 he1)]
  u1 l d := by
    have h0 := Real.exp_pos (-(k l * d))
    have h1 := expE_le_one (hk l) d
    obtain ⟨hq0, hq1⟩ := hq l
    obtain ⟨he0, he1⟩ := he l
    unfold postUp adductProb
    nlinarith [mul_nonneg (sub_nonneg.2 hq1) (sub_nonneg.2 h1),
      mul_nonneg h0.le (sub_nonneg.2 he1)]
  d1 l d := by
    have h0 := Real.exp_pos (-(k l * d))
    have h1 := expE_le_one (hk l) d
    obtain ⟨he0, he1⟩ := he l
    unfold postDn adductProb
    nlinarith [mul_nonneg h0.le he0]
  s0 := post_s0 k q e hk hq he
  mono l := by
    intro d₁ d₂ hd
    have hE := expE_anti (hk l) hd
    obtain ⟨hq0, hq1⟩ := hq l
    obtain ⟨he0, he1⟩ := he l
    have hs := post_s0 k q e hk hq he l
    simp only
    rw [div_le_div_iff₀ (hs d₁) (hs d₂)]
    unfold postUp postDn adductProb
    have hid : (q l * (1 - Real.exp (-(k l * d₂))) + (1 - (1 - Real.exp (-(k l * d₂)))) * e l) *
          (q l * (1 - Real.exp (-(k l * d₁))) + (1 - (1 - Real.exp (-(k l * d₁)))) * e l +
            (1 - (1 - Real.exp (-(k l * d₁)))) * (1 - e l)) -
        (q l * (1 - Real.exp (-(k l * d₁))) + (1 - (1 - Real.exp (-(k l * d₁)))) * e l) *
          (q l * (1 - Real.exp (-(k l * d₂))) + (1 - (1 - Real.exp (-(k l * d₂)))) * e l +
            (1 - (1 - Real.exp (-(k l * d₂)))) * (1 - e l)) =
        q l * ((1 - e l) * (Real.exp (-(k l * d₁)) - Real.exp (-(k l * d₂)))) := by ring
    have hnn : 0 ≤ q l * ((1 - e l) * (Real.exp (-(k l * d₁)) - Real.exp (-(k l * d₂)))) :=
      mul_nonneg hq0.le (mul_nonneg (by linarith) (by linarith))
    linarith

/-- The event ignores sites `i, j`, so it is invariant under flipping either of them. -/
lemma flip_inv_i {i j : Fin L} {A : Finset (Fin L → Bool)}
    (hA : ∀ x y : Fin L → Bool, (∀ l, l ≠ i → l ≠ j → x l = y l) → (x ∈ A ↔ y ∈ A)) :
    ∀ y, flipAt i y ∈ A ↔ y ∈ A :=
  fun y => hA (flipAt i y) y fun _ hli _ => flipAt_ne hli y

lemma flip_inv_j {i j : Fin L} {A : Finset (Fin L → Bool)}
    (hA : ∀ x y : Fin L → Bool, (∀ l, l ≠ i → l ≠ j → x l = y l) → (x ∈ A ↔ y ∈ A)) :
    ∀ y, flipAt j y ∈ A ↔ y ∈ A :=
  fun y => hA (flipAt j y) y fun _ _ hlj => flipAt_ne hlj y

end ObsEngine

open ObsEngine

/-- Theorem 3.5(3)(b), pre-RT regime: L2O nonnegativity for the observed calls. -/
theorem thm3_5_l2o_observed_pre_proved (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    (k q e : Fin L → ℝ)
    (hk : ∀ i, 0 ≤ k i) (hq : ∀ i, 0 < q i ∧ q i ≤ 1) (he : ∀ i, 0 ≤ e i ∧ e i ≤ 1)
    (i j : Fin L) (hij : i ≠ j) (A : Finset (Fin L → Bool))
    (hA : ∀ x y : Fin L → Bool, (∀ l, l ≠ i → l ≠ j → x l = y l) → (x ∈ A ↔ y ∈ A))
    (hpos : 0 < massOf (obsPreMass ν k q e) A) :
    0 ≤ condCov (obsPreMass ν k q e) A i j := by
  rw [pre_eq]
  exact engine (pre_hyp k q e hk hq he) ν i j hij A (flip_inv_i hA) (flip_inv_j hA)

/-- Theorem 3.5(3)(b), post-RT regime: L2O nonnegativity for the observed calls. -/
theorem thm3_5_l2o_observed_post_proved (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    (k q e : Fin L → ℝ)
    (hk : ∀ i, 0 ≤ k i) (hq : ∀ i, 0 < q i ∧ q i ≤ 1) (he : ∀ i, 0 ≤ e i ∧ e i ≤ 1)
    (i j : Fin L) (hij : i ≠ j) (A : Finset (Fin L → Bool))
    (hA : ∀ x y : Fin L → Bool, (∀ l, l ≠ i → l ≠ j → x l = y l) → (x ∈ A ↔ y ∈ A))
    (hpos : 0 < massOf (obsPostMass ν k q e) A) :
    0 ≤ condCov (obsPostMass ν k q e) A i j := by
  rw [post_eq]
  exact engine (post_hyp k q e hk hq he) ν i j hij A (flip_inv_i hA) (flip_inv_j hA)

/-- Theorem 3.4(2)(a): with pre-RT background errors independent across sites, Theorem 3.1 holds
on the observed calls. -/
theorem thm3_4_pre_rt_independent_proved (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    (k q e : Fin L → ℝ)
    (hk : ∀ i, 0 ≤ k i) (hq : ∀ i, 0 < q i ∧ q i ≤ 1) (he : ∀ i, 0 ≤ e i ∧ e i ≤ 1) :
    ∃ S : Matrix (Fin L) (Fin L) ℝ,
      InFdnn (bernCap fun i => condE (obsPreMass ν k q e) Finset.univ fun y => ind (y i)) S ∧
        ∀ i j, i ≠ j → S i j = condCov (obsPreMass ν k q e) Finset.univ i j := by
  have hH := pre_hyp k q e hk hq he
  have hm : ∀ y, 0 ≤ obsPreMass ν k q e y := fun y => by
    rw [pre_eq]
    exact integral_nonneg fun d => wt_nonneg hH d y
  have hpsd := cov_psd (obsPreMass ν k q e) hm
  refine ⟨Matrix.of fun i j => condCov (obsPreMass ν k q e) univ i j,
    ⟨⟨hpsd, fun i j => ?_⟩, fun i => ?_⟩, fun i j _ => rfl⟩
  · by_cases hij : i = j
    · subst hij
      exact hpsd.diag_nonneg
    · simp only [Matrix.of_apply]
      rw [pre_eq]
      exact engine hH ν i j hij univ (fun _ => by simp) (fun _ => by simp)
  · simp only [Matrix.of_apply, bernCap]
    exact (cov_diag _ _ i).le

end RnaCone
