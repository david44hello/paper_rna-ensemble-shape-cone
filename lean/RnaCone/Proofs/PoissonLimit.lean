-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RnaCone.Proofs.PoissonBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace RnaCone
open Finset
variable {L : ℕ}
namespace Counts

def quotient (a b c : ℝ) := (a - b*c) / a^2

lemma quotient_close (a b c ε : ℝ) (ha : 0 < a) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y z : ℝ, |x-a| < δ → |y-b| < δ → |z-c| < δ →
      0 < x ∧ |quotient x y z - quotient a b c| ≤ ε := by
  let f := fun t : ℝ × ℝ × ℝ => quotient t.1 t.2.1 t.2.2
  have hc : ContinuousAt f (a,b,c) := by
    unfold f quotient
    fun_prop (disch := exact pow_ne_zero _ ha.ne')
  obtain ⟨δ, hδ, hh⟩ := Metric.continuousAt_iff.mp hc ε hε
  refine ⟨min δ a, lt_min hδ ha, ?_⟩
  intro x y z hx hy hz
  have hxyz : dist (x,y,z) (a,b,c) < δ := by
    simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff]
    exact ⟨(lt_min_iff.mp hx).1, (lt_min_iff.mp hy).1, (lt_min_iff.mp hz).1⟩
  have h := (hh hxyz).le
  rw [Real.dist_eq] at h
  exact ⟨by linarith [(abs_lt.mp (lt_min_iff.mp hx).2).1], h⟩

lemma scaled_cov (p : Fin L → ℝ) (i j : Fin L) (hij : i ≠ j) (hi : 0 < p i) (hj : 0 < p j)
    (d : ℝ) (hd : 0 < d) (hm : 0 < massOf (prodBern p) (atLeast univ 2) / d^2) :
    condCov (prodBern p) (atLeast univ 2) i j * d^2 / (p i * p j) =
    quotient (massOf (prodBern p) (atLeast univ 2) / d^2)
      (massOf (prodBern p) (atLeast (univ.erase i) 1) / d)
      (massOf (prodBern p) (atLeast (univ.erase j) 1) / d) := by
  have hm' := (div_pos_iff_of_pos_right (pow_pos hd 2)).mp hm
  rw [thm3_5_formula_proved p i j hij hm', quotient]
  field_simp

lemma poisson_positive (lam : ℝ) (hl : 0 < lam) : 0 < 1 - (1 + lam) * Real.exp (-lam) := by
  rw [Real.exp_neg, ← div_eq_mul_inv]
  exact sub_pos.mpr ((div_lt_one (Real.exp_pos _)).mpr (by linarith [Real.add_one_lt_exp hl.ne']))

end Counts
open Counts

theorem thm3_5_poisson_limit_proved (lam : ℝ) (hlam : 0 < lam) (ε : ℝ) (hε : 0 < ε) :
    Real.exp (-lam) * (1 - lam - Real.exp (-lam)) / (1 - (1 + lam) * Real.exp (-lam)) ^ 2 < 0 ∧
    ∃ η : ℝ, 0 < η ∧ ∀ (n : ℕ) (p : Fin n → ℝ), (∀ l, 0 < p l ∧ p l ≤ η) → ∑ l, p l = lam →
      ∀ i j : Fin n, i ≠ j →
        |condCov (prodBern p) (atLeast Finset.univ 2) i j / (p i * p j) -
          Real.exp (-lam) * (1 - lam - Real.exp (-lam)) /
            (1 - (1 + lam) * Real.exp (-lam)) ^ 2| ≤ ε := by
  have hpos := poisson_positive lam hlam
  constructor
  · exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (Real.exp_pos _) (sub_neg.mpr (Real.one_sub_lt_exp_neg hlam.ne')))
      (pow_pos hpos 2)
  obtain ⟨δ,hδ,hclose⟩ := quotient_close _ (1 - Real.exp (-lam)) (1 - Real.exp (-lam))
    ε hpos hε
  let K := (1 + lam) * (2 + lam)
  have hk : 0 < K := by unfold K; positivity
  let η := min 1 (δ / (2*K))
  have he : 0 < η := lt_min zero_lt_one (by positivity)
  have he1 : η ≤ 1 := min_le_left _ _
  have hb : η * (2*K) ≤ δ :=
    (le_div_iff₀ (by positivity : 0 < 2*K)).mp (min_le_right _ _)
  have ha : (2+lam) * η * lam < δ := by
    unfold K at hb
    linarith only [hb, he, mul_pos he hlam, mul_pos he (pow_pos hlam 2)]
  have hc : η * (1+lam) < δ := by
    unfold K at hb
    linarith only [hb, he, mul_pos he hlam, mul_pos he (pow_pos hlam 2)]
  refine ⟨η, he, ?_⟩
  intro n p hp hs i j hij
  have hsite (k) := (one_site_error p η hp he1 lam hs k).trans_lt hc
  obtain ⟨hm, h⟩ := hclose _ _ _ ((mass_error p η hp he1 lam hs).trans_lt ha) (hsite i) (hsite j)
  have hcov := scaled_cov p i j hij (hp i).1 (hp j).1 1 zero_lt_one (by simpa using hm)
  simp only [one_pow, mul_one, div_one] at hcov
  rw [hcov, show Real.exp (-lam) * (1 - lam - Real.exp (-lam)) /
      (1 - (1 + lam) * Real.exp (-lam)) ^ 2 =
      quotient (1 - (1 + lam) * Real.exp (-lam)) (1 - Real.exp (-lam)) (1 - Real.exp (-lam))
      by unfold quotient; ring]
  exact h

end RnaCone
