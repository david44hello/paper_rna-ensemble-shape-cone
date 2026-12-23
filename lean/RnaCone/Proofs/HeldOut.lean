-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RnaCone.Defs
public import Mathlib.Probability.IdentDistrib
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Probability.StrongLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Theorem 3.9, last paragraph: moments on held-out reads

The mean of a plug-in third central moment over `n` independent reads is `(n - 1)(n - 2) / n²` times the third central moment, and
`(n - 1) / n` for a covariance. Blocks and weights that are chosen on other, independent reads change nothing. The plug-in moments and
the survival ratios converge almost surely.
-/

public section

namespace RnaCone

open Finset

variable {L n : ℕ}

/-- The mean of a function of `n` independent reads. -/
private def readsMean (π : (Fin L → Bool) → ℝ) (F : (Fin n → Fin L → Bool) → ℝ) : ℝ := ∑ X, readsLaw π X * F X

private lemma readsMean_add (π : (Fin L → Bool) → ℝ) (F G : (Fin n → Fin L → Bool) → ℝ) :
    readsMean π (fun X => F X + G X) = readsMean π F + readsMean π G := by
  simp only [readsMean, mul_add, sum_add_distrib]

private lemma readsMean_const_mul (π : (Fin L → Bool) → ℝ) (c : ℝ) (F : (Fin n → Fin L → Bool) → ℝ) :
    readsMean π (fun X => c * F X) = c * readsMean π F := by
  simp only [readsMean, mul_sum]
  exact sum_congr rfl fun X _ => by ring

private lemma readsMean_sum (π : (Fin L → Bool) → ℝ) {ι : Type*} (s : Finset ι) (F : ι → (Fin n → Fin L → Bool) → ℝ) :
    readsMean π (fun X => ∑ a ∈ s, F a X) = ∑ a ∈ s, readsMean π (F a) := by
  simp only [readsMean, mul_sum]
  exact sum_comm

/-- Independence: the mean of a product with one factor for each read. -/
private lemma readsMean_prod (π : (Fin L → Bool) → ℝ) (g : Fin n → (Fin L → Bool) → ℝ) :
    readsMean π (fun X => ∏ r, g r (X r)) = ∏ r, ∑ x, π x * g r x := by
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun X _ => by rw [readsLaw, prod_mul_distrib]

private lemma readsMean_one (π : (Fin L → Bool) → ℝ) (h1 : ∑ x, π x = 1) : readsMean (n := n) π (fun _ => 1) = 1 := by
  simpa [h1] using readsMean_prod (n := n) π fun _ _ => 1

/-- Three centered functions of the reads `r`, `s`, `t` have a mean only if the three reads are the same. -/
private lemma readsMean_three (π : (Fin L → Bool) → ℝ) (h1 : ∑ x, π x = 1) (a b c : (Fin L → Bool) → ℝ) (ha : ∑ x, π x * a x = 0)
    (hb : ∑ x, π x * b x = 0) (hc : ∑ x, π x * c x = 0) (r s t : Fin n) :
    readsMean π (fun X => a (X r) * b (X s) * c (X t)) = if r = s ∧ s = t then ∑ x, π x * (a x * b x * c x) else 0 := by
  let g : Fin n → (Fin L → Bool) → ℝ := fun u x => (if u = r then a x else 1) * (if u = s then b x else 1) * (if u = t then c x else 1)
  have hg : (fun X : Fin n → Fin L → Bool => a (X r) * b (X s) * c (X t)) = fun X => ∏ u, g u (X u) := by
    funext X
    simp only [g, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true]
  rw [hg, readsMean_prod]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [prod_eq_single r (fun u _ hu => by simp [g, hu, h1]) (by simp)]
    simp [g]
  · by_cases hrs : r = s
    · subst hrs
      have hrt : t ≠ r := fun e => h ⟨rfl, e.symm⟩
      exact prod_eq_zero (mem_univ t) (by simpa [g, hrt] using hc)
    · by_cases hrt : r = t
      · subst hrt
        exact prod_eq_zero (mem_univ s) (by simpa [g, Ne.symm hrs] using hb)
      · exact prod_eq_zero (mem_univ r) (by simpa [g, hrs, hrt] using ha)

private lemma readsMean_two (π : (Fin L → Bool) → ℝ) (h1 : ∑ x, π x = 1) (a b : (Fin L → Bool) → ℝ) (ha : ∑ x, π x * a x = 0)
    (r s : Fin n) :
    readsMean π (fun X => a (X r) * b (X s)) = if r = s then ∑ x, π x * (a x * b x) else 0 := by
  let g : Fin n → (Fin L → Bool) → ℝ := fun u x => (if u = r then a x else 1) * (if u = s then b x else 1)
  have hg : (fun X : Fin n → Fin L → Bool => a (X r) * b (X s)) = fun X => ∏ u, g u (X u) := by
    funext X
    simp only [g, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true]
  rw [hg, readsMean_prod]
  split_ifs with h
  · subst h
    rw [prod_eq_single r (fun u _ hu => by simp [g, hu, h1]) (by simp)]
    simp [g]
  · exact prod_eq_zero (mem_univ r) (by simpa [g, h] using ha)

/-- Centering the calls at their true means does not change a deviation from the average. -/
private lemma dev_eq (hn : 0 < n) (X : Fin n → Fin L → Bool) (f : (Fin L → Bool) → ℝ) (c : ℝ) (r : Fin n) :
    f (X r) - plugMean X f = (f (X r) - c) - (∑ s, (f (X s) - c)) / n := by
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [plugMean, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

private lemma expand_three (a b c : Fin n → ℝ) (hn : 0 < n) :
    (∑ r, (a r - (∑ s, a s) / n) * (b r - (∑ s, b s) / n) * (c r - (∑ s, c s) / n)) / n =
      1 / n * (∑ r, a r * b r * c r) + -(1 / n ^ 2) * (∑ r, ∑ s, a r * (b s * c s)) + -(1 / n ^ 2) * (∑ r, ∑ s, b r * (a s * c s)) +
        -(1 / n ^ 2) * (∑ r, ∑ s, c r * (a s * b s)) + 2 / n ^ 3 * ∑ r, ∑ s, ∑ t, a r * b s * c t := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  set A := ∑ s, a s with hA
  set B := ∑ s, b s with hB
  set C := ∑ s, c s with hC
  have e3 : ∑ r, ∑ s, ∑ t, a r * b s * c t = A * B * C := by
    simp only [← mul_sum, ← sum_mul, A, B, C]
  have e (u v w : Fin n → ℝ) : ∑ r, ∑ s, u r * (v s * w s) = (∑ r, u r) * ∑ s, v s * w s := by rw [sum_mul_sum]
  have h (r) : (a r - A / n) * (b r - B / n) * (c r - C / n) = a r * b r * c r - A / n * (b r * c r) - B / n * (a r * c r) -
      C / n * (a r * b r) + B * C / n ^ 2 * a r + A * C / n ^ 2 * b r + A * B / n ^ 2 * c r - A * B * C / n ^ 3 := by
    field_simp
    ring
  rw [e3, e, e, e]
  simp only [h, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← hA, ← hB, ← hC]
  field_simp
  ring

private lemma expand_two (a b : Fin n → ℝ) (hn : 0 < n) :
    (∑ r, (a r - (∑ s, a s) / n) * (b r - (∑ s, b s) / n)) / n =
      1 / n * (∑ r, a r * b r) + -(1 / n ^ 2) * ∑ r, ∑ s, a r * b s := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  set A := ∑ s, a s with hA
  set B := ∑ s, b s with hB
  have e2 : ∑ r, ∑ s, a r * b s = A * B := by rw [sum_mul_sum]
  have h (r) : (a r - A / n) * (b r - B / n) = a r * b r - A / n * b r - B / n * a r + A * B / n ^ 2 := by
    field_simp
    ring
  rw [e2]
  simp only [h, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← hA, ← hB]
  field_simp
  ring

private lemma condE_univ (π : (Fin L → Bool) → ℝ) (h1 : ∑ x, π x = 1) (f : (Fin L → Bool) → ℝ) :
    condE π univ f = ∑ x, π x * f x := by
  rw [condE, massOf, h1, div_one]
  exact sum_congr rfl fun x _ => mul_comm _ _

private lemma centered (π : (Fin L → Bool) → ℝ) (h1 : ∑ x, π x = 1) (i : Fin L) :
    ∑ x, π x * (ind (x i) - condE π univ fun y => ind (y i)) = 0 := by
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, h1, one_mul]
  rw [condE_univ π h1, sub_self]

private lemma mean_plugCum3 (π : (Fin L → Bool) → ℝ) (h1 : ∑ x, π x = 1) (hn : 0 < n) (i j k : Fin L) :
    readsMean π (fun X : Fin n → Fin L → Bool => plugCum3 X i j k) =
      ((n : ℝ) - 1) * (n - 2) / n ^ 2 * condCum3 π univ i j k := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  let a : Fin L → (Fin L → Bool) → ℝ := fun l x => ind (x l) - condE π univ fun y => ind (y l)
  have ha (l) : ∑ x, π x * a l x = 0 := centered π h1 l
  have hT : condCum3 π univ i j k = ∑ x, π x * (a i x * a j x * a k x) := condE_univ π h1 _
  have hX (X : Fin n → Fin L → Bool) : plugCum3 X i j k = 1 / n * (∑ r, a i (X r) * a j (X r) * a k (X r)) +
      -(1 / n ^ 2) * (∑ r, ∑ s, a i (X r) * (a j (X s) * a k (X s))) + -(1 / n ^ 2) * (∑ r, ∑ s, a j (X r) * (a i (X s) * a k (X s))) +
      -(1 / n ^ 2) * (∑ r, ∑ s, a k (X r) * (a i (X s) * a j (X s))) + 2 / n ^ 3 * ∑ r, ∑ s, ∑ t, a i (X r) * a j (X s) * a k (X t) := by
    rw [← expand_three (fun r => a i (X r)) (fun r => a j (X r)) (fun r => a k (X r)) hn, plugCum3]
    nth_rewrite 1 [plugMean]
    congr 1
    refine sum_congr rfl fun r _ => ?_
    rw [dev_eq hn X (fun x => ind (x i)) (condE π univ fun y => ind (y i)), dev_eq hn X (fun x => ind (x j)) (condE π univ fun y => ind (y j)),
      dev_eq hn X (fun x => ind (x k)) (condE π univ fun y => ind (y k))]
  simp only [hX, readsMean_add, readsMean_const_mul, readsMean_sum]
  have m1 (r) : readsMean π (fun X : Fin n → Fin L → Bool => a i (X r) * a j (X r) * a k (X r)) = condCum3 π univ i j k := by
    rw [readsMean_three π h1 _ _ _ (ha i) (ha j) (ha k), ite_eq_left ⟨rfl, rfl⟩, hT]
  have m2 (u v w : Fin L) (e : ∀ x, a u x * a v x * a w x = a i x * a j x * a k x) (r s) :
      readsMean π (fun X : Fin n → Fin L → Bool => a u (X r) * (a v (X s) * a w (X s))) = if r = s then condCum3 π univ i j k else 0 := by
    simp only [← mul_assoc]
    rw [readsMean_three π h1 _ _ _ (ha u) (ha v) (ha w), hT]
    simp only [and_true, e]
  have m3 (r s t) : readsMean π (fun X : Fin n → Fin L → Bool => a i (X r) * a j (X s) * a k (X t)) =
      if r = s then (if s = t then condCum3 π univ i j k else 0) else 0 := by
    rw [readsMean_three π h1 _ _ _ (ha i) (ha j) (ha k), hT]
    by_cases h : r = s <;> by_cases h' : s = t <;> simp [h, h']
  have m4 (r : Fin n) : ∑ s, ∑ t, (if r = s then (if s = t then condCum3 π univ i j k else 0) else 0) = condCum3 π univ i j k := by
    rw [sum_eq_single r (fun s _ hs => by simp [Ne.symm hs]) (by simp)]
    simp
  simp only [m1, m2 i j k (fun x => rfl), m2 j i k (fun x => by ring), m2 k i j (fun x => by ring), m3, m4, sum_ite_eq, mem_univ, ite_true,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

private lemma mean_plugCov (π : (Fin L → Bool) → ℝ) (h1 : ∑ x, π x = 1) (hn : 0 < n) (i j : Fin L) :
    readsMean π (fun X : Fin n → Fin L → Bool => plugCov X i j) = ((n : ℝ) - 1) / n * condCov π univ i j := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  let a : Fin L → (Fin L → Bool) → ℝ := fun l x => ind (x l) - condE π univ fun y => ind (y l)
  have ha (l) : ∑ x, π x * a l x = 0 := centered π h1 l
  have hT : condCov π univ i j = ∑ x, π x * (a i x * a j x) := by
    have e (x : Fin L → Bool) : π x * (a i x * a j x) = π x * (ind (x i) * ind (x j)) - (condE π univ fun y => ind (y j)) * (π x * ind (x i)) -
        (condE π univ fun y => ind (y i)) * (π x * ind (x j)) + (condE π univ fun y => ind (y i)) * (condE π univ fun y => ind (y j)) * π x := by
      simp only [a]
      ring
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, h1, ← condE_univ π h1]
    rw [condCov]
    ring
  have hX (X : Fin n → Fin L → Bool) : plugCov X i j = 1 / n * (∑ r, a i (X r) * a j (X r)) +
      -(1 / n ^ 2) * ∑ r, ∑ s, a i (X r) * a j (X s) := by
    rw [← expand_two (fun r => a i (X r)) (fun r => a j (X r)) hn, plugCov]
    nth_rewrite 1 [plugMean]
    congr 1
    refine sum_congr rfl fun r _ => ?_
    rw [dev_eq hn X (fun x => ind (x i)) (condE π univ fun y => ind (y i)), dev_eq hn X (fun x => ind (x j)) (condE π univ fun y => ind (y j))]
  simp only [hX, readsMean_add, readsMean_const_mul, readsMean_sum]
  have m (r s) : readsMean π (fun X : Fin n → Fin L → Bool => a i (X r) * a j (X s)) = if r = s then condCov π univ i j else 0 := by
    rw [readsMean_two π h1 _ _ (ha i), hT]
  simp only [m, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- What was chosen on the first reads is a constant for the mean over the second reads. -/
private lemma held_out_ratio (π : (Fin L → Bool) → ℝ) (h1 : ∑ x, π x = 1) (c : ℝ) (hc : c ≠ 0) (F : (Fin n → Fin L → Bool) → ℝ) :
    (∑ X, c * readsLaw π X * F X) / ∑ X : Fin n → Fin L → Bool, c * readsLaw π X = readsMean π F := by
  have e1 : ∑ X : Fin n → Fin L → Bool, c * readsLaw π X = c := by
    have := readsMean_one (n := n) π h1
    simp only [readsMean, mul_one] at this
    rw [← mul_sum, this, mul_one]
  rw [e1, div_eq_iff hc, readsMean, sum_mul]
  exact sum_congr rfl fun X _ => by ring

theorem thm3_9_held_out_proved (π : (Fin L → Bool) → ℝ) (h1 : ∑ x, π x = 1) (m n : ℕ) (hn : 0 < n)
    (A B C : (Fin m → Fin L → Bool) → Finset (Fin L)) (wt : (Fin m → Fin L → Bool) → Fin L → ℝ) (X₁ : Fin m → Fin L → Bool)
    (hX₁ : readsLaw π X₁ ≠ 0) :
    (∑ X₂ : Fin n → Fin L → Bool, readsLaw π X₁ * readsLaw π X₂ * pooled3 (A X₁) (B X₁) (C X₁) (wt X₁) (plugCum3 X₂)) /
        (∑ X₂ : Fin n → Fin L → Bool, readsLaw π X₁ * readsLaw π X₂) =
      ((n : ℝ) - 1) * (n - 2) / n ^ 2 * pooled3 (A X₁) (B X₁) (C X₁) (wt X₁) (condCum3 π Finset.univ) ∧
    (∑ X₂ : Fin n → Fin L → Bool, readsLaw π X₁ * readsLaw π X₂ * pooled2 (A X₁) (B X₁) (wt X₁) (plugCov X₂)) /
        (∑ X₂ : Fin n → Fin L → Bool, readsLaw π X₁ * readsLaw π X₂) =
      ((n : ℝ) - 1) / n * pooled2 (A X₁) (B X₁) (wt X₁) (condCov π Finset.univ) := by
  rw [held_out_ratio π h1 _ hX₁, held_out_ratio π h1 _ hX₁]
  constructor
  · simp only [pooled3, readsMean_sum, readsMean_const_mul, mean_plugCum3 π h1 hn, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  · simp only [pooled2, readsMean_sum, readsMean_const_mul, mean_plugCov π h1 hn, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-! ## Consistency -/

open MeasureTheory ProbabilityTheory Filter Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The strong law for all functions of one read at once. -/
private lemma strong_law_reads (ξ : ℕ → Ω → Fin L → Bool) (hm : ∀ r, Measurable (ξ r)) (hind : iIndepFun ξ μ)
    (hid : ∀ r, IdentDistrib (ξ r) (ξ 0) μ μ) (π : (Fin L → Bool) → ℝ) (hπ : ∀ x, μ.real (ξ 0 ⁻¹' {x}) = π x) :
    ∀ᵐ ω ∂μ, ∀ f : (Fin L → Bool) → ℝ, Tendsto (fun n : ℕ => plugMean (fun r : Fin n => ξ r ω) f) atTop (𝓝 (∑ x, π x * f x)) := by
  have hpt (x : Fin L → Bool) : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (∑ r ∈ range n, if ξ r ω = x then (1 : ℝ) else 0) / n) atTop (𝓝 (π x)) := by
    let g : (Fin L → Bool) → ℝ := fun y => if y = x then 1 else 0
    have hg : Measurable g := measurable_of_finite g
    have h := strong_law_ae_real (μ := μ) (fun r ω => g (ξ r ω))
      (Integrable.of_bound (hg.comp (hm 0)).aestronglyMeasurable 1 (ae_of_all _ fun ω => by simp only [g]; split_ifs <;> simp))
      (fun r s hrs => (hind.indepFun hrs).comp hg hg) (fun r => (hid r).comp hg)
    have e : ∫ ω, g (ξ 0 ω) ∂μ = π x := by
      rw [← hπ x, ← integral_indicator_one (hm 0 (measurableSet_singleton x))]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      by_cases h' : ξ 0 ω = x <;> simp [g, h']
    rw [e] at h
    exact h
  filter_upwards [ae_all_iff.mpr hpt] with ω h f
  have e (n : ℕ) : plugMean (fun r : Fin n => ξ r ω) f = ∑ x, (∑ r ∈ range n, if ξ r ω = x then (1 : ℝ) else 0) / n * f x := by
    rw [plugMean, Fin.sum_univ_eq_sum_range (fun r => f (ξ r ω)) n]
    simp only [div_mul_eq_mul_div, ← sum_div, sum_mul]
    rw [sum_comm]
    congr 1
    exact sum_congr rfl fun r _ => by simp
  simp only [e]
  exact tendsto_finsetSum _ fun x _ => (h x).mul_const _

private lemma plugCov_eq {n : ℕ} (hn : 0 < n) (X : Fin n → Fin L → Bool) (i j : Fin L) :
    plugCov X i j = plugMean X (fun x => ind (x i) * ind (x j)) - plugMean X (fun x => ind (x i)) * plugMean X (fun x => ind (x j)) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [plugCov]
  set p := plugMean X fun x => ind (x i)
  set q := plugMean X fun x => ind (x j)
  have hp : ∑ r, ind (X r i) = p * n := by simp only [p, plugMean]; field_simp
  have hq : ∑ r, ind (X r j) = q * n := by simp only [q, plugMean]; field_simp
  have e (x y : ℝ) : (x - p) * (y - q) = x * y - q * x - p * y + p * q := by ring
  simp only [plugMean, e, sum_add_distrib, sum_sub_distrib, ← mul_sum, hp, hq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

private lemma plugCum3_eq {n : ℕ} (hn : 0 < n) (X : Fin n → Fin L → Bool) (i j k : Fin L) :
    plugCum3 X i j k = plugMean X (fun x => ind (x i) * ind (x j) * ind (x k)) -
      plugMean X (fun x => ind (x i)) * plugMean X (fun x => ind (x j) * ind (x k)) -
      plugMean X (fun x => ind (x j)) * plugMean X (fun x => ind (x i) * ind (x k)) -
      plugMean X (fun x => ind (x k)) * plugMean X (fun x => ind (x i) * ind (x j)) +
      2 * plugMean X (fun x => ind (x i)) * plugMean X (fun x => ind (x j)) * plugMean X (fun x => ind (x k)) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [plugCum3]
  set p := plugMean X fun x => ind (x i)
  set q := plugMean X fun x => ind (x j)
  set s := plugMean X fun x => ind (x k)
  have hp : ∑ r, ind (X r i) = p * n := by simp only [p, plugMean]; field_simp
  have hq : ∑ r, ind (X r j) = q * n := by simp only [q, plugMean]; field_simp
  have hs : ∑ r, ind (X r k) = s * n := by simp only [s, plugMean]; field_simp
  have e (x y z : ℝ) : (x - p) * (y - q) * (z - s) =
      x * y * z - p * (y * z) - q * (x * z) - s * (x * y) + q * s * x + p * s * y + p * q * z - p * q * s := by ring
  simp only [plugMean, e, sum_add_distrib, sum_sub_distrib, ← mul_sum, hp, hq, hs, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

private lemma condCum3_eq (π : (Fin L → Bool) → ℝ) (h1 : ∑ x, π x = 1) (i j k : Fin L) :
    condCum3 π univ i j k = (∑ x, π x * (ind (x i) * ind (x j) * ind (x k))) -
      (∑ x, π x * ind (x i)) * (∑ x, π x * (ind (x j) * ind (x k))) - (∑ x, π x * ind (x j)) * (∑ x, π x * (ind (x i) * ind (x k))) -
      (∑ x, π x * ind (x k)) * (∑ x, π x * (ind (x i) * ind (x j))) +
      2 * (∑ x, π x * ind (x i)) * (∑ x, π x * ind (x j)) * ∑ x, π x * ind (x k) := by
  simp only [condCum3, condE_univ π h1]
  set p := ∑ x, π x * ind (x i)
  set q := ∑ x, π x * ind (x j)
  set s := ∑ x, π x * ind (x k)
  have e (w x y z : ℝ) : w * ((x - p) * (y - q) * (z - s)) = w * (x * y * z) - p * (w * (y * z)) - q * (w * (x * z)) - s * (w * (x * y)) +
      q * s * (w * x) + p * s * (w * y) + p * q * (w * z) - p * q * s * w := by ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, h1]
  change _ - _ - _ - _ + q * s * p + p * s * q + p * q * s - _ = _
  ring

theorem thm3_9_consistent_proved (ξ : ℕ → Ω → Fin L → Bool) (hm : ∀ r, Measurable (ξ r)) (hind : iIndepFun ξ μ)
    (hid : ∀ r, IdentDistrib (ξ r) (ξ 0) μ μ) (π : (Fin L → Bool) → ℝ) (hπ : ∀ x, μ.real (ξ 0 ⁻¹' {x}) = π x) :
    ∀ᵐ ω ∂μ, (∀ i j, Tendsto (fun n : ℕ => plugCov (fun r : Fin n => ξ r ω) i j) atTop (𝓝 (condCov π Finset.univ i j))) ∧
      (∀ i j k, Tendsto (fun n : ℕ => plugCum3 (fun r : Fin n => ξ r ω) i j k) atTop (𝓝 (condCum3 π Finset.univ i j k))) ∧
      ∀ S, Tendsto (fun n : ℕ => plugZeros (fun r : Fin n => ξ r ω) S) atTop (𝓝 (lawZeros π S)) := by
  have h1 : ∑ x, π x = 1 := by
    simp only [← hπ]
    rw [sum_measureReal_preimage_singleton _ fun x _ => hm 0 (measurableSet_singleton x)]
    simp
  filter_upwards [strong_law_reads ξ hm hind hid π hπ] with ω h
  refine ⟨fun i j => ?_, fun i j k => ?_, fun S => ?_⟩
  · have e : condCov π univ i j = (∑ x, π x * (ind (x i) * ind (x j))) - (∑ x, π x * ind (x i)) * ∑ x, π x * ind (x j) := by
      simp only [condCov, condE_univ π h1]
    rw [e]
    refine ((h _).sub ((h _).mul (h _))).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (plugCov_eq hn _ i j).symm
  · rw [condCum3_eq π h1]
    refine (((((h _).sub ((h _).mul (h _))).sub ((h _).mul (h _))).sub ((h _).mul (h _))).add
      ((((h _).const_mul 2).mul (h _)).mul (h _))).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (plugCum3_eq hn _ i j k).symm
  · have e : lawZeros π S = ∑ x, π x * (if ∀ l ∈ S, x l = false then 1 else 0) :=
      sum_congr rfl fun x _ => by split_ifs <;> simp
    rw [e]
    exact h _

theorem thm3_9_ratio_consistent_proved (ξ η : ℕ → Ω → Fin L → Bool) (hξ : ∀ r, Measurable (ξ r)) (hη : ∀ r, Measurable (η r))
    (hiξ : iIndepFun ξ μ) (hiη : iIndepFun η μ) (hdξ : ∀ r, IdentDistrib (ξ r) (ξ 0) μ μ) (hdη : ∀ r, IdentDistrib (η r) (η 0) μ μ)
    (πo πu : (Fin L → Bool) → ℝ) (ho : ∀ x, μ.real (ξ 0 ⁻¹' {x}) = πo x) (hu : ∀ x, μ.real (η 0 ⁻¹' {x}) = πu x) :
    ∀ᵐ ω ∂μ, ∀ S, 0 < lawZeros πu S →
      Tendsto (fun n : ℕ × ℕ => plugZeros (fun r : Fin n.1 => ξ r ω) S / plugZeros (fun r : Fin n.2 => η r ω) S) atTop
        (𝓝 (lawZeros πo S / lawZeros πu S)) := by
  filter_upwards [thm3_9_consistent_proved ξ hξ hiξ hdξ πo ho, thm3_9_consistent_proved η hη hiη hdη πu hu] with ω h1 h2 S hS
  rw [← prod_atTop_atTop_eq]
  exact ((h1.2.2 S).comp tendsto_fst).div ((h2.2.2 S).comp tendsto_snd) hS.ne'

end RnaCone
