-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RnaCone.Defs
public import RnaCone.Proofs.Design
public import RnaCone.Proofs.ProductMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! # Theorem 3.12: the one-sided Chernoff bound for the number of hits, by the exponential Markov inequality -/

public section

namespace RnaCone

lemma prodBern_nonneg_of {L : ℕ} (p : Fin L → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (x : Fin L → Bool) : 0 ≤ prodBern p x := by
  refine Finset.prod_nonneg fun i _ => ?_
  split_ifs
  · exact (hp i).1
  · linarith [(hp i).2]

lemma prodBern_total {L : ℕ} (p : Fin L → ℝ) : ∑ x : Fin L → Bool, prodBern p x = 1 := by
  simpa using ReadMoments.prodBern_moment p ∅

lemma hits_le {n : ℕ} (x : Fin n → Bool) : hits x Finset.univ ≤ n := by
  simpa [hits] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) fun l => x l = true

/-- The generating function of the number of hits. -/
lemma sum_pow_hits (n : ℕ) (μ t : ℝ) :
    ∑ x : Fin n → Bool, t ^ hits x Finset.univ * prodBern (fun _ : Fin n => μ) x = (μ * t + (1 - μ)) ^ n := by
  have hx (x : Fin n → Bool) : t ^ hits x Finset.univ * prodBern (fun _ : Fin n => μ) x =
      ∏ i, if x i then μ * t else 1 - μ := by
    have h : t ^ hits x Finset.univ = ∏ i, if x i then t else 1 := by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      rfl
    rw [h, prodBern, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> ring
  simp_rw [hx]
  rw [← Fintype.prod_sum fun (_ : Fin n) (b : Bool) => if b then μ * t else 1 - μ]
  simp

/-- The exponential Markov inequality for the number of hits. -/
lemma tail_le_markov (n : ℕ) (M μ t : ℝ) (hμ : 0 ≤ μ ∧ μ ≤ 1) (ht : 1 ≤ t) :
    massOf (prodBern fun _ : Fin n => μ) (Finset.univ.filter fun x => M ≤ hits x Finset.univ) ≤
      t ^ (-M) * (μ * t + (1 - μ)) ^ n := by
  have ht0 : 0 < t := by linarith
  have hp (x : Fin n → Bool) := prodBern_nonneg_of (fun _ : Fin n => μ) (fun _ => hμ) x
  rw [← sum_pow_hits, Finset.mul_sum, massOf]
  calc ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => M ≤ hits x Finset.univ), prodBern (fun _ : Fin n => μ) x
      ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => M ≤ hits x Finset.univ),
          t ^ (-M) * (t ^ hits x Finset.univ * prodBern (fun _ : Fin n => μ) x) := by
        refine Finset.sum_le_sum fun x hx => ?_
        have hM : M ≤ hits x Finset.univ := (Finset.mem_filter.mp hx).2
        have h1 : 1 ≤ t ^ (-M) * t ^ hits x Finset.univ := by
          rw [← Real.rpow_natCast, ← Real.rpow_add ht0]
          exact Real.one_le_rpow ht (by linarith)
        rw [← mul_assoc]
        exact le_mul_of_one_le_left (hp x) h1
    _ ≤ _ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ => ?_
        have := hp x
        positivity

theorem thm3_12_tail_proved (n : ℕ) (hn : 0 < n) (M μ : ℝ) (hM : 0 < M) (hμ : 0 < μ ∧ μ ≤ 1) :
    massOf (prodBern fun _ : Fin n => μ) (Finset.univ.filter fun x => M ≤ hits x Finset.univ) ≤ chernoffBound n M μ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp (x : Fin n → Bool) := prodBern_nonneg_of (fun _ : Fin n => μ) (fun _ => ⟨hμ.1.le, hμ.2⟩) x
  unfold chernoffBound
  split_ifs with h1 h2
  · -- more hits than sites are impossible
    have hempty : (Finset.univ.filter fun x : Fin n → Bool => M ≤ hits x Finset.univ) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun x _ => not_le.mpr (lt_of_le_of_lt ?_ h1)
      exact_mod_cast hits_le x
    rw [hempty, massOf, Finset.sum_empty]
  · have hMn : M ≤ n := not_lt.mp h1
    obtain ⟨a, ha⟩ : ∃ a, a = M / n := ⟨_, rfl⟩
    have hMa : M = n * a := by rw [ha]; field_simp
    rw [← ha] at h2 ⊢
    have ha0 : 0 < a := ha ▸ div_pos hM hn'
    have ha1 : a ≤ 1 := ha ▸ (div_le_one hn').mpr hMn
    rcases ha1.lt_or_eq with ha1 | ha1
    · -- the optimal exponential weight
      have h1a : 0 < 1 - a := by linarith
      have h1μ : 0 < 1 - μ := by linarith
      have hr : 0 < (1 - μ) / (1 - a) := div_pos h1μ h1a
      have haμ : 0 < a / μ := div_pos ha0 hμ.1
      have ht : 1 ≤ a / μ * ((1 - μ) / (1 - a)) := by
        rw [div_mul_div_comm, one_le_div (mul_pos hμ.1 h1a)]
        nlinarith
      refine (tail_le_markov n M μ _ ⟨hμ.1.le, hμ.2⟩ ht).trans (le_of_eq ?_)
      have hbase : μ * (a / μ * ((1 - μ) / (1 - a))) + (1 - μ) = (1 - μ) / (1 - a) := by
        have := hμ.1.ne'
        field_simp
        ring
      have hinv : Real.log ((1 - a) / (1 - μ)) = -Real.log ((1 - μ) / (1 - a)) := by
        rw [← Real.log_inv, inv_div]
      rw [hbase, Real.rpow_def_of_pos (mul_pos haμ hr), Real.log_mul haμ.ne' hr.ne', ← Real.exp_log hr, ← Real.exp_nat_mul,
        Real.exp_log hr, ← Real.exp_add, klBern, hinv, hMa]
      congr 1
      ring
    · -- the inclusive boundary: every site is hit
      subst ha1
      rw [mul_one] at hMa
      have hsub : (Finset.univ.filter fun x : Fin n → Bool => M ≤ hits x Finset.univ) ⊆ {fun _ => true} := by
        intro x hx
        have h3 : (n : ℝ) ≤ hits x Finset.univ := hMa ▸ (Finset.mem_filter.mp hx).2
        have h4 : hits x Finset.univ = n := le_antisymm (hits_le x) (by exact_mod_cast h3)
        have h5 : (Finset.univ.filter fun l => x l = true) = Finset.univ :=
          Finset.eq_univ_of_card _ (by simpa [hits] using h4)
        rw [Finset.mem_singleton]
        funext l
        have : l ∈ Finset.univ.filter fun l => x l = true := by rw [h5]; exact Finset.mem_univ l
        exact (Finset.mem_filter.mp this).2
      calc massOf (prodBern fun _ : Fin n => μ) (Finset.univ.filter fun x => M ≤ hits x Finset.univ)
          ≤ ∑ x ∈ ({fun _ => true} : Finset (Fin n → Bool)), prodBern (fun _ : Fin n => μ) x :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hp x
        _ = μ ^ n := by simp [prodBern]
        _ = Real.exp (-(n * klBern 1 μ)) := by
            rw [klBern_one, mul_neg, neg_neg, Real.exp_nat_mul, Real.exp_log hμ.1]
  · calc massOf (prodBern fun _ : Fin n => μ) (Finset.univ.filter fun x => M ≤ hits x Finset.univ)
        ≤ ∑ x : Fin n → Bool, prodBern (fun _ : Fin n => μ) x :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ => hp x
      _ = 1 := prodBern_total _

end RnaCone
