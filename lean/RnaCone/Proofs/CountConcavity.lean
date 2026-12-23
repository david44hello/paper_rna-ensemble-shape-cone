-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RnaCone.Proofs.BernoulliSplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The Poisson-binomial sequence has nonnegative adjacent minors.
Strictness for the truncated cumulative sums comes from the lower endpoint. -/

@[expose] public section
namespace RnaCone.Counts
open Finset
variable {L : ℕ} (p : Fin L → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1)

include hp

lemma pm_nonneg (T : Finset (Fin L)) (n : ℕ) : 0 ≤ pm p T n := by
  refine sum_nonneg fun x _ => mul_nonneg (by dsimp only; split <;> norm_num) (prod_nonneg fun i _ => ?_)
  split
  · exact (hp i).1.le
  · exact sub_nonneg.mpr (hp i).2.le

lemma pm_pos (T : Finset (Fin L)) (n : ℕ) (hn : n ≤ T.card) : 0 < pm p T n := by
  induction T using Finset.induction_on generalizing n with
  | empty =>
    have : n = 0 := by simpa using hn
    simp [this, pm_empty]
  | @insert i T hi ih =>
    rw [card_insert_of_notMem hi] at hn
    rw [pm_add p T i hi]
    have hp0 := (hp i).1
    have hp1 := sub_pos.mpr (hp i).2
    cases n with
    | zero => simpa using mul_pos hp1 (ih 0 (Nat.zero_le _))
    | succ n =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
      exact add_pos_of_nonneg_of_pos (mul_nonneg hp1.le (pm_nonneg p hp T _))
        (mul_pos hp0 (ih n (by omega)))

lemma pm_cross (T : Finset (Fin L)) (s t : ℕ) (hst : s ≤ t) :
    pm p T s * pm p T (t+1) ≤ pm p T (s+1) * pm p T t := by
  induction T using Finset.induction_on generalizing s t with
  | empty => simp [pm_empty]
  | @insert i T hi ih =>
    rcases hst.eq_or_lt with rfl | hst
    · exact (mul_comm _ _).le
    let a := 1 - p i
    let b := p i
    have ha : 0 ≤ a := (sub_pos.mpr (hp i).2).le
    have hb : 0 ≤ b := (hp i).1.le
    have h1 := mul_le_mul_of_nonneg_left (ih s t hst.le) (sq_nonneg a)
    cases t with
    | zero => omega
    | succ t =>
      cases s with
      | zero =>
        simp only [pm_add p T i hi, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
        have h2 := mul_nonneg (sq_nonneg b) (mul_nonneg (pm_nonneg p hp T 0) (pm_nonneg p hp T t))
        have h3 := mul_nonneg (mul_nonneg ha hb) (mul_nonneg (pm_nonneg p hp T 1) (pm_nonneg p hp T t))
        dsimp [a, b] at h1 h2 h3
        linarith only [h1, h2, h3]
      | succ s =>
        have h2 := mul_le_mul_of_nonneg_left (ih s (t+1) (by omega)) (mul_nonneg ha hb)
        have h3 := mul_le_mul_of_nonneg_left (ih (s+1) t (by omega)) (mul_nonneg ha hb)
        have h4 := mul_le_mul_of_nonneg_left (ih s t (by omega)) (sq_nonneg b)
        simp only [pm_add p T i hi, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
        dsimp [a, b] at h1 h2 h3 h4
        linarith only [h1, h2, h3, h4]

/-- Probability of a count in the half-open interval [m,n). -/
def band (T : Finset (Fin L)) (m n : ℕ) : ℝ :=
  avg p fun x => if m ≤ hits x T ∧ hits x T < n then 1 else 0

omit hp in
lemma band_empty (T : Finset (Fin L)) (m : ℕ) : band p T m m = 0 := by
  simp [band, avg, show ∀ n : ℕ, ¬(m ≤ n ∧ n < m) from fun n => by omega]

omit hp in
lemma band_step (T : Finset (Fin L)) (m n : ℕ) (hm : m ≤ n) :
    band p T m (n+1) = band p T m n + pm p T n := by
  unfold band pm
  rw [← avg_add]
  congr 1
  funext x
  split_ifs <;> norm_num
  all_goals omega

lemma band_nonneg (T : Finset (Fin L)) (m n : ℕ) : 0 ≤ band p T m n := by
  refine sum_nonneg fun x _ => mul_nonneg (by dsimp only; split <;> norm_num) (prod_nonneg fun i _ => ?_)
  split
  · exact (hp i).1.le
  · exact sub_nonneg.mpr (hp i).2.le

lemma band_strict (T : Finset (Fin L)) (m t : ℕ) (hm : m ≤ t) (ht : t ≤ T.card) :
    band p T m t * band p T m (t+2) < band p T m (t+1) ^ 2 := by
  have aux (r : ℕ) (hr : m ≤ r) (hrt : r ≤ t) :
      band p T m r * pm p T (t+1) ≤ (band p T m (r+1) - pm p T m) * pm p T t := by
    induction r, hr using Nat.le_induction with
    | base => simp [band_step, band_empty]
    | succ r hr ih =>
      have old := ih (by omega)
      rw [band_step p T m (r+1) (by omega), band_step p T m r hr]
      rw [band_step p T m r hr] at old
      linarith only [old, pm_cross p hp T r t (by omega)]
  have h := aux t hm le_rfl
  have hpos := mul_pos (pm_pos p hp T m (hm.trans ht)) (pm_pos p hp T t ht)
  rw [band_step p T m (t+1) (by omega), band_step p T m t hm]
  rw [band_step p T m t hm] at h
  linarith only [h, hpos]

end RnaCone.Counts
