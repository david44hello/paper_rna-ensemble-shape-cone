-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RnaCone.Proofs.ReadTruncation
public import RnaCone.Defs.Extra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
open Filter Topology Finset
namespace RnaCone
open Truncation
variable {L : ℕ}

theorem thm3_12_c3_pos_proved (w δ : ℝ) (hw : 0 < w ∧ w < 1) (hδ : 0 < δ) (hδw : δ < 1 / w)
    (hδw' : δ < 1 / (1 - w)) (s : Fin L → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (A B C : Finset (Fin L)) (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) :
    0 < cThree w δ s A B C := by
  have hw' := sub_pos.mpr hw.2
  have hwδ := (lt_div_iff₀ hw.1).mp hδw
  have hwδ' := (lt_div_iff₀ hw').mp hδw'
  have hp (i) : 0 < 1 + s i * (1-w) * δ := by
    rcases hs i with hi | hi <;> rw [hi] <;> nlinarith [mul_pos hw' hδ]
  have hn (i) : 0 < 1 - s i * w * δ := by
    rcases hs i with hi | hi <;> rw [hi] <;> nlinarith [mul_pos hw.1 hδ]
  have hp' (S : Finset (Fin L)) (hS : S.Nonempty) :=
    sum_pos (s := S) (fun i _ => hp i) hS
  have hn' (S : Finset (Fin L)) (hS : S.Nonempty) :=
    sum_pos (s := S) (fun i _ => hn i) hS
  unfold cThree
  refine div_pos (add_pos (mul_pos (mul_pos (mul_pos hw.1 (hp' A hA)) (hp' B hB)) (hp' C hC))
    (mul_pos (mul_pos (mul_pos hw' (hn' A hA)) (hn' B hB)) (hn' C hC))) ?_
  exact mul_pos (mul_pos (Nat.cast_pos.mpr (card_pos.mpr hA)) (Nat.cast_pos.mpr (card_pos.mpr hB)))
    (Nat.cast_pos.mpr (card_pos.mpr hC))

lemma equal_three_cov (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    condCov (prodBern fun _ : Fin 3 => t) (atLeast univ 2) 0 1 =
      -((1 - t)^2) / (3 - 2*t)^2 := by
  have h : ((univ : Finset (Fin 3)).erase 0).erase 1 = {2} := by decide
  have hm : massOf (prodBern fun _ : Fin 3 => t) (atLeast univ 2) =
      t^2 * (3 - 2*t) := by
    rw [retained_mass _ 0 1 (by decide), h, retained, tail_zero, tail_one, tail_two]
    simp [qZero, qOne]
    ring
  have hd : 0 < 3 - 2*t := by linarith
  have hp := hm.symm ▸ mul_pos (pow_pos ht 2) hd
  rw [thm3_5_formula_proved _ 0 1 (by decide) hp, thm3_5_bracket_proved _ 0 1 (by decide), h, hm]
  simp only [prod_singleton, sum_singleton, erase_singleton, prod_empty, mul_one]
  field_simp
  ring

theorem thm3_5_three_equal_limit_proved :
    Tendsto (fun t : ℝ => condCov (prodBern fun _ : Fin 3 => t) (atLeast Finset.univ 2) 0 1)
      (𝓝[>] 0) (𝓝 (-1 / 9)) := by
  have h : ContinuousAt (fun t : ℝ => -((1-t)^2) / (3 - 2*t)^2) 0 := by
    fun_prop (disch := norm_num)
  have ht := h.continuousWithinAt (s := Set.Ioi 0)
  have hlim : Tendsto (fun t : ℝ => -((1-t)^2) / (3 - 2*t)^2) (𝓝[>] 0) (𝓝 (-1 / 9)) := by
    convert ht.tendsto using 2
    norm_num
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1))]
    with t ht0 ht1
  exact (equal_three_cov t ht0 ht1).symm

end RnaCone
