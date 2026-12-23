-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RnaCone.Proofs.ProductMoments
import Mathlib.Tactic.Linarith

public section
namespace RnaCone
open ReadMoments
variable {L : ℕ}

theorem thm3_8_twins_proved (w w' s : ℝ) (p1 p2 : Fin L → ℝ) (hw : 0 < w ∧ w < 1)
    (hw' : 0 < w' ∧ w' < 1) (hs : s = 1 ∨ s = -1) :
    (∀ i, condE (twoState w' (twinHigh w w' s p1 p2) (twinLow w w' s p1 p2)) Finset.univ
        (fun x => ind (x i)) = condE (twoState w p1 p2) Finset.univ (fun x => ind (x i))) ∧
      ∀ i j, i ≠ j →
        condCov (twoState w' (twinHigh w w' s p1 p2) (twinLow w w' s p1 p2)) Finset.univ i j =
          condCov (twoState w p1 p2) Finset.univ i j := by
  obtain ⟨hm, hc⟩ := Moments.gauge w w' s p1 p2 hw hw' hs
  constructor
  · intro i
    rw [mean_raw (twoState_mass _ _ _), mean_raw (twoState_mass _ _ _), state_mean, state_mean]
    exact hm i
  · intro i j hij
    rw [state_cov _ _ _ i j hij, state_cov _ _ _ i j hij]
    exact hc i j hij

theorem thm3_8_label_swap_proved (w : ℝ) (p1 p2 : Fin L → ℝ) (hw : 0 < w ∧ w < 1) :
    twinHigh w (1 - w) (-1) p1 p2 = p2 ∧ twinLow w (1 - w) (-1) p1 p2 = p1 := by
  exact Moments.label_swap w p1 p2 hw

theorem thm3_8_interval_proved (w : ℝ) (p1 p2 : Fin L → ℝ) (hw : 0 < w ∧ w < 1)
    (hp1 : ∀ i, 0 < p1 i ∧ p1 i < 1) (hp2 : ∀ i, 0 < p2 i ∧ p2 i < 1) :
    ∃ wmin wmax : ℝ, wmin < w ∧ w < wmax ∧ ∀ w' ∈ Set.Icc wmin wmax, (0 < w' ∧ w' < 1) ∧
      ∀ i, twinHigh w w' 1 p1 p2 i ∈ Set.Icc (0 : ℝ) 1 ∧
        twinLow w w' 1 p1 p2 i ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨ε, hε, h⟩ := Moments.gauge_interval w p1 p2 hw hp1 hp2
  refine ⟨w - ε, w + ε, sub_lt_self _ hε, lt_add_of_pos_right _ hε, ?_⟩
  rintro v ⟨hl, hr⟩
  obtain ⟨hv, hx⟩ := h v (abs_le.mpr ⟨by linarith, by linarith⟩)
  exact ⟨hv, fun i => ⟨Set.Ioo_subset_Icc_self (hx i).1, Set.Ioo_subset_Icc_self (hx i).2⟩⟩

theorem thm3_9_occupancy_proved (w : ℝ) (p1 p2 : Fin L → ℝ) (hw : 0 < w ∧ w < 1)
    (A B C : Finset (Fin L)) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (wt : Fin L → ℝ) (hαA : ∑ i ∈ A, wt i * (p1 i - p2 i) ≠ 0)
    (hαB : ∑ i ∈ B, wt i * (p1 i - p2 i) ≠ 0) (hαC : ∑ i ∈ C, wt i * (p1 i - p2 i) ≠ 0) :
    0 < pooled2 A B wt (condCov (twoState w p1 p2) Finset.univ) *
          pooled2 A C wt (condCov (twoState w p1 p2) Finset.univ) *
          pooled2 B C wt (condCov (twoState w p1 p2) Finset.univ) ∧
      pooled3 A B C wt (condCum3 (twoState w p1 p2) Finset.univ) ^ 2 /
          (pooled2 A B wt (condCov (twoState w p1 p2) Finset.univ) *
            pooled2 A C wt (condCov (twoState w p1 p2) Finset.univ) *
            pooled2 B C wt (condCov (twoState w p1 p2) Finset.univ)) =
        (1 - 2 * w) ^ 2 / (w * (1 - w)) ∧
      (1 - 2 * w) ^ 2 / (w * (1 - w)) = 1 / (w * (1 - w)) - 4 ∧
      0 ≤ (1 - 2 * w) ^ 2 / (w * (1 - w)) ∧
      max w (1 - w) = (1 + Real.sqrt ((1 - 2 * w) ^ 2 / (w * (1 - w)) /
        ((1 - 2 * w) ^ 2 / (w * (1 - w)) + 4))) / 2 ∧
      |Real.log (w / (1 - w))| =
        2 * Real.arsinh (Real.sqrt ((1 - 2 * w) ^ 2 / (w * (1 - w))) / 2) := by
  have hmass := twoState_mass w p1 p2
  rw [cov_raw hmass, central_raw hmass, state_mean]
  exact Moments.occupancy A B C wt p1 p2 w _ _ hw hAB hAC hBC
    (state_pair w p1 p2) (state_triple w p1 p2) hαA hαB hαC

theorem cor3_11_bridge_sign_proved (w : ℝ) (p1 p2 : Fin L → ℝ) (hw : 0 < w ∧ w < 1)
    (A B C : Finset (Fin L))
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) (wt : Fin L → ℝ) :
    pooled2 A B wt (condCov (twoState w p1 p2) Finset.univ) *
          pooled2 A C wt (condCov (twoState w p1 p2) Finset.univ) *
          pooled2 B C wt (condCov (twoState w p1 p2) Finset.univ) =
        w ^ 3 * (1 - w) ^ 3 * (∑ i ∈ A, wt i * (p1 i - p2 i)) ^ 2 *
          (∑ i ∈ B, wt i * (p1 i - p2 i)) ^ 2 * (∑ i ∈ C, wt i * (p1 i - p2 i)) ^ 2 ∧
      0 ≤ pooled2 A B wt (condCov (twoState w p1 p2) Finset.univ) *
          pooled2 A C wt (condCov (twoState w p1 p2) Finset.univ) *
          pooled2 B C wt (condCov (twoState w p1 p2) Finset.univ) := by
  apply Moments.bridge_sign A B C wt (Moments.contrast p1 p2)
    (condCov (twoState w p1 p2) Finset.univ) w hw hAB hAC hBC
  intro i j hij
  rw [state_cov w p1 p2 i j hij, Moments.cov_factor]

theorem thm3_8_cumulants_proved (w : ℝ) (p1 p2 : Fin L → ℝ) :
    (∀ i j, i ≠ j → condCov (twoState w p1 p2) Finset.univ i j = w * (1 - w) * (p1 i - p2 i) * (p1 j - p2 j)) ∧
      ∀ i j k, i ≠ j → i ≠ k → j ≠ k → condCum3 (twoState w p1 p2) Finset.univ i j k =
        w * (1 - w) * (1 - 2 * w) * (p1 i - p2 i) * (p1 j - p2 j) * (p1 k - p2 k) := by
  refine ⟨fun i j hij => ?_, fun i j k hij hik hjk => ?_⟩
  · rw [state_cov w p1 p2 i j hij]
    simp only [Moments.cov, Moments.cov2, Moments.mean, Moments.pair, Moments.mix]
    ring
  · rw [central_raw (twoState_mass w p1 p2)]
    simp only [Moments.cum3, state_mean, state_pair w p1 p2 _ _ hij, state_pair w p1 p2 _ _ hik, state_pair w p1 p2 _ _ hjk,
      state_triple w p1 p2 i j k hij hik hjk, Moments.mean, Moments.pair, Moments.triple, Moments.mix]
    ring

end RnaCone
