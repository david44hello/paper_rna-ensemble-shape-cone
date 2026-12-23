-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RnaCone.Defs
public import RnaCone.Proofs.Switch
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Theorem 3.8: the set of all twins

With `t = √((1 - w') / w')` the rates of the twin with the sign `+` are `p̄ + √(w (1 - w)) t Δ` and `p̄ - √(w (1 - w)) Δ / t`. Each site with
`Δ_i ≠ 0` bounds `t` and `1 / t` from above, so the feasible `w'` form one closed interval. The sign `-` is its mirror image.
-/

public section

namespace RnaCone

variable {L : ℕ}

private lemma gauge_high (W v : ℝ) (hW : 0 ≤ W) (hv : 0 < v ∧ v < 1) :
    (1 - v) * √(W / (v * (1 - v))) = √W * √((1 - v) / v) := by
  have h1 : 0 < 1 - v := sub_pos.mpr hv.2
  rw [← Real.sqrt_mul hW]
  nth_rewrite 1 [← Real.sqrt_sq h1.le]
  rw [← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  have := hv.1
  field_simp

private lemma gauge_low (W v : ℝ) (hW : 0 ≤ W) (hv : 0 < v ∧ v < 1) :
    v * √(W / (v * (1 - v))) = √W * √((1 - (1 - v)) / (1 - v)) := by
  have h := gauge_high W (1 - v) hW ⟨sub_pos.mpr hv.2, sub_lt_self _ hv.1⟩
  rw [← h, sub_sub_cancel, mul_comm (1 - v) v]

private lemma twinHigh_eq (w v : ℝ) (hw : 0 < w ∧ w < 1) (hv : 0 < v ∧ v < 1) (p1 p2 : Fin L → ℝ) (i : Fin L) :
    twinHigh w v 1 p1 p2 i = (w * p1 i + (1 - w) * p2 i) + √(w * (1 - w)) * √((1 - v) / v) * (p1 i - p2 i) := by
  rw [← gauge_high _ v (mul_pos hw.1 (sub_pos.mpr hw.2)).le hv, twinHigh, gaugeScale]
  ring

private lemma twinLow_eq (w v : ℝ) (hw : 0 < w ∧ w < 1) (hv : 0 < v ∧ v < 1) (p1 p2 : Fin L → ℝ) (i : Fin L) :
    twinLow w v 1 p1 p2 i =
      (w * p1 i + (1 - w) * p2 i) - √(w * (1 - w)) * √((1 - (1 - v)) / (1 - v)) * (p1 i - p2 i) := by
  rw [← gauge_low _ v (mul_pos hw.1 (sub_pos.mpr hw.2)).le hv, twinLow, gaugeScale]
  ring

private lemma root_le_iff (T v : ℝ) (hT : 0 < T) (hv : 0 < v) : √((1 - v) / v) ≤ T ↔ 1 / (1 + T ^ 2) ≤ v := by
  rw [Real.sqrt_le_left hT.le, div_le_iff₀ hv, div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith

/-- One site with a contrast allows exactly the `w'` of a closed interval inside `(0, 1)`. -/
private lemma site_interval (w : ℝ) (hw : 0 < w ∧ w < 1) (p1 p2 : Fin L → ℝ) (i : Fin L)
    (hp1 : 0 < p1 i ∧ p1 i < 1) (hp2 : 0 < p2 i ∧ p2 i < 1) (hi : p1 i ≠ p2 i) :
    ∃ a b : ℝ, 0 < a ∧ b < 1 ∧ ∀ v, 0 < v ∧ v < 1 →
      ((twinHigh w v 1 p1 p2 i ∈ Set.Icc (0 : ℝ) 1 ∧ twinLow w v 1 p1 p2 i ∈ Set.Icc (0 : ℝ) 1) ↔ a ≤ v ∧ v ≤ b) := by
  have hw' := sub_pos.mpr hw.2
  set P := w * p1 i + (1 - w) * p2 i with hP
  have hP0 : 0 < P := add_pos (mul_pos hw.1 hp1.1) (mul_pos hw' hp2.1)
  have hP1 : 0 < 1 - P := by
    have := mul_pos hw.1 (sub_pos.mpr hp1.2)
    have := mul_pos hw' (sub_pos.mpr hp2.2)
    linarith [show 1 - P = w * (1 - p1 i) + (1 - w) * (1 - p2 i) by rw [hP]; ring]
  have hσ : 0 < √(w * (1 - w)) := Real.sqrt_pos.mpr (mul_pos hw.1 hw')
  -- the interval that belongs to the two bounds `A` and `B`
  have key (A B : ℝ) (hA : 0 < A) (hB : 0 < B) : 0 < 1 / (1 + A ^ 2) ∧ 1 - 1 / (1 + B ^ 2) < 1 ∧
      ∀ v, 0 < v ∧ v < 1 → ((√((1 - v) / v) ≤ A ∧ √((1 - (1 - v)) / (1 - v)) ≤ B) ↔
        1 / (1 + A ^ 2) ≤ v ∧ v ≤ 1 - 1 / (1 + B ^ 2)) := by
    refine ⟨by positivity, sub_lt_self _ (by positivity), fun v hv => ?_⟩
    rw [root_le_iff A v hA hv.1, root_le_iff B (1 - v) hB (sub_pos.mpr hv.2)]
    exact and_congr_right fun _ => ⟨fun h => by linarith, fun h => by linarith⟩
  rcases lt_or_gt_of_ne (sub_ne_zero.mpr hi) with hD | hD
  · have hs : 0 < √(w * (1 - w)) * -(p1 i - p2 i) := mul_pos hσ (neg_pos.mpr hD)
    obtain ⟨h0, h1, h⟩ := key (P / (√(w * (1 - w)) * -(p1 i - p2 i))) ((1 - P) / (√(w * (1 - w)) * -(p1 i - p2 i)))
      (div_pos hP0 hs) (div_pos hP1 hs)
    refine ⟨_, _, h0, h1, fun v hv => ?_⟩
    rw [← h v hv, twinHigh_eq w v hw hv, twinLow_eq w v hw hv, ← hP, le_div_iff₀ hs, le_div_iff₀ hs]
    have e1 := mul_nonneg (Real.sqrt_nonneg ((1 - v) / v)) hs.le
    have e2 := mul_nonneg (Real.sqrt_nonneg ((1 - (1 - v)) / (1 - v))) hs.le
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      constructor <;> linarith
    · rintro ⟨h1, h2⟩
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · have hs : 0 < √(w * (1 - w)) * (p1 i - p2 i) := mul_pos hσ hD
    obtain ⟨h0, h1, h⟩ := key ((1 - P) / (√(w * (1 - w)) * (p1 i - p2 i))) (P / (√(w * (1 - w)) * (p1 i - p2 i)))
      (div_pos hP1 hs) (div_pos hP0 hs)
    refine ⟨_, _, h0, h1, fun v hv => ?_⟩
    rw [← h v hv, twinHigh_eq w v hw hv, twinLow_eq w v hw hv, ← hP, le_div_iff₀ hs, le_div_iff₀ hs]
    have e1 := mul_nonneg (Real.sqrt_nonneg ((1 - v) / v)) hs.le
    have e2 := mul_nonneg (Real.sqrt_nonneg ((1 - (1 - v)) / (1 - v))) hs.le
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      constructor <;> linarith
    · rintro ⟨h1, h2⟩
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

private lemma gaugeScale_neg (w v : ℝ) : gaugeScale w v (-1) = -gaugeScale w (1 - v) 1 := by
  rw [gaugeScale, gaugeScale, sub_sub_cancel, mul_comm (1 - v) v]
  ring

/-- The sign `-` is the sign `+` with the two states exchanged. -/
private lemma isTwin_neg (w v : ℝ) (p1 p2 : Fin L → ℝ) : IsTwin w v (-1) p1 p2 ↔ IsTwin w (1 - v) 1 p1 p2 := by
  have h1 (i) : twinHigh w v (-1) p1 p2 i = twinLow w (1 - v) 1 p1 p2 i := by
    rw [twinHigh, twinLow, gaugeScale_neg]
    ring
  have h2 (i) : twinLow w v (-1) p1 p2 i = twinHigh w (1 - v) 1 p1 p2 i := by
    rw [twinHigh, twinLow, gaugeScale_neg]
    ring
  simp only [IsTwin, h1, h2]
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨⟨by linarith [h.2], by linarith [h.1]⟩, fun i => ⟨(h' i).2, (h' i).1⟩⟩
  · rintro ⟨h, h'⟩
    exact ⟨⟨by linarith [h.2], by linarith [h.1]⟩, fun i => ⟨(h' i).2, (h' i).1⟩⟩

theorem thm3_8_all_twins_proved (w : ℝ) (p1 p2 : Fin L → ℝ) (hw : 0 < w ∧ w < 1) (hp1 : ∀ i, 0 < p1 i ∧ p1 i < 1)
    (hp2 : ∀ i, 0 < p2 i ∧ p2 i < 1) (hne : p1 ≠ p2) :
    ∃ a b : ℝ, (0 < a ∧ a < w ∧ w < b ∧ b < 1) ∧ (∀ w', IsTwin w w' 1 p1 p2 ↔ w' ∈ Set.Icc a b) ∧
      ∀ w', IsTwin w w' (-1) p1 p2 ↔ w' ∈ Set.Icc (1 - b) (1 - a) := by
  classical
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
  let F := Finset.univ.filter fun i => p1 i ≠ p2 i
  have hmem (i) : i ∈ F ↔ p1 i ≠ p2 i := by simp [F]
  have hF : F.Nonempty := ⟨i₀, (hmem i₀).mpr hi₀⟩
  have hsite (i : Fin L) (hi : p1 i ≠ p2 i) := site_interval w hw p1 p2 i (hp1 i) (hp2 i) hi
  choose! a b ha hb h using hsite
  have hset (v : ℝ) : IsTwin w v 1 p1 p2 ↔ v ∈ Set.Icc (F.sup' hF a) (F.inf' hF b) := by
    rw [Set.mem_Icc, Finset.sup'_le_iff, Finset.le_inf'_iff]
    constructor
    · rintro ⟨hv, hx⟩
      exact ⟨fun i hi => ((h i ((hmem i).mp hi) v hv).mp (hx i)).1, fun i hi => ((h i ((hmem i).mp hi) v hv).mp (hx i)).2⟩
    · rintro ⟨h1, h2⟩
      have hv : 0 < v ∧ v < 1 := ⟨(ha i₀ hi₀).trans_le (h1 i₀ ((hmem i₀).mpr hi₀)),
        (h2 i₀ ((hmem i₀).mpr hi₀)).trans_lt (hb i₀ hi₀)⟩
      refine ⟨hv, fun i => ?_⟩
      by_cases hi : p1 i = p2 i
      · have e1 : twinHigh w v 1 p1 p2 i = p2 i := by rw [twinHigh, hi]; ring
        have e2 : twinLow w v 1 p1 p2 i = p2 i := by rw [twinLow, hi]; ring
        rw [e1, e2]
        exact ⟨⟨(hp2 i).1.le, (hp2 i).2.le⟩, ⟨(hp2 i).1.le, (hp2 i).2.le⟩⟩
      · exact (h i hi v hv).mpr ⟨h1 i ((hmem i).mpr hi), h2 i ((hmem i).mpr hi)⟩
  obtain ⟨l, r, hl, hr, hI⟩ := thm3_8_interval_proved w p1 p2 hw hp1 hp2
  have hlr := hl.trans hr
  have h1 := (hset l).mp (hI l ⟨le_rfl, hlr.le⟩)
  have h2 := (hset r).mp (hI r ⟨hlr.le, le_rfl⟩)
  refine ⟨F.sup' hF a, F.inf' hF b, ⟨(ha i₀ hi₀).trans_le (Finset.le_sup' a ((hmem i₀).mpr hi₀)), h1.1.trans_lt hl, hr.trans_le h2.2,
    (Finset.inf'_le b ((hmem i₀).mpr hi₀)).trans_lt (hb i₀ hi₀)⟩, hset, fun v => ?_⟩
  rw [isTwin_neg, hset, Set.mem_Icc, Set.mem_Icc]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem thm3_8_no_contrast_proved (w : ℝ) (p : Fin L → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1) (w' s : ℝ) :
    IsTwin w w' s p p ↔ 0 < w' ∧ w' < 1 := by
  refine ⟨fun h => h.1, fun h => ⟨h, fun i => ?_⟩⟩
  have e1 : twinHigh w w' s p p i = p i := by rw [twinHigh]; ring
  have e2 : twinLow w w' s p p i = p i := by rw [twinLow]; ring
  rw [e1, e2]
  exact ⟨⟨(hp i).1.le, (hp i).2.le⟩, ⟨(hp i).1.le, (hp i).2.le⟩⟩

private lemma log_odds_ne (w v : ℝ) (hw : 0 < w ∧ w < 1) (hv : 0 < v ∧ v < 1) (h1 : v ≠ w) (h2 : v ≠ 1 - w) :
    |Real.log (v / (1 - v))| ≠ |Real.log (w / (1 - w))| := by
  have hw' := sub_pos.mpr hw.2
  have hv' := sub_pos.mpr hv.2
  intro h
  rcases abs_eq_abs.mp h with h | h
  · have := Real.log_injOn_pos (div_pos hv.1 hv') (div_pos hw.1 hw') h
    rw [div_eq_div_iff hv'.ne' hw'.ne'] at this
    exact h1 (by linarith)
  · rw [← Real.log_inv, inv_div] at h
    have := Real.log_injOn_pos (div_pos hv.1 hv') (div_pos hw' hw.1) h
    rw [div_eq_div_iff hv'.ne' hw.1.ne'] at this
    exact h2 (by linarith)

theorem thm3_8_not_identified_proved (w : ℝ) (p1 p2 : Fin L → ℝ) (hw : 0 < w ∧ w < 1) (hp1 : ∀ i, 0 < p1 i ∧ p1 i < 1)
    (hp2 : ∀ i, 0 < p2 i ∧ p2 i < 1) :
    ∃ (w' : ℝ) (p1' p2' : Fin L → ℝ), (0 < w' ∧ w' < 1) ∧
      (∀ i, p1' i ∈ Set.Icc (0 : ℝ) 1 ∧ p2' i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i, condE (twoState w' p1' p2') Finset.univ (fun x => ind (x i)) =
        condE (twoState w p1 p2) Finset.univ (fun x => ind (x i))) ∧
      (∀ i j, i ≠ j → condCov (twoState w' p1' p2') Finset.univ i j = condCov (twoState w p1 p2) Finset.univ i j) ∧
      w' ≠ w ∧ w' ≠ 1 - w ∧ |Real.log (w' / (1 - w'))| ≠ |Real.log (w / (1 - w))| := by
  obtain ⟨l, r, hl, hr, hI⟩ := thm3_8_interval_proved w p1 p2 hw hp1 hp2
  obtain ⟨v, hv, hv'⟩ := ((Set.Icc_infinite (hl.trans hr)).sdiff (Set.toFinite {w, 1 - w})).nonempty
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hv'
  obtain ⟨h01, hx⟩ := hI v hv
  obtain ⟨hm, hc⟩ := thm3_8_twins_proved w v 1 p1 p2 hw h01 (Or.inl rfl)
  exact ⟨v, _, _, h01, hx, hm, hc, hv'.1, hv'.2, log_odds_ne w v hw h01 hv'.1 hv'.2⟩

end RnaCone
