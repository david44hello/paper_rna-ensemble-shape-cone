-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RnaCone.Defs
public import RnaCone.Proofs.Design
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! # Theorem 3.12: the surrogate ratio, its optimum under the Chernoff constraint, and the two scaling regimes -/

public section

namespace RnaCone

variable {L : ℕ}

lemma sqrt_cube {β : ℝ} (hβ : 0 < β) : √(β ^ 3) = β ^ (3 / 2 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hβ.le]
  norm_num

lemma rpow_three_halves_sq {x : ℝ} (hx : 0 < x) : (x ^ (3 / 2 : ℝ)) ^ 2 = x ^ 3 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, ← Real.rpow_natCast]
  norm_num

/-- The surrogate ratio is its `μ`-dependent factor times a constant. -/
lemma snrSurrogate_eq (w δ c m Lact : ℝ) {q N₀ μ : ℝ} (hq : 0 < q) (hN : 0 < N₀) (hμ : 0 < μ) :
    snrSurrogate w δ c q N₀ m Lact μ =
      |1 - 2 * w| * (w * (1 - w)) * δ ^ 3 / √c * q ^ (3 / 2 : ℝ) * √m * √N₀ * snrFactor q Lact μ := by
  have h : -((1 - q) * Lact * μ) / 2 = -(1 / 2 * (1 - q) * Lact * μ) := by ring
  unfold snrSurrogate survReads snrFactor
  rw [Real.mul_rpow hq.le hμ.le, Real.sqrt_mul hN.le, ← Real.exp_half, h]
  ring

lemma prefactor_pos {w δ c q N₀ m : ℝ} (hw : 0 < w ∧ w < 1) (hw2 : w ≠ 1 / 2) (hδ : 0 < δ) (hc : 0 < c) (hq : 0 < q)
    (hN : 0 < N₀) (hm : 0 < m) :
    0 < |1 - 2 * w| * (w * (1 - w)) * δ ^ 3 / √c * q ^ (3 / 2 : ℝ) * √m * √N₀ := by
  have h1 : 0 < |1 - 2 * w| := abs_pos.mpr fun h => hw2 (by linarith)
  have h2 : 0 < 1 - w := by linarith [hw.2]
  have h3 := hw.1
  positivity

lemma snrFactor_pos (q Lact : ℝ) {μ : ℝ} (hμ : 0 < μ) : 0 < snrFactor q Lact μ := by
  unfold snrFactor
  positivity

lemma snrSurrogate_pos {w δ c q N₀ m : ℝ} (Lact : ℝ) {μ : ℝ} (hw : 0 < w ∧ w < 1) (hw2 : w ≠ 1 / 2) (hδ : 0 < δ) (hc : 0 < c)
    (hq : 0 < q) (hN : 0 < N₀) (hm : 0 < m) (hμ : 0 < μ) : 0 < snrSurrogate w δ c q N₀ m Lact μ := by
  rw [snrSurrogate_eq w δ c m Lact hq hN hμ]
  exact mul_pos (prefactor_pos hw hw2 hδ hc hq hN hm) (snrFactor_pos q Lact hμ)

/-! ## The optimum -/

lemma uniqueMax_Ioc {w δ c q N₀ m : ℝ} (hw : 0 < w ∧ w < 1) (hw2 : w ≠ 1 / 2) (hδ : 0 < δ) (hc : 0 < c) (hq : 0 < q ∧ q < 1)
    (hN : 0 < N₀) (hm : 0 < m) {Lact b : ℝ} (hL : 0 < Lact) (hb : 0 < b) :
    IsUniqueMax (snrSurrogate w δ c q N₀ m Lact) (Set.Ioc 0 b) (min (3 / ((1 - q) * Lact)) b) := by
  obtain ⟨hmem, hmax⟩ := thm3_12_optimum_proved q Lact b hq hL hb
  refine ⟨hmem, fun y hy hne => ?_⟩
  rw [snrSurrogate_eq w δ c m Lact hq.1 hN hy.1, snrSurrogate_eq w δ c m Lact hq.1 hN hmem.1]
  exact mul_lt_mul_of_pos_left (hmax y hy hne) (prefactor_pos hw hw2 hδ hc hq.1 hN hm)

theorem thm3_12_design_proved (w δ c q N₀ m : ℝ) (hw : 0 < w ∧ w < 1) (hw2 : w ≠ 1 / 2) (hδ : 0 < δ) (hc : 0 < c)
    (hq : 0 < q ∧ q < 1) (hN : 0 < N₀) (hm : 0 < m) (n : ℕ) (hn : 0 < n) (M τ μmax : ℝ) (hM : 0 < M) (hτ : 0 < τ ∧ τ < 1)
    (hmax : 0 < μmax) :
    ((n : ℝ) < M → IsUniqueMax (snrSurrogate w δ c q N₀ m n) (admissibleRates n M τ μmax) (min (3 / ((1 - q) * n)) μmax)) ∧
      (M ≤ n → ∃ μt : ℝ, (μt ∈ Set.Ioo 0 (M / n) ∧ n * klBern (M / n) μt = Real.log (1 / τ)) ∧
        (∀ y ∈ Set.Ioo 0 (M / n), n * klBern (M / n) y = Real.log (1 / τ) → y = μt) ∧
        admissibleRates n M τ μmax = Set.Ioc 0 (min μt μmax) ∧
        IsUniqueMax (snrSurrogate w δ c q N₀ m n) (admissibleRates n M τ μmax) (min (min (3 / ((1 - q) * n)) μt) μmax)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · intro h
    have hF : admissibleRates n M τ μmax = Set.Ioc 0 μmax := by
      ext μ
      simp only [admissibleRates, chernoffBound, ite_eq_left h, Set.mem_ofPred_eq, Set.mem_Ioc]
      exact ⟨fun h' => ⟨h'.1, h'.2.1⟩, fun h' => ⟨h'.1, h'.2, hτ.1.le⟩⟩
    rw [hF]
    exact uniqueMax_Ioc hw hw2 hδ hc hq hN hm hn' hmax
  · intro h
    have ha : 0 < M / n ∧ M / n ≤ 1 := ⟨div_pos hM hn', (div_le_one hn').mpr h⟩
    obtain ⟨μt, ⟨hmem, hroot, hiff⟩, -⟩ := thm3_12_trunc_proved (M / n) ha n hn' τ hτ
    have hF : admissibleRates n M τ μmax = Set.Ioc 0 (min μt μmax) := by
      ext μ
      simp only [admissibleRates, chernoffBound, ite_eq_right (not_lt.mpr h), Set.mem_ofPred_eq, Set.mem_Ioc, le_min_iff]
      constructor
      · rintro ⟨h0, h1, h2⟩
        by_cases hμ : μ < M / n
        · rw [ite_eq_left hμ] at h2
          exact ⟨h0, (hiff μ ⟨h0, hμ⟩).mp h2, h1⟩
        · rw [ite_eq_right hμ] at h2
          exact absurd h2 (not_le.mpr hτ.2)
      · rintro ⟨h0, h1, h2⟩
        have hμ : μ < M / n := lt_of_le_of_lt h1 hmem.2
        rw [ite_eq_left hμ]
        exact ⟨h0, h2, (hiff μ ⟨h0, hμ⟩).mpr h1⟩
    refine ⟨μt, ⟨hmem, hroot⟩, fun y hy hy' => ?_, hF, ?_⟩
    · exact (thm3_12_kl_proved (M / n) ha).1.injOn hy hmem (mul_left_cancel₀ hn'.ne' (hy'.trans hroot.symm))
    · rw [hF, min_assoc]
      exact uniqueMax_Ioc hw hw2 hδ hc hq hN hm hn' (lt_min hmem.1 hmax)

/-! ## The scaling regimes -/

lemma snrSurrogate_sq (w δ m Lact : ℝ) {c q N₀ μ : ℝ} (hc : 0 < c) (hq : 0 < q) (hN : 0 < N₀) (hm : 0 < m) (hμ : 0 < μ) :
    snrSurrogate w δ c q N₀ m Lact μ ^ 2 =
      (|1 - 2 * w| * (w * (1 - w)) * δ ^ 3) ^ 2 * (q * μ) ^ 3 * (m * N₀ * Real.exp (-((1 - q) * Lact * μ)) / c) := by
  unfold snrSurrogate survReads
  rw [mul_pow, mul_pow, mul_pow, div_pow, Real.sq_sqrt hc.le, Real.sq_sqrt hm.le, Real.sq_sqrt (by positivity),
    rpow_three_halves_sq (mul_pos hq hμ)]
  ring

theorem thm3_12_fixed_rate_proved (w δ q : ℝ) (hw : 0 < w ∧ w < 1) (hw2 : w ≠ 1 / 2) (hδ : 0 < δ) (hq : 0 < q ∧ q < 1)
    (c₁ c₂ m β L₁ L₂ μ : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hm : 0 < m) (hβ : 0 < β) (hμ : 0 < μ) :
    (∀ N₀ : ℝ, 0 < N₀ → snrSurrogate w δ c₂ q N₀ (β ^ 3 * m) L₂ μ / snrSurrogate w δ c₁ q N₀ m L₁ μ =
      √(c₁ / c₂) * β ^ (3 / 2 : ℝ) * Real.exp (-(1 / 2 * (1 - q) * (L₂ - L₁) * μ))) ∧
    ∀ N₁ N₂ : ℝ, 0 < N₁ → 0 < N₂ → snrSurrogate w δ c₂ q N₂ (β ^ 3 * m) L₂ μ = snrSurrogate w δ c₁ q N₁ m L₁ μ →
      N₂ / N₁ = c₂ / c₁ * (β ^ 3)⁻¹ * Real.exp ((1 - q) * (L₂ - L₁) * μ) := by
  have hD : 0 < |1 - 2 * w| * (w * (1 - w)) * δ ^ 3 := by
    have h1 : 0 < |1 - 2 * w| := abs_pos.mpr fun h => hw2 (by linarith)
    have h2 : 0 < 1 - w := by linarith [hw.2]
    have h3 := hw.1
    positivity
  constructor
  · intro N₀ hN
    have hpos := snrSurrogate_pos L₁ hw hw2 hδ hc₁ hq.1 hN hm hμ
    have he : Real.exp (-(1 / 2 * (1 - q) * L₂ * μ)) =
        Real.exp (-(1 / 2 * (1 - q) * (L₂ - L₁) * μ)) * Real.exp (-(1 / 2 * (1 - q) * L₁ * μ)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hs₁ : √c₁ ≠ 0 := (Real.sqrt_pos.mpr hc₁).ne'
    have hs₂ : √c₂ ≠ 0 := (Real.sqrt_pos.mpr hc₂).ne'
    rw [div_eq_iff hpos.ne', snrSurrogate_eq w δ c₂ _ L₂ hq.1 hN hμ, snrSurrogate_eq w δ c₁ m L₁ hq.1 hN hμ,
      Real.sqrt_mul (by positivity), sqrt_cube hβ, Real.sqrt_div hc₁.le]
    unfold snrFactor
    rw [he]
    field_simp
  · intro N₁ N₂ hN₁ hN₂ h
    have hsq := congrArg (fun z : ℝ => z ^ 2) h
    beta_reduce at hsq
    rw [snrSurrogate_sq w δ _ L₂ hc₂ hq.1 hN₂ (by positivity) hμ, snrSurrogate_sq w δ m L₁ hc₁ hq.1 hN₁ hm hμ] at hsq
    have hq0 := hq.1
    have hK : (|1 - 2 * w| * (w * (1 - w)) * δ ^ 3) ^ 2 * (q * μ) ^ 3 ≠ 0 := by positivity
    have h' := mul_left_cancel₀ hK hsq
    have he : Real.exp (-((1 - q) * L₁ * μ)) =
        Real.exp ((1 - q) * (L₂ - L₁) * μ) * Real.exp (-((1 - q) * L₂ * μ)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [he] at h'
    have hE : Real.exp (-((1 - q) * L₂ * μ)) ≠ 0 := (Real.exp_pos _).ne'
    have h'' : β ^ 3 * N₂ / c₂ = N₁ * Real.exp ((1 - q) * (L₂ - L₁) * μ) / c₁ := by
      apply mul_right_cancel₀ hE
      apply mul_left_cancel₀ hm.ne'
      linear_combination h'
    have hβ3 : β ^ 3 ≠ 0 := by positivity
    field_simp at h'' ⊢
    linear_combination h''

theorem thm3_12_saturated_proved (w δ q N₀ : ℝ) (hw : 0 < w ∧ w < 1) (hw2 : w ≠ 1 / 2) (hδ : 0 < δ) (hq : 0 < q ∧ q < 1)
    (hN : 0 < N₀) (c₁ c₂ m₁ m₂ L₁ L₂ Λ : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hL₁ : 0 < L₁)
    (hL₂ : 0 < L₂) (hΛ : 0 < Λ) :
    snrSurrogate w δ c₂ q N₀ m₂ L₂ (Λ / L₂) / snrSurrogate w δ c₁ q N₀ m₁ L₁ (Λ / L₁) =
        √(c₁ / c₂) * √(m₂ / m₁) * (L₁ / L₂) ^ (3 / 2 : ℝ) ∧
      ∀ β : ℝ, 0 < β → m₂ = β ^ 3 * m₁ → L₂ = β * L₁ → √(m₂ / m₁) * (L₁ / L₂) ^ (3 / 2 : ℝ) = 1 := by
  constructor
  · have hμ₁ : 0 < Λ / L₁ := div_pos hΛ hL₁
    have hμ₂ : 0 < Λ / L₂ := div_pos hΛ hL₂
    have hpos := snrSurrogate_pos L₁ hw hw2 hδ hc₁ hq.1 hN hm₁ hμ₁
    have e₁ : 1 / 2 * (1 - q) * L₁ * (Λ / L₁) = 1 / 2 * (1 - q) * Λ := by field_simp
    have e₂ : 1 / 2 * (1 - q) * L₂ * (Λ / L₂) = 1 / 2 * (1 - q) * Λ := by field_simp
    have hs₁ : √c₁ ≠ 0 := (Real.sqrt_pos.mpr hc₁).ne'
    have hs₂ : √c₂ ≠ 0 := (Real.sqrt_pos.mpr hc₂).ne'
    have ht₁ : √m₁ ≠ 0 := (Real.sqrt_pos.mpr hm₁).ne'
    have hr₁ : L₁ ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hL₁ _).ne'
    have hr₂ : L₂ ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hL₂ _).ne'
    rw [div_eq_iff hpos.ne', snrSurrogate_eq w δ c₂ m₂ L₂ hq.1 hN hμ₂, snrSurrogate_eq w δ c₁ m₁ L₁ hq.1 hN hμ₁,
      Real.sqrt_div hc₁.le, Real.sqrt_div hm₂.le, Real.div_rpow hL₁.le hL₂.le]
    unfold snrFactor
    rw [e₁, e₂, Real.div_rpow hΛ.le hL₁.le, Real.div_rpow hΛ.le hL₂.le]
    field_simp
  · rintro β hβ rfl rfl
    have h1 : β ^ 3 * m₁ / m₁ = β ^ 3 := by field_simp
    have h2 : L₁ / (β * L₁) = β⁻¹ := by field_simp
    rw [h1, h2, sqrt_cube hβ, Real.inv_rpow hβ.le]
    exact mul_inv_cancel₀ (Real.rpow_pos_of_pos hβ _).ne'

theorem thm3_12_block_balance_proved (a b c Lact : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hsum : a + b + c ≤ Lact) :
    a * b * c / Lact ^ 3 ≤ 1 / 27 ∧
      (a * b * c / Lact ^ 3 = 1 / 27 ↔ a = Lact / 3 ∧ b = Lact / 3 ∧ c = Lact / 3) := by
  have hS : 0 < a + b + c := by positivity
  have hL : 0 < Lact := lt_of_lt_of_le hS hsum
  have hid : (a + b + c) ^ 3 - 27 * (a * b * c) =
      (a + b + c) / 2 * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) +
        3 * (a * (b - c) ^ 2 + b * (c - a) ^ 2 + c * (a - b) ^ 2) := by ring
  have h1 : 0 ≤ (a + b + c) / 2 * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) := by positivity
  have h2 : 0 ≤ 3 * (a * (b - c) ^ 2 + b * (c - a) ^ 2 + c * (a - b) ^ 2) := by positivity
  have h3 : (a + b + c) ^ 3 ≤ Lact ^ 3 := pow_le_pow_left₀ hS.le hsum 3
  have hL3 : 0 < Lact ^ 3 := by positivity
  constructor
  · rw [div_le_div_iff₀ hL3 (by norm_num)]
    linarith
  · constructor
    · intro h
      rw [div_eq_div_iff hL3.ne' (by norm_num)] at h
      have h4 : (a + b + c) / 2 * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) = 0 := by linarith
      have h5 : (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 = 0 := by
        rcases mul_eq_zero.mp h4 with h' | h'
        · linarith
        · exact h'
      have h6 : a - b = 0 := by
        have : (a - b) ^ 2 = 0 := by nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
        exact pow_eq_zero_iff (by norm_num) |>.mp this
      have h7 : b - c = 0 := by
        have : (b - c) ^ 2 = 0 := by nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
        exact pow_eq_zero_iff (by norm_num) |>.mp this
      have h8 : a + b + c = Lact := by
        have h9 : (a + b + c) ^ 3 = Lact ^ 3 := by linarith
        exact (pow_left_inj₀ hS.le hL.le (by norm_num)).mp h9
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨h4, h5, h6⟩
      rw [h4, h5, h6]
      field_simp
      norm_num

/-! ## The constant `c₃` -/

lemma block_mean {ι : Type*} (X : Finset ι) (hX : X.Nonempty) (t : ι → ℝ) (e : ℝ) :
    (∑ i ∈ X, (1 + t i * e)) / X.card = 1 + (∑ i ∈ X, t i) / X.card * e := by
  have h : (X.card : ℝ) ≠ 0 := by exact_mod_cast hX.card_pos.ne'
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul, mul_one, add_div, div_self h]
  ring

lemma cThree_eq_means (w δ : ℝ) (s : Fin L → ℝ) (A B C : Finset (Fin L)) (hA : A.Nonempty) (hB : B.Nonempty)
    (hC : C.Nonempty) :
    cThree w δ s A B C =
      w * ((1 + (∑ i ∈ A, s i) / A.card * ((1 - w) * δ)) * (1 + (∑ i ∈ B, s i) / B.card * ((1 - w) * δ)) *
          (1 + (∑ i ∈ C, s i) / C.card * ((1 - w) * δ))) +
        (1 - w) * ((1 + (∑ i ∈ A, s i) / A.card * (-(w * δ))) * (1 + (∑ i ∈ B, s i) / B.card * (-(w * δ))) *
          (1 + (∑ i ∈ C, s i) / C.card * (-(w * δ)))) := by
  have h1 (X : Finset (Fin L)) : ∑ i ∈ X, (1 + s i * (1 - w) * δ) = ∑ i ∈ X, (1 + s i * ((1 - w) * δ)) :=
    Finset.sum_congr rfl fun i _ => by ring
  have h2 (X : Finset (Fin L)) : ∑ i ∈ X, (1 - s i * w * δ) = ∑ i ∈ X, (1 + s i * (-(w * δ))) :=
    Finset.sum_congr rfl fun i _ => by ring
  have ha : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  have hb : (B.card : ℝ) ≠ 0 := by exact_mod_cast hB.card_pos.ne'
  have hc : (C.card : ℝ) ≠ 0 := by exact_mod_cast hC.card_pos.ne'
  rw [← block_mean A hA, ← block_mean B hB, ← block_mean C hC, ← block_mean A hA, ← block_mean B hB, ← block_mean C hC]
  unfold cThree
  rw [h1 A, h1 B, h1 C, h2 A, h2 B, h2 C]
  generalize (∑ i ∈ A, (1 + s i * ((1 - w) * δ))) = a₁
  generalize (∑ i ∈ B, (1 + s i * ((1 - w) * δ))) = b₁
  generalize (∑ i ∈ C, (1 + s i * ((1 - w) * δ))) = c₁
  generalize (∑ i ∈ A, (1 + s i * (-(w * δ)))) = a₂
  generalize (∑ i ∈ B, (1 + s i * (-(w * δ)))) = b₂
  generalize (∑ i ∈ C, (1 + s i * (-(w * δ)))) = c₂
  field_simp

theorem thm3_12_c3_composition_proved {L' : ℕ} (w δ : ℝ) (s : Fin L → ℝ) (s' : Fin L' → ℝ) (A B C : Finset (Fin L))
    (A' B' C' : Finset (Fin L')) (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) (hA' : A'.Nonempty) (hB' : B'.Nonempty)
    (hC' : C'.Nonempty) (h1 : (∑ i ∈ A, s i) / A.card = (∑ i ∈ A', s' i) / A'.card)
    (h2 : (∑ i ∈ B, s i) / B.card = (∑ i ∈ B', s' i) / B'.card) (h3 : (∑ i ∈ C, s i) / C.card = (∑ i ∈ C', s' i) / C'.card) :
    cThree w δ s A B C = cThree w δ s' A' B' C' ∧
      ((∀ i ∈ A ∪ B ∪ C, s i = 1) → cThree w δ s A B C = w * (1 + (1 - w) * δ) ^ 3 + (1 - w) * (1 - w * δ) ^ 3) := by
  constructor
  · rw [cThree_eq_means w δ s A B C hA hB hC, cThree_eq_means w δ s' A' B' C' hA' hB' hC', h1, h2, h3]
  · intro hs
    have hmean (X : Finset (Fin L)) (hX : X.Nonempty) (hsub : X ⊆ A ∪ B ∪ C) : (∑ i ∈ X, s i) / X.card = 1 := by
      have h : (X.card : ℝ) ≠ 0 := by exact_mod_cast hX.card_pos.ne'
      rw [Finset.sum_congr rfl fun i hi => hs i (hsub hi), Finset.sum_const, nsmul_eq_mul, mul_one, div_self h]
    rw [cThree_eq_means w δ s A B C hA hB hC, hmean A hA fun i hi => by simp [hi], hmean B hB fun i hi => by simp [hi],
      hmean C hC fun i hi => by simp [hi]]
    ring

end RnaCone
