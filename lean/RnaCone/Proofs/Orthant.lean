-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RnaCone.Defs.Model
public import RnaCone.Defs.Program
public import RnaCone.Defs.Extra

/-!
# Remark 3.3: the diagonal completion and the orthant statistic

* `rem3_3_completion_proved`: a symmetric matrix with nonnegative off-diagonal entries,
  completed with its off-diagonal row sums on the diagonal, lies in `K_DNN`. The quadratic
  form is `xᵀ N x = (1/2) Σ_{i ≠ j} M_ij (x_i + x_j)²`.
* `rem3_3_free_eq_orth_proved`: over the cap-free cone the program value `t*` equals the
  orthant statistic `Z_orth`.
-/

public section

namespace RnaCone

open Matrix

variable {L : ℕ}

/-! ## The diagonal completion -/

/-- Summing against the off-diagonal part of `M` is summing over `j ≠ i`. -/
lemma orth_offDiag_sum (M : Matrix (Fin L) (Fin L) ℝ) (i : Fin L) (g : Fin L → ℝ) :
    ∑ j, (if i = j then 0 else M i j) * g j = ∑ j ∈ Finset.univ.erase i, M i j * g j := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_left rfl, zero_mul, zero_add]
  exact Finset.sum_congr rfl fun j hj => by rw [ite_eq_right (Finset.ne_of_mem_erase hj).symm]

/-- Row `i` of the completion applied to `x` is `Σ_j f_ij (x_i + x_j)`, `f` the off-diagonal
part of `M`. -/
lemma orth_completion_row (M : Matrix (Fin L) (Fin L) ℝ) (x : Fin L → ℝ) (i : Fin L) :
    ∑ j, (if i = j then ∑ l ∈ Finset.univ.erase i, M i l else M i j) * x j =
      ∑ j, (if i = j then 0 else M i j) * (x i + x j) := by
  rw [orth_offDiag_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_left rfl]
  have hrest : ∑ j ∈ Finset.univ.erase i,
      (if i = j then ∑ l ∈ Finset.univ.erase i, M i l else M i j) * x j =
        ∑ j ∈ Finset.univ.erase i, M i j * x j :=
    Finset.sum_congr rfl fun j hj => by rw [ite_eq_right (Finset.ne_of_mem_erase hj).symm]
  rw [hrest, Finset.sum_mul]
  simp only [mul_add, Finset.sum_add_distrib]

/-- The quadratic form of the completion is nonnegative. -/
lemma orth_completion_quad_nonneg (M : Matrix (Fin L) (Fin L) ℝ) (hM : M.IsSymm)
    (hoff : ∀ i j, i ≠ j → 0 ≤ M i j) (x : Fin L → ℝ) :
    0 ≤ star x ⬝ᵥ ((Matrix.of fun i j =>
      if i = j then ∑ l ∈ Finset.univ.erase i, M i l else M i j) *ᵥ x) := by
  set f : Fin L → Fin L → ℝ := fun i j => if i = j then 0 else M i j with hf
  have hfsymm : ∀ i j, f j i = f i j := by
    intro i j
    simp only [hf]
    by_cases h : i = j
    · subst h; rfl
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, hM.apply i j]
  have hfnn : ∀ i j, 0 ≤ f i j := by
    intro i j
    simp only [hf]
    split_ifs with h
    · exact le_rfl
    · exact hoff i j h
  have hQ : star x ⬝ᵥ ((Matrix.of fun i j =>
      if i = j then ∑ l ∈ Finset.univ.erase i, M i l else M i j) *ᵥ x) =
        ∑ i, ∑ j, f i j * (x i * (x i + x j)) := by
    simp only [dotProduct, mulVec, Matrix.of_apply, star_trivial, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [orth_completion_row, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hswap : ∑ i, ∑ j, f i j * (x i * (x i + x j)) =
      ∑ i, ∑ j, f i j * (x j * (x j + x i)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hfsymm]
  have htwo : 2 * ∑ i, ∑ j, f i j * (x i * (x i + x j)) =
      ∑ i, ∑ j, f i j * (x i + x j) ^ 2 := by
    have hAB : 2 * ∑ i, ∑ j, f i j * (x i * (x i + x j)) =
        ∑ i, ∑ j, f i j * (x i * (x i + x j)) + ∑ i, ∑ j, f i j * (x j * (x j + x i)) := by
      rw [← hswap]; ring
    rw [hAB, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hsq : 0 ≤ ∑ i, ∑ j, f i j * (x i + x j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (hfnn i j) (sq_nonneg _)
  rw [hQ]
  linarith

/-- Remark 3.3: a symmetric matrix with nonnegative off-diagonal entries, completed with its
off-diagonal row sums on the diagonal, lies in `K_DNN`. -/
theorem rem3_3_completion_proved (M : Matrix (Fin L) (Fin L) ℝ) (hM : M.IsSymm)
    (hoff : ∀ i j, i ≠ j → 0 ≤ M i j) :
    InKdnn (Matrix.of fun i j => if i = j then ∑ l ∈ Finset.univ.erase i, M i l else M i j) := by
  refine ⟨PosSemidef.of_dotProduct_mulVec_nonneg ?_ (orth_completion_quad_nonneg M hM hoff), ?_⟩
  · rw [isHermitian_iff_isSymm]
    refine IsSymm.ext fun i j => ?_
    simp only [Matrix.of_apply]
    by_cases h : i = j
    · subst h; rfl
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, hM.apply i j]
  · intro i j
    simp only [Matrix.of_apply]
    split_ifs with h
    · exact Finset.sum_nonneg fun l hl => hoff i l (Finset.ne_of_mem_erase hl).symm
    · exact hoff i j h

/-! ## The orthant statistic -/

lemma orth_zOrth_nonneg (P : Finset (Fin L × Fin L)) (Chat sig : Fin L → Fin L → ℝ) :
    0 ≤ zOrth P Chat sig :=
  (Finset.le_fold_max _).2 (Or.inl le_rfl)

lemma orth_le_zOrth (P : Finset (Fin L × Fin L)) (Chat sig : Fin L → Fin L → ℝ)
    {ij : Fin L × Fin L} (hij : ij ∈ P) :
    max 0 (-(Chat ij.1 ij.2) / sig ij.1 ij.2) ≤ zOrth P Chat sig :=
  (Finset.le_fold_max _).2 (Or.inr ⟨ij, hij, le_rfl⟩)

/-- Every feasible value of the cap-free program is at least `Z_orth`. -/
lemma orth_zOrth_le (P : Finset (Fin L × Fin L)) (Chat sig : Fin L → Fin L → ℝ)
    (hsig : ∀ ij ∈ P, 0 < sig ij.1 ij.2) {t : ℝ} (ht0 : 0 ≤ t) {S : Matrix (Fin L) (Fin L) ℝ}
    (hS : InKdnn S) (hSP : ∀ ij ∈ P, |S ij.1 ij.2 - Chat ij.1 ij.2| ≤ t * sig ij.1 ij.2) :
    zOrth P Chat sig ≤ t := by
  refine (Finset.fold_max_le _).2 ⟨ht0, fun ij hij => max_le ht0 ?_⟩
  rw [div_le_iff₀ (hsig ij hij)]
  have h1 := hSP ij hij
  have h2 := hS.2 ij.1 ij.2
  have h3 := le_abs_self (S ij.1 ij.2 - Chat ij.1 ij.2)
  linarith

/-- `Z_orth` is feasible for the cap-free program: clip `Ĉ` at zero on `P`, symmetrize, and
complete the diagonal. -/
lemma orth_feasible (P : Finset (Fin L × Fin L)) (Chat sig : Fin L → Fin L → ℝ)
    (hP : ∀ ij ∈ P, ij.1 < ij.2) (hsig : ∀ ij ∈ P, 0 < sig ij.1 ij.2) :
    ∃ S : Matrix (Fin L) (Fin L) ℝ, InKdnn S ∧
      ∀ ij ∈ P, |S ij.1 ij.2 - Chat ij.1 ij.2| ≤ zOrth P Chat sig * sig ij.1 ij.2 := by
  set M : Matrix (Fin L) (Fin L) ℝ := Matrix.of fun i j =>
    if (i, j) ∈ P then max (Chat i j) 0 else if (j, i) ∈ P then max (Chat j i) 0 else 0
    with hMdef
  have hMsymm : M.IsSymm := by
    refine IsSymm.ext fun i j => ?_
    simp only [hMdef, Matrix.of_apply]
    by_cases h1 : (i, j) ∈ P
    · by_cases h2 : (j, i) ∈ P
      · exact ((lt_asymm (hP _ h1)) (hP _ h2)).elim
      · simp [h1, h2]
    · simp [h1]
  have hMnn : ∀ i j, 0 ≤ M i j := by
    intro i j
    simp only [hMdef, Matrix.of_apply]
    split_ifs <;> simp
  refine ⟨_, rem3_3_completion_proved M hMsymm (fun i j _ => hMnn i j), ?_⟩
  rintro ⟨i, j⟩ hij
  have hne : i ≠ j := ne_of_lt (hP _ hij)
  have hs : 0 < sig i j := hsig _ hij
  have hz := orth_le_zOrth P Chat sig hij
  have hz0 := orth_zOrth_nonneg P Chat sig
  dsimp only at hz ⊢
  simp only [Matrix.of_apply, ite_eq_right hne, hMdef, ite_eq_left hij]
  rcases le_or_gt 0 (Chat i j) with hc | hc
  · rw [max_eq_left hc, sub_self, abs_zero]
    exact mul_nonneg hz0 hs.le
  · rw [max_eq_right hc.le, zero_sub, abs_neg, abs_of_neg hc]
    have hdiv : -(Chat i j) / sig i j ≤ zOrth P Chat sig := (le_max_right _ _).trans hz
    rwa [div_le_iff₀ hs] at hdiv

/-- Remark 3.3: over the cap-free cone the program value equals the orthant statistic, for far
pairs `i < j` with positive standard errors. -/
theorem rem3_3_free_eq_orth_proved (P : Finset (Fin L × Fin L)) (Chat sig : Fin L → Fin L → ℝ)
    (hP : ∀ ij ∈ P, ij.1 < ij.2) (hsig : ∀ ij ∈ P, 0 < sig ij.1 ij.2) :
    tStarFree P Chat sig = zOrth P Chat sig := by
  obtain ⟨S, hS, hSP⟩ := orth_feasible P Chat sig hP hsig
  have hmem : zOrth P Chat sig ∈ {t : ℝ | 0 ≤ t ∧ ∃ S : Matrix (Fin L) (Fin L) ℝ, InKdnn S ∧
      ∀ ij ∈ P, |S ij.1 ij.2 - Chat ij.1 ij.2| ≤ t * sig ij.1 ij.2} :=
    ⟨orth_zOrth_nonneg P Chat sig, S, hS, hSP⟩
  unfold tStarFree
  refine le_antisymm (csInf_le ⟨0, fun t ht => ht.1⟩ hmem) (le_csInf ⟨_, hmem⟩ ?_)
  rintro t ⟨ht0, S', hS', hS'P⟩
  exact orth_zOrth_le P Chat sig hsig ht0 hS' hS'P

end RnaCone
