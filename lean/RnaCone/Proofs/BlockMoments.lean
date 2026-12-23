-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RnaCone.Defs
public import RnaCone.Proofs.ProductMoments
public import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Exact moments of centered block statistics under the two-state law -/

@[expose] public section

namespace RnaCone

variable {L : ℕ}

/-- The mean of `f` under the product law. -/
def meanBern (p : Fin L → ℝ) (f : (Fin L → Bool) → ℝ) : ℝ := ∑ x, f x * prodBern p x

lemma meanBern_const (p : Fin L → ℝ) (c : ℝ) : meanBern p (fun _ => c) = c := by
  have h : ∑ x : Fin L → Bool, prodBern p x = 1 := by simpa using ReadMoments.prodBern_moment p ∅
  rw [meanBern, ← Finset.mul_sum, h, mul_one]

/-! ## Independence of functions of disjoint sets of sites -/

/-- Under the product law a function of the sites in `S` and a function of the other sites are uncorrelated. -/
lemma meanBern_mul (p : Fin L → ℝ) (S : Finset (Fin L)) (f g : (Fin L → Bool) → ℝ)
    (hf : ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y) (hg : ∀ x y, (∀ i, i ∉ S → x i = y i) → g x = g y) :
    meanBern p (fun x => f x * g x) = meanBern p f * meanBern p g := by
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) fun _ : Fin L => Bool
  let F : ({i // i ∈ S} → Bool) → ℝ := fun y => f (e.symm (y, fun _ => false))
  let G : ({i // i ∉ S} → Bool) → ℝ := fun z => g (e.symm (fun _ => false, z))
  let P : ({i // i ∈ S} → Bool) → ℝ := fun y => ∏ i, if y i then p i else 1 - p i
  let Q : ({i // i ∉ S} → Bool) → ℝ := fun z => ∏ i, if z i then p i else 1 - p i
  have hin (y : {i // i ∈ S} → Bool) (z : {i // i ∉ S} → Bool) (i : Fin L) (hi : i ∈ S) : e.symm (y, z) i = y ⟨i, hi⟩ := by
    simp [e, Equiv.piEquivPiSubtypeProd, hi]
  have hout (y : {i // i ∈ S} → Bool) (z : {i // i ∉ S} → Bool) (i : Fin L) (hi : i ∉ S) : e.symm (y, z) i = z ⟨i, hi⟩ := by
    simp [e, Equiv.piEquivPiSubtypeProd, hi]
  have hF (y : {i // i ∈ S} → Bool) (z : {i // i ∉ S} → Bool) : f (e.symm (y, z)) = F y :=
    hf _ _ fun i hi => by rw [hin y z i hi, hin y _ i hi]
  have hG (y : {i // i ∈ S} → Bool) (z : {i // i ∉ S} → Bool) : g (e.symm (y, z)) = G z :=
    hg _ _ fun i hi => by rw [hout y z i hi, hout _ z i hi]
  have hP (y : {i // i ∈ S} → Bool) (z : {i // i ∉ S} → Bool) : prodBern p (e.symm (y, z)) = P y * Q z := by
    rw [prodBern, ← Fintype.prod_subtype_mul_prod_subtype fun i => i ∈ S]
    congr 1
    · exact Finset.prod_congr (by ext; simp) fun i _ => by rw [hin y z i i.2]
    · exact Finset.prod_congr (by ext; simp) fun i _ => by rw [hout y z i i.2]
  have hsum (h : (Fin L → Bool) → ℝ) : ∑ x, h x = ∑ y, ∑ z, h (e.symm (y, z)) := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have h1 : (∑ y, P y) * ∑ z, Q z = 1 := by
    have h := meanBern_const p 1
    simp only [meanBern, one_mul, hsum, hP] at h
    rw [Finset.sum_mul_sum]
    exact h
  have h2 : meanBern p f = (∑ y, F y * P y) * ∑ z, Q z := by
    simp only [meanBern, hsum, hF, hP]
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring
  have h3 : meanBern p g = (∑ y, P y) * ∑ z, G z * Q z := by
    simp only [meanBern, hsum, hG, hP]
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring
  have h4 : meanBern p (fun x => f x * g x) = (∑ y, F y * P y) * ∑ z, G z * Q z := by
    simp only [meanBern, hsum, hF, hG, hP]
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring
  rw [h2, h3, h4]
  linear_combination (-(∑ y, F y * P y) * ∑ z, G z * Q z) * h1

lemma meanBern_mul_three (p : Fin L → ℝ) {A B C : Finset (Fin L)} (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (f g h : (Fin L → Bool) → ℝ) (hf : ∀ x y, (∀ i ∈ A, x i = y i) → f x = f y)
    (hg : ∀ x y, (∀ i ∈ B, x i = y i) → g x = g y) (hh : ∀ x y, (∀ i ∈ C, x i = y i) → h x = h y) :
    meanBern p (fun x => f x * g x * h x) = meanBern p f * meanBern p g * meanBern p h := by
  have h1 := meanBern_mul p A f (fun x => g x * h x) hf fun x y hxy => by
    rw [hg x y fun i hi => hxy i fun hA => Finset.disjoint_left.mp hAB hA hi,
      hh x y fun i hi => hxy i fun hA => Finset.disjoint_left.mp hAC hA hi]
  have h2 := meanBern_mul p B g h hg fun x y hxy => hh x y fun i hi => hxy i fun hB => Finset.disjoint_left.mp hBC hB hi
  simp only [mul_assoc]
  rw [h1, h2]

/-! ## One block -/

/-- The block statistic centered at the numbers `m`. -/
def centered (wt m : Fin L → ℝ) (X : Finset (Fin L)) (x : Fin L → Bool) : ℝ := ∑ i ∈ X, wt i * (ind (x i) - m i)

lemma centered_congr (wt m : Fin L → ℝ) (X : Finset (Fin L)) (x y : Fin L → Bool) (h : ∀ i ∈ X, x i = y i) :
    centered wt m X x = centered wt m X y :=
  Finset.sum_congr rfl fun i hi => by rw [h i hi]

lemma meanBern_ind (p : Fin L → ℝ) (i : Fin L) : meanBern p (fun x => ind (x i)) = p i := by
  simpa [meanBern] using ReadMoments.prodBern_moment p {i}

lemma meanBern_pair (p : Fin L → ℝ) (i j : Fin L) :
    meanBern p (fun x => ind (x i) * ind (x j)) = p i * p j + if i = j then p i * (1 - p i) else 0 := by
  by_cases h : i = j
  · subst h
    have hsq (b : Bool) : ind b * ind b = ind b := by cases b <;> simp [ind]
    simp only [hsq, meanBern_ind, ite_true]
    ring
  · simpa [meanBern, h] using ReadMoments.prodBern_moment p {i, j}

lemma meanBern_centered (p wt m : Fin L → ℝ) (X : Finset (Fin L)) :
    meanBern p (centered wt m X) = ∑ i ∈ X, wt i * (p i - m i) := by
  have h (i : Fin L) : ∑ x, wt i * (ind (x i) - m i) * prodBern p x = wt i * (p i - m i) := by
    have h1 := meanBern_ind p i
    have h2 := meanBern_const p (m i)
    simp only [meanBern] at h1 h2
    rw [← h1, ← h2, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [h2]; ring
  unfold meanBern centered
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => h i

lemma meanBern_cross (p m : Fin L → ℝ) (i j : Fin L) :
    ∑ x, (ind (x i) - m i) * (ind (x j) - m j) * prodBern p x =
      (p i - m i) * (p j - m j) + if i = j then p i * (1 - p i) else 0 := by
  have h1 := meanBern_ind p i
  have h2 := meanBern_ind p j
  have h3 := meanBern_pair p i j
  have h4 := meanBern_const p 1
  simp only [meanBern, one_mul] at h1 h2 h3 h4
  have h (x : Fin L → Bool) : (ind (x i) - m i) * (ind (x j) - m j) * prodBern p x =
      ind (x i) * ind (x j) * prodBern p x - m j * (ind (x i) * prodBern p x) - m i * (ind (x j) * prodBern p x) +
        m i * m j * prodBern p x := by ring
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    h1, h2, h3, h4]
  ring

/-- The second moment of a block statistic with weights `±1`. -/
lemma meanBern_centered_sq (p wt m : Fin L → ℝ) (X : Finset (Fin L)) (hwt : ∀ i, wt i ^ 2 = 1) :
    meanBern p (fun x => centered wt m X x ^ 2) = ∑ i ∈ X, p i * (1 - p i) + (∑ i ∈ X, wt i * (p i - m i)) ^ 2 := by
  have h1 : meanBern p (fun x => centered wt m X x ^ 2) =
      ∑ i ∈ X, ∑ j ∈ X, wt i * wt j * ∑ x, (ind (x i) - m i) * (ind (x j) - m j) * prodBern p x := by
    unfold meanBern centered
    simp_rw [sq, Finset.sum_mul_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => by ring
  rw [h1]
  simp_rw [meanBern_cross, mul_add, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, ite_eq_left hi]
    linear_combination (p i * (1 - p i)) * hwt i
  · rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-! ## Three blocks under the two-state law -/

lemma condE_twoState (w : ℝ) (a b : Fin L → ℝ) (f : (Fin L → Bool) → ℝ) :
    condE (twoState w a b) Finset.univ f = w * meanBern a f + (1 - w) * meanBern b f := by
  rw [condE, ReadMoments.twoState_mass, div_one]
  simp only [meanBern, Finset.mul_sum, ← Finset.sum_add_distrib, twoState]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- The mean contrast of a block. -/
def blockContrast (wt a b : Fin L → ℝ) (X : Finset (Fin L)) : ℝ := ∑ i ∈ X, wt i * (a i - b i)

/-- The second moment of a block statistic given one state: `p` are the rates of the state, `c` is the factor of the contrast. -/
def blockSecond (wt p a b : Fin L → ℝ) (c : ℝ) (X : Finset (Fin L)) : ℝ :=
  ∑ i ∈ X, p i * (1 - p i) + (c * blockContrast wt a b X) ^ 2

variable (w : ℝ) (a b wt : Fin L → ℝ) {A B C : Finset (Fin L)}

lemma blockStat_twoState (X : Finset (Fin L)) :
    blockStat (twoState w a b) wt X = centered wt (fun i => w * a i + (1 - w) * b i) X := by
  funext x
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [condE_twoState, meanBern_ind, meanBern_ind]

lemma contrast_one (X : Finset (Fin L)) :
    ∑ i ∈ X, wt i * (a i - (w * a i + (1 - w) * b i)) = (1 - w) * blockContrast wt a b X := by
  rw [blockContrast, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma contrast_two (X : Finset (Fin L)) :
    ∑ i ∈ X, wt i * (b i - (w * a i + (1 - w) * b i)) = -w * blockContrast wt a b X := by
  rw [blockContrast, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The mean of `u_A u_B u_C`. -/
lemma mean_three_blocks (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    condE (twoState w a b) Finset.univ (fun x => blockStat (twoState w a b) wt A x * blockStat (twoState w a b) wt B x *
        blockStat (twoState w a b) wt C x) =
      w * (1 - w) * (1 - 2 * w) * (blockContrast wt a b A * blockContrast wt a b B * blockContrast wt a b C) := by
  simp only [blockStat_twoState]
  rw [condE_twoState, meanBern_mul_three a hAB hAC hBC _ _ _ (centered_congr wt _ A) (centered_congr wt _ B) (centered_congr wt _ C),
    meanBern_mul_three b hAB hAC hBC _ _ _ (centered_congr wt _ A) (centered_congr wt _ B) (centered_congr wt _ C)]
  simp only [meanBern_centered, contrast_one, contrast_two]
  ring

/-- The variance of `u_A u_B u_C`, exactly. -/
lemma var_three_blocks (hwt : ∀ i, wt i ^ 2 = 1) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    condVar (twoState w a b) Finset.univ (fun x => blockStat (twoState w a b) wt A x * blockStat (twoState w a b) wt B x *
        blockStat (twoState w a b) wt C x) =
      w * (blockSecond wt a a b (1 - w) A * blockSecond wt a a b (1 - w) B * blockSecond wt a a b (1 - w) C) +
        (1 - w) * (blockSecond wt b a b (-w) A * blockSecond wt b a b (-w) B * blockSecond wt b a b (-w) C) -
        (w * (1 - w) * (1 - 2 * w) * (blockContrast wt a b A * blockContrast wt a b B * blockContrast wt a b C)) ^ 2 := by
  have hvar (f : (Fin L → Bool) → ℝ) : condVar (twoState w a b) Finset.univ f =
      condE (twoState w a b) Finset.univ (fun x => f x ^ 2) - condE (twoState w a b) Finset.univ f ^ 2 := by
    have h2 (p : Fin L → ℝ) (c : ℝ) : meanBern p (fun x => (f x - c) ^ 2) =
        meanBern p (fun x => f x ^ 2) - 2 * c * meanBern p f + c ^ 2 := by
      have h1 := meanBern_const p 1
      simp only [meanBern, one_mul] at h1 ⊢
      have h (x : Fin L → Bool) : (f x - c) ^ 2 * prodBern p x =
          f x ^ 2 * prodBern p x - 2 * c * (f x * prodBern p x) + c ^ 2 * prodBern p x := by ring
      simp_rw [h]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, mul_one]
    rw [condVar, condE_twoState, h2, h2, condE_twoState w a b fun x => f x ^ 2]
    have h := condE_twoState w a b f
    linear_combination (2 * condE (twoState w a b) Finset.univ f) * h
  rw [hvar, mean_three_blocks w a b wt hAB hAC hBC]
  congr 1
  have hsq (x : Fin L → Bool) : (blockStat (twoState w a b) wt A x * blockStat (twoState w a b) wt B x *
      blockStat (twoState w a b) wt C x) ^ 2 = blockStat (twoState w a b) wt A x ^ 2 * blockStat (twoState w a b) wt B x ^ 2 *
        blockStat (twoState w a b) wt C x ^ 2 := by ring
  simp only [hsq]
  simp only [blockStat_twoState]
  have hc (X : Finset (Fin L)) (x y : Fin L → Bool) (h : ∀ i ∈ X, x i = y i) :
      centered wt (fun i => w * a i + (1 - w) * b i) X x ^ 2 = centered wt (fun i => w * a i + (1 - w) * b i) X y ^ 2 := by
    rw [centered_congr wt _ X x y h]
  rw [condE_twoState, meanBern_mul_three a hAB hAC hBC _ _ _ (hc A) (hc B) (hc C),
    meanBern_mul_three b hAB hAC hBC _ _ _ (hc A) (hc B) (hc C)]
  simp only [meanBern_centered_sq _ wt _ _ hwt, contrast_one, contrast_two, blockSecond]

/-- The pooled third cumulant of three disjoint blocks. -/
lemma pooled_three_blocks (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    pooled3 A B C wt (condCum3 (twoState w a b) Finset.univ) =
      w * (1 - w) * (1 - 2 * w) * (blockContrast wt a b A * blockContrast wt a b B * blockContrast wt a b C) := by
  have h := Moments.pooled3_cross hAB hAC hBC wt (Moments.contrast a b) (condCum3 (twoState w a b) Finset.univ)
    (w * (1 - w) * (1 - 2 * w)) fun i j k hij hik hjk => by
      rw [ReadMoments.central_raw (ReadMoments.twoState_mass w a b), ReadMoments.state_mean, Moments.cum3,
        ReadMoments.state_pair w a b i j hij, ReadMoments.state_pair w a b i k hik, ReadMoments.state_pair w a b j k hjk,
        ReadMoments.state_triple w a b i j k hij hik hjk]
      exact Moments.cumulant_factor w a b i j k
  calc _ = Moments.pooled3 A B C wt (condCum3 (twoState w a b) Finset.univ) := rfl
    _ = _ := by
      rw [h]
      simp only [Moments.proj, Moments.contrast, blockContrast]
      ring

end RnaCone
