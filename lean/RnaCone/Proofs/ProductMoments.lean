-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RnaCone.Proofs.MomentCore
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring

/-! Raw and centered moments computed by summing the product laws over full reads. -/

@[expose] public section
noncomputable section
namespace RnaCone.ReadMoments
variable {L : ℕ}

/-- Product moments of distinct sites under one product law. -/
lemma prodBern_moment (p : Fin L → ℝ) (S : Finset (Fin L)) :
    (∑ x : Fin L → Bool, (∏ i ∈ S, ind (x i)) * prodBern p x) = ∏ i ∈ S, p i := by
  let f := fun (i : Fin L) (b : Bool) =>
    (if i ∈ S then ind b else 1) * (if b then p i else 1 - p i)
  have hs (i : Fin L) : (∑ b, f i b) = if i ∈ S then p i else 1 := by
    by_cases hi : i ∈ S <;> simp [f, hi, ind]
  calc
    _ = ∑ x : Fin L → Bool, ∏ i, f i (x i) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [f, Finset.prod_mul_distrib, Fintype.prod_ite_mem, prodBern]
    _ = ∏ i, ∑ b, f i b := (Fintype.prod_sum f).symm
    _ = _ := by simp_rw [hs]; exact Fintype.prod_ite_mem S p

lemma twoState_moment (w : ℝ) (x y : Fin L → ℝ) (S : Finset (Fin L)) :
    (∑ z : Fin L → Bool, (∏ i ∈ S, ind (z i)) * twoState w x y z) =
      Moments.mix w (∏ i ∈ S, x i) (∏ i ∈ S, y i) := by
  rw [Moments.mix, ← prodBern_moment x, ← prodBern_moment y,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [twoState]
  ring

lemma twoState_mass (w : ℝ) (x y : Fin L → ℝ) :
    massOf (twoState w x y) Finset.univ = 1 := by
  simpa [massOf, Moments.mix] using twoState_moment w x y ∅

def raw1 (u : (Fin L → Bool) → ℝ) (i : Fin L) : ℝ := ∑ z, ind (z i) * u z
def raw2 (u : (Fin L → Bool) → ℝ) (i j : Fin L) : ℝ := ∑ z, ind (z i) * ind (z j) * u z
def raw3 (u : (Fin L → Bool) → ℝ) (i j k : Fin L) : ℝ :=
  ∑ z, ind (z i) * ind (z j) * ind (z k) * u z

variable {u : (Fin L → Bool) → ℝ}

lemma mean_raw (hu : massOf u Finset.univ = 1) (i : Fin L) :
    condE u Finset.univ (fun z => ind (z i)) = raw1 u i := by
  rw [condE, hu, div_one]
  rfl

lemma cov_raw (hu : massOf u Finset.univ = 1) :
    condCov u Finset.univ = Moments.cov2 (raw1 u) (raw2 u) := by
  funext i j
  simp only [condCov, condE, hu, div_one, Moments.cov2, raw1, raw2]

lemma central_raw (hu : massOf u Finset.univ = 1) :
    condCum3 u Finset.univ = Moments.cum3 (raw1 u) (raw2 u) (raw3 u) := by
  funext i j k
  let a := raw1 u i
  let b := raw1 u j
  let c := raw1 u k
  have h (z : Fin L → Bool) :
      (ind (z i) - a) * (ind (z j) - b) * (ind (z k) - c) * u z =
      ind (z i) * ind (z j) * ind (z k) * u z -
      a * (ind (z j) * ind (z k) * u z) - b * (ind (z i) * ind (z k) * u z) -
      c * (ind (z i) * ind (z j) * u z) + a*b*(ind (z k) * u z) +
      a*c*(ind (z j) * u z) + b*c*(ind (z i) * u z) - a*b*c*u z := by ring
  have hs : ∑ z, u z = 1 := hu
  simp only [condCum3, mean_raw hu]
  rw [condE, hu, div_one]
  change (∑ z, (ind (z i) - a) * (ind (z j) - b) * (ind (z k) - c) * u z) = _
  simp only [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hs]
  change raw3 u i j k - a * raw2 u j k - b * raw2 u i k - c * raw2 u i j +
    a*b*c + a*c*b + b*c*a - a*b*c*1 = _
  unfold Moments.cum3
  dsimp only [a, b, c]
  ring

lemma state_mean (w : ℝ) (x y : Fin L → ℝ) :
    raw1 (twoState w x y) = Moments.mean w x y := by
  funext i
  simpa [raw1, Moments.mean] using twoState_moment w x y {i}

lemma state_pair (w : ℝ) (x y : Fin L → ℝ) (i j : Fin L) (hij : i ≠ j) :
    raw2 (twoState w x y) i j = Moments.pair w x y i j := by
  simpa [raw2, Moments.pair, hij] using twoState_moment w x y {i,j}

lemma state_triple (w : ℝ) (x y : Fin L → ℝ) (i j k : Fin L)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    raw3 (twoState w x y) i j k = Moments.triple w x y i j k := by
  simpa [raw3, Moments.triple, hij, hik, hjk, mul_assoc] using twoState_moment w x y {i,j,k}

lemma state_cov (w : ℝ) (x y : Fin L → ℝ) (i j : Fin L) (hij : i ≠ j) :
    condCov (twoState w x y) Finset.univ i j = Moments.cov w x y i j := by
  rw [cov_raw (twoState_mass w x y), state_mean, Moments.cov2, state_pair w x y i j hij]
  rfl

end RnaCone.ReadMoments
