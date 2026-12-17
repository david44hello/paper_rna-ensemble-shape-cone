-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RnaCone.Proofs.ReadTruncation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A single-coordinate averaging identity for the product law. -/

@[expose] public section
namespace RnaCone.Counts
open Finset

variable {L : ℕ}
abbrev Read (L : ℕ) := Fin L → Bool

def avg (p : Fin L → ℝ) (g : Read L → ℝ) := ∑ x, g x * prodBern p x

def flipAt (i : Fin L) (x : Read L) : Read L := fun l => if l = i then !(x l) else x l

lemma flip_inv (i : Fin L) : Function.Involutive (flipAt i) := by
  intro x
  funext l
  by_cases hl : l = i <;> simp [flipAt, hl]

lemma hits_flip (T : Finset (Fin L)) (i : Fin L) (hi : i ∉ T) (x : Read L) :
    hits (flipAt i x) T = hits x T := by
  unfold hits
  congr 1
  exact filter_congr fun l hl => by simp [flipAt, show l ≠ i by rintro rfl; contradiction]

lemma integral_flip (p : Fin L → ℝ) (i : Fin L) (g : Read L → ℝ) :
    (∑ x, g (flipAt i x) * prodBern p (flipAt i x)) = avg p g :=
  Fintype.sum_bijective (flipAt i) (flip_inv i).bijective _ _ fun _ => rfl

lemma avg_split (p : Fin L → ℝ) (i : Fin L) (g : Read L → Bool → ℝ)
    (hg : ∀ x b, g (flipAt i x) b = g x b) :
    avg p (fun x => g x (x i)) =
      (1 - p i) * avg p (fun x => g x false) + p i * avg p (fun x => g x true) := by
  let rest := fun x : Read L => ∏ l ∈ univ.erase i, if x l then p l else 1 - p l
  have hrest (x : Read L) : rest (flipAt i x) = rest x := by
    exact prod_congr rfl fun l hl => by simp [flipAt, (mem_erase.mp hl).1]
  have hprod (x : Read L) : prodBern p x = (if x i then p i else 1 - p i) * rest x :=
    (mul_prod_erase univ (fun l => if x l then p l else 1 - p l) (mem_univ i)).symm
  let rhs := fun x => (1 - p i) * g x false + p i * g x true
  have hsum : avg p (fun x => g x (x i)) + avg p (fun x => g x (x i)) =
      avg p rhs + avg p rhs := by
    -- Pair every read with its flip.
    conv_lhs => lhs; rw [← integral_flip p i (fun x => g x (x i))]
    conv_rhs => lhs; rw [← integral_flip p i rhs]
    unfold avg
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    dsimp only [rhs]
    rw [hprod, hprod, hrest, hg, hg, hg, show flipAt i x i = !(x i) by simp [flipAt]]
    cases x i <;> simp <;> ring
  have he : avg p (fun x => g x (x i)) = avg p rhs := by linarith only [hsum]
  rw [he]
  unfold avg
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => by dsimp [rhs]; ring

lemma avg_add (p : Fin L → ℝ) (g h : Read L → ℝ) :
    avg p (fun x => g x + h x) = avg p g + avg p h := by
  simp [avg, add_mul, sum_add_distrib]

lemma avg_scale (p : Fin L → ℝ) (c : ℝ) (g : Read L → ℝ) :
    avg p (fun x => c * g x) = c * avg p g := by
  simp [avg, mul_assoc, mul_sum]

def pm (p : Fin L → ℝ) (T : Finset (Fin L)) (n : ℕ) : ℝ :=
  avg p fun x => if hits x T = n then 1 else 0

lemma pm_empty (p : Fin L → ℝ) (n : ℕ) : pm p ∅ n = if n = 0 then 1 else 0 := by
  have h : ∑ x, prodBern p x = 1 := by simpa using ReadMoments.prodBern_moment p ∅
  by_cases hn : n = 0 <;> simp [pm, avg, hits, h, hn, eq_comm (a := 0)]

lemma pm_add (p : Fin L → ℝ) (T : Finset (Fin L)) (i : Fin L) (hi : i ∉ T) (n : ℕ) :
    pm p (insert i T) n = (1 - p i) * pm p T n +
      p i * (if n = 0 then 0 else pm p T (n-1)) := by
  have h (x : Read L) : hits x (insert i T) = hits x T + if x i then 1 else 0 := by
    simpa only [erase_insert hi] using hits_erase_one x (insert i T) i (mem_insert_self _ _)
  unfold pm
  simp_rw [h]
  rw [avg_split p i (fun x b => if hits x T + (if b then 1 else 0) = n then 1 else 0)
    (by intro x b; rw [hits_flip T i hi])]
  cases n <;> simp [avg]

end RnaCone.Counts
