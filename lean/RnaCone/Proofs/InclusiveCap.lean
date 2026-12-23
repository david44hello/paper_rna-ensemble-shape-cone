-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RnaCone.Proofs.CountConcavity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section
namespace RnaCone
open Finset
variable {L : ℕ}

namespace Counts

lemma avg_pair (p : Fin L → ℝ) (i j : Fin L) (hij : i ≠ j)
    (T : Finset (Fin L)) (hi : i ∉ T) (hj : j ∉ T) (F : ℕ → Bool → Bool → ℝ) :
    avg p (fun x => F (hits x T) (x i) (x j)) =
      (1 - p i) * ((1 - p j) * avg p (fun x => F (hits x T) false false) +
        p j * avg p (fun x => F (hits x T) false true)) +
      p i * ((1 - p j) * avg p (fun x => F (hits x T) true false) +
        p j * avg p (fun x => F (hits x T) true true)) := by
  have h (b : Bool) := avg_split p j (fun x c => F (hits x T) b c)
    (by intro x c; rw [hits_flip T j hj])
  rw [avg_split p i (fun x b => F (hits x T) b (x j))
    (by intro x b; rw [hits_flip T i hi]; simp [flipAt, hij.symm]), h false, h true]

lemma hits_pair_nat (x : Read L) (i j : Fin L) (hij : i ≠ j) :
    hits x {i,j} = (if x j then 1 else 0) + (if x i then 1 else 0) := by
  cases hi : x i <;> cases hj : x j <;> simp [hits, filter_insert, filter_singleton, hi, hj, hij]

/-- Split the constrained sum into its four focal cells. -/
lemma cap_average (p : Fin L → ℝ) (i j : Fin L) (hij : i ≠ j)
    (m t : ℕ) (g : Bool → Bool → ℝ) :
    let T := (univ.erase i).erase j
    (∑ x ∈ univ.filter (fun x => m ≤ hits x T ∧ hits x univ ≤ t+1),
        g (x i) (x j) * prodBern p x) =
      (1-p i) * ((1-p j) * (g false false * band p T m (t+2)) +
        p j * (g false true * band p T m (t+1))) +
      p i * ((1-p j) * (g true false * band p T m (t+1)) + p j * (g true true * band p T m t)) := by
  intro T
  let F := fun (r : ℕ) (b c : Bool) =>
    g b c * (if m ≤ r ∧ r + ((if c then 1 else 0) + (if b then 1 else 0)) ≤ t+1 then 1 else 0)
  have h (b c : Bool) :
      avg p (fun x => F (hits x T) b c) =
        g b c * band p T m (t+2-((if c then 1 else 0) + (if b then 1 else 0))) := by
    rw [band, ← avg_scale]
    congr 1
    funext x
    dsimp only [F]
    have he (r : ℕ) : (m ≤ r ∧ r + ((if c then 1 else 0) + (if b then 1 else 0)) ≤ t+1) ↔
        (m ≤ r ∧ r < t+2-((if c then 1 else 0) + (if b then 1 else 0))) := by omega
    simp only [he]
  trans avg p (fun x => F (hits x T) (x i) (x j))
  · rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    dsimp only [F]
    rw [hits_split x i j hij, hits_pair_nat x i j hij]
    unfold T
    split <;> simp
  · rw [avg_pair p i j hij T (by simp [T]) (by simp [T]) F, h, h, h, h]
    simp

lemma cap_sign (a b u v z : ℝ) (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1)
    (hu : 0 ≤ u) (hv : 0 < v) (hz : 0 ≤ z) (hd : u*z < v^2) :
    let d := (1-a)*((1-b)*u + b*v) + a*((1-b)*v + b*z)
    a*(b*z) / d - a*((1-b)*v + b*z) / d * (((1-a)*(b*v) + a*(b*z)) / d) < 0 := by
  intro d
  have ha0 := ha.1
  have hb0 := hb.1
  have ha1 := sub_pos.mpr ha.2
  have hb1 := sub_pos.mpr hb.2
  have hd' : 0 < d := by unfold d; positivity
  have he : a*(b*z) / d - a*((1-b)*v + b*z) / d * (((1-a)*(b*v) + a*(b*z)) / d) =
      a*(1-a)*b*(1-b)*(u*z - v^2) / d^2 := by
    field_simp
    unfold d
    ring
  rw [he]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hd))
    (pow_pos hd' 2)

end Counts
open Counts


theorem thm3_5_inclusive_cap_proved (p : Fin L → ℝ) (hp : ∀ l, 0 < p l ∧ p l < 1) (i j : Fin L)
    (hij : i ≠ j) (m₀ Mmax : ℕ) (hm₀ : m₀ + 2 ≤ L) (h₁ : m₀ + 1 ≤ Mmax) (h₂ : Mmax < L) :
    condCov (prodBern p) (Finset.univ.filter fun x =>
      m₀ ≤ hits x ((Finset.univ.erase i).erase j) ∧ hits x Finset.univ ≤ Mmax) i j < 0 := by
  obtain _ | t := Mmax
  · omega
  let T := (univ.erase i).erase j
  have hcard : T.card = L - 1 - 1 := by
    unfold T
    rw [card_erase_of_mem (mem_erase.mpr ⟨hij.symm, mem_univ j⟩), card_erase_of_mem (mem_univ i),
      card_univ, Fintype.card_fin]
  have hm : m₀ ≤ t := by omega
  have ht : t ≤ T.card := by omega
  have hmid : 0 < band p T m₀ (t+1) := by
    rw [band_step p T m₀ t hm]
    exact add_pos_of_nonneg_of_pos (band_nonneg p hp T _ _) (pm_pos p hp T t ht)
  have hmass := cap_average p i j hij m₀ t (fun _ _ => 1)
  have hpair := cap_average p i j hij m₀ t (fun b c => ind b * ind c)
  have hleft := cap_average p i j hij m₀ t (fun b _ => ind b)
  have hright := cap_average p i j hij m₀ t (fun _ c => ind c)
  simp only [one_mul] at hmass
  simp only [condCov, condE, massOf]
  rw [hmass, hpair, hleft, hright]
  simp only [ind, Bool.false_eq_true, ↓reduceIte, one_mul, zero_mul, mul_zero, add_zero, zero_add]
  exact cap_sign _ _ _ _ _ (hp i) (hp j) (band_nonneg p hp T m₀ (t+2)) hmid
    (band_nonneg p hp T m₀ t) (by rw [mul_comm]; exact band_strict p hp T m₀ t hm ht)

theorem thm3_5_inclusive_cap_boundary_proved (p : Fin L → ℝ) (hp : ∀ l, 0 < p l ∧ p l < 1) (i j : Fin L) (hij : i ≠ j)
    (m₀ : ℕ) (hm₀ : m₀ + 2 ≤ L) :
    0 < massOf (prodBern p) (Finset.univ.filter fun x =>
        m₀ ≤ hits x ((Finset.univ.erase i).erase j) ∧ hits x Finset.univ ≤ m₀) ∧
      condCov (prodBern p) (Finset.univ.filter fun x =>
        m₀ ≤ hits x ((Finset.univ.erase i).erase j) ∧ hits x Finset.univ ≤ m₀) i j = 0 := by
  let A := univ.filter fun x =>
    m₀ ≤ hits x ((univ.erase i).erase j) ∧ hits x univ ≤ m₀
  have hprod (x : Fin L → Bool) : 0 < prodBern p x :=
    prod_pos fun l _ => by split_ifs; exacts [(hp l).1, sub_pos.mpr (hp l).2]
  -- a read with exactly `m₀` mutated sites away from the focal pair
  have hcard : m₀ ≤ ((univ.erase i).erase j).card := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hij.symm, mem_univ j⟩), card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    omega
  obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq hcard
  have hh (S : Finset (Fin L)) (hS : T ⊆ S) : hits (fun l => decide (l ∈ T)) S = m₀ := by
    rw [hits, ← hTc]
    congr 1
    ext l
    simp only [mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hS h, h⟩⟩
  refine ⟨sum_pos' (fun x _ => (hprod x).le) ⟨fun l => decide (l ∈ T), mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, hprod _⟩, ?_⟩
  · exact (hh _ hT).ge
  · exact (hh _ (subset_univ T)).le
  have hzero (x) (hx : x ∈ A) : ind (x i) = 0 := by
    obtain ⟨hl, hr⟩ := (mem_filter.mp hx).2
    rw [hits_split x i j hij, hits_pair_nat x i j hij] at hr
    cases he : x i
    · rfl
    · rw [he] at hr
      simp only [↓reduceIte] at hr
      omega
  have hz (g : Read L → ℝ) (hg : ∀ x ∈ A, g x = 0) : condE (prodBern p) A g = 0 := by
    rw [condE, sum_eq_zero fun x hx => by rw [hg x hx, zero_mul], zero_div]
  rw [condCov, hz (fun x => ind (x i) * ind (x j)) (fun x hx => by rw [hzero x hx, zero_mul]),
    hz (fun x => ind (x i)) hzero, zero_mul, sub_zero]

end RnaCone
