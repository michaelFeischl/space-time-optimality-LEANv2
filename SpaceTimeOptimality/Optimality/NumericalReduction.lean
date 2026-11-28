/-
Copyright (c) 2026. All rights reserved.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The arithmetic implication from the estimator recurrence and increment bound to finite-window reduction. -/

public section

namespace SpaceTimeOptimality.Optimality

/-- A recurrence with a controlled window of perturbations has a reduced value
in that window whenever the averaging coefficient meets the target. -/
theorem exists_reduced_energy_in_window
    (E D : ℕ → ℝ) (j L : ℕ) (a B c q : ℝ)
    (hL : 0 < L) (ha0 : 0 ≤ a) (ha1 : a < 1) (hB : 0 ≤ B)
    (hE : ∀ i, 0 ≤ E i)
    (hrec : ∀ i, E (i + 1) ≤ a * E i + B * (D i) ^ 2)
    (hwindow : (∑ i ∈ Finset.range L, (D (j + i)) ^ 2) ≤ c * E j)
    (hcoeff : a + B * c ≤ (1 - a) * (L : ℝ) * q) :
    ∃ i, 1 ≤ i ∧ i ≤ L ∧ E (j + i) ≤ q * E j := by
  let S : ℝ := ∑ i ∈ Finset.range L, E (j + i + 1)
  let P : ℝ := ∑ i ∈ Finset.range L, E (j + i)
  let W : ℝ := ∑ i ∈ Finset.range L, (D (j + i)) ^ 2
  have hshift (n : ℕ) :
      (∑ i ∈ Finset.range n, E (j + i + 1)) + E j =
        (∑ i ∈ Finset.range n, E (j + i)) + E (j + n) := by
    induction n with
    | zero => simp
    | succ n ih =>
        simp only [Finset.sum_range_succ]
        rw [Nat.add_assoc j n 1]
        linarith only [ih]
  have hSP : S + E j = P + E (j + L) := hshift L
  have hSPa : a * (S + E j) = a * (P + E (j + L)) :=
    congrArg (fun x : ℝ => a * x) hSP
  have hsum : S ≤ a * P + B * W := by
    dsimp [S, P, W]
    calc
      (∑ i ∈ Finset.range L, E (j + i + 1)) ≤
          ∑ i ∈ Finset.range L,
            (a * E (j + i) + B * (D (j + i)) ^ 2) := by
            apply Finset.sum_le_sum
            intro i hi
            simpa only [Nat.add_assoc] using hrec (j + i)
      _ = a * (∑ i ∈ Finset.range L, E (j + i)) +
          B * (∑ i ∈ Finset.range L, (D (j + i)) ^ 2) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  have hpert : B * W ≤ B * (c * E j) :=
    mul_le_mul_of_nonneg_left hwindow hB
  have hweighted : (1 - a) * S + a * E (j + L) ≤
      (a + B * c) * E j := by
    nlinarith only [hSPa, hsum, hpert]
  have hcoeffE : (a + B * c) * E j ≤
      ((1 - a) * (L : ℝ) * q) * E j :=
    mul_le_mul_of_nonneg_right hcoeff (hE j)
  have hnonneg : 0 ≤ a * E (j + L) := mul_nonneg ha0 (hE _)
  have hS : S ≤ (L : ℝ) * (q * E j) := by
    have hmul : (1 - a) * S ≤ (1 - a) * ((L : ℝ) * (q * E j)) := by
      nlinarith only [hweighted, hcoeffE, hnonneg]
    exact (mul_le_mul_iff_of_pos_left (sub_pos.mpr ha1)).mp hmul
  by_contra hnone
  have hgt (i : ℕ) (hi : i ∈ Finset.range L) :
      q * E j < E (j + i + 1) := by
    apply lt_of_not_ge
    intro hle
    apply hnone
    refine ⟨i + 1, Nat.succ_le_succ (Nat.zero_le i), ?_, ?_⟩
    · exact Finset.mem_range.mp hi
    · simpa only [Nat.add_assoc] using hle
  have hstrict :
      (∑ _i ∈ Finset.range L, q * E j) < S := by
    dsimp [S]
    apply Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hL⟩
    exact hgt
  have hconst : (∑ _i ∈ Finset.range L, q * E j) =
      (L : ℝ) * (q * E j) := by simp
  rw [hconst] at hstrict
  exact (not_lt_of_ge hS) hstrict

end SpaceTimeOptimality.Optimality
