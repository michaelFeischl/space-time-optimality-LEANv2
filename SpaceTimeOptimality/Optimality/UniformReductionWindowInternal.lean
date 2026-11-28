module

public import SpaceTimeOptimality.Optimality.NumericalReduction
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-! Uniform choice of a finite averaging window in nested refinement. -/

public section

open Filter Topology

namespace SpaceTimeOptimality.Optimality

/-- Choose a single block length using only the contraction parameters and
the sublinear coefficient, before choosing data or a mesh sequence. -/
theorem exists_reduction_window_coefficient_of_sublinear
    (a B rate : ℝ) (ha' : a < 1) (hrate : 0 < rate)
    (c : ℕ → ℝ) (hc : Tendsto (fun n : ℕ => c n / (n : ℝ)) atTop (𝓝 0)) :
    ∃ n : ℕ, a+B*c n ≤ (1-a)*((n+1 : ℕ) : ℝ)*rate^2 := by
  have hlim : Tendsto (fun n : ℕ => (a + B * c n) / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [add_div, mul_div_assoc, mul_zero, add_zero] using
      (tendsto_const_div_atTop_nhds_zero_nat a).add (hc.const_mul B)
  have htarget : 0 < (1 - a) * rate ^ 2 := mul_pos (sub_pos.mpr ha') (sq_pos_of_pos hrate)
  obtain ⟨n, hn, hcoeff⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    (hlim.eventually (gt_mem_nhds htarget))).exists
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsmall := (div_lt_iff₀ hnpos).mp hcoeff
  have hbound : a + B * c n ≤ (1 - a) * ((n + 1 : ℕ) : ℝ) * rate ^ 2 := by
    push_cast
    nlinarith only [hsmall, htarget]
  exact ⟨n,hbound⟩

/-- Sublinear growth of the block coefficient gives one reduction length for
every estimator sequence obeying the squared recurrence and increment bound. -/
theorem exists_uniform_reduction_window_of_sublinear
    (a B rate : ℝ) (ha : 0 ≤ a) (ha' : a < 1) (hB : 0 ≤ B) (hrate : 0 < rate)
    (c : ℕ → ℝ) (hc : Tendsto (fun n : ℕ => c n / (n : ℝ)) atTop (𝓝 0)) :
    ∃ L : ℕ, 0 < L ∧ ∀ (η D : ℕ → ℝ),
      (∀ j, 0 ≤ η j) →
      (∀ j, η (j + 1) ^ 2 ≤ a * η j ^ 2 + B * D j ^ 2) →
      (∀ j N, (∑ i ∈ Finset.range (N + 1), D (j + i) ^ 2) ≤ c N * η j ^ 2) →
      ∀ j, ∃ i, 1 ≤ i ∧ i ≤ L ∧ η (j + i) ≤ rate * η j := by
  obtain ⟨n,hbound⟩ := exists_reduction_window_coefficient_of_sublinear a B rate ha' hrate c hc
  refine ⟨n + 1, Nat.succ_pos _, ?_⟩
  intro η D hη hrec hblock j
  obtain ⟨i, hi, hiL, hred⟩ := exists_reduced_energy_in_window
    (fun m => η m ^ 2) D j (n + 1) a B (c n) (rate ^ 2) (Nat.succ_pos _)
    ha ha' hB (fun m => sq_nonneg _) hrec (hblock j n) hbound
  refine ⟨i, hi, hiL, ?_⟩
  exact (sq_le_sq₀ (hη _) (mul_nonneg hrate.le (hη j))).mp (by simpa [mul_pow] using hred)

end SpaceTimeOptimality.Optimality
