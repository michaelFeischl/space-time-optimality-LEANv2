module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic

public section

namespace SpaceTimeOptimality.Optimality.Provider

/-- Reindex the one-based finite window to the manuscript's inclusive phase window. -/
theorem finiteWindow_sum_reindex {s : ℕ → ℝ} {ℓ N : ℕ} :
    (∑ i ∈ Finset.Ico 1 (N + 2), s (ℓ + (i - 1))) =
      ∑ j ∈ Finset.Ico ℓ (ℓ + N + 1), s j := by
  simp only [Finset.sum_Ico_eq_sum_range]
  simp [Nat.add_comm, Nat.add_assoc]

end SpaceTimeOptimality.Optimality.Provider
