module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
import SpaceTimeOptimality.Optimality.Analytic.Providers.FiniteWindowSumReindex

public section

namespace SpaceTimeOptimality.Optimality

/-- Reindex the one-based finite window to the manuscript's inclusive phase window. -/
theorem finiteWindow_sum_reindex (s : ℕ → ℝ) (ℓ N : ℕ) :
    (∑ i ∈ Finset.Ico 1 (N + 2), s (ℓ + (i - 1))) =
      ∑ j ∈ Finset.Ico ℓ (ℓ + N + 1), s j :=

by exact SpaceTimeOptimality.Optimality.Provider.finiteWindow_sum_reindex

end SpaceTimeOptimality.Optimality

