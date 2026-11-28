module

public import SpaceTimeOptimality.Optimality.Temporal.TimePartitionCommonCoarseningAddressInternal
import Mathlib.Tactic

open Set

public section

namespace SpaceTimeOptimality.Optimality.TimePartition

/-- An aligned unit grid cell is contained in or disjoint from an aligned
integer block. This is the order-theoretic core of m-adic laminarity. -/
theorem grid_unit_inside_or_disjoint_internal
    (a s : ℝ) (hs : 0 < s) (N h t : ℕ) :
    Set.Ioc (a + (t : ℝ) * s) (a + ((t + 1 : ℕ) : ℝ) * s) ⊆
      Set.Ioc (a + (N : ℝ) * s) (a + ((N + h : ℕ) : ℝ) * s) ∨
    Disjoint
      (Set.Ioc (a + (t : ℝ) * s) (a + ((t + 1 : ℕ) : ℝ) * s))
      (Set.Ioc (a + (N : ℝ) * s) (a + ((N + h : ℕ) : ℝ) * s)) := by
  by_cases hbefore : t + 1 ≤ N
  · right
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hcast : ((t + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hbefore
    have hbound : a + ((t + 1 : ℕ) : ℝ) * s ≤ a + (N : ℝ) * s := by
      gcongr
    exact (lt_irrefl x) (lt_of_le_of_lt (hx.2.trans hbound) hy.1)
  by_cases hafter : N + h ≤ t
  · right
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hcast : ((N + h : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast hafter
    have hbound : a + ((N + h : ℕ) : ℝ) * s ≤ a + (t : ℝ) * s := by
      gcongr
    exact (lt_irrefl x) (lt_of_le_of_lt (hy.2.trans hbound) hx.1)
  · left
    have hleft : N ≤ t := by omega
    have hright : t + 1 ≤ N + h := by omega
    intro x hx
    constructor
    · have hc : (N : ℝ) ≤ (t : ℝ) := by exact_mod_cast hleft
      have hb : a + (N : ℝ) * s ≤ a + (t : ℝ) * s := by gcongr
      exact lt_of_le_of_lt hb hx.1
    · have hc : ((t + 1 : ℕ) : ℝ) ≤ ((N + h : ℕ) : ℝ) := by
        exact_mod_cast hright
      have hb : a + ((t + 1 : ℕ) : ℝ) * s ≤
          a + ((N + h : ℕ) : ℝ) * s := by gcongr
      exact hx.2.trans hb

end SpaceTimeOptimality.Optimality.TimePartition
