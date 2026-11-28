module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Monotone.Basic

public section

namespace SpaceTimeOptimality.Optimality

/-- A finite ordered partition of `(0, tEnd]` by positive-length slabs. -/
structure TimePartition (tEnd : {t : ℝ // 0 < t}) where
  slabCount : ℕ
  slabCount_pos : 0 < slabCount
  cut : Fin (slabCount + 1) → ℝ
  cut_strictMono : StrictMono cut
  cut_zero : cut ⟨0, Nat.zero_lt_succ _⟩ = 0
  cut_last : cut ⟨slabCount, Nat.lt_succ_self _⟩ = tEnd.val

end SpaceTimeOptimality.Optimality
