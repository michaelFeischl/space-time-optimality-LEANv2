module

public import SpaceTimeOptimality.Optimality.Semantics.TimePartition
public import Mathlib.Order.Interval.Set.Basic

public section

namespace SpaceTimeOptimality.Optimality

/-- The `i`-th half-open slab `(t_i, t_(i+1)]`. -/
@[expose] def TimePartition.slab {tEnd : {t : ℝ // 0 < t}}
    (P : TimePartition tEnd) (i : Fin P.slabCount) : Set ℝ :=
  Set.Ioc (P.cut i.castSucc) (P.cut i.succ)

end SpaceTimeOptimality.Optimality
