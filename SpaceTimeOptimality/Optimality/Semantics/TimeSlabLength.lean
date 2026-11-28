module

public import SpaceTimeOptimality.Optimality.Semantics.TimePartition

public section

namespace SpaceTimeOptimality.Optimality

/-- The duration of the `i`-th slab. -/
@[expose] def TimePartition.slabLength {tEnd : {t : ℝ // 0 < t}}
    (P : TimePartition tEnd) (i : Fin P.slabCount) : ℝ :=
  P.cut i.succ - P.cut i.castSucc

end SpaceTimeOptimality.Optimality
