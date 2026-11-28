module

public import SpaceTimeOptimality.Optimality.Semantics.TimePartition

public section

namespace SpaceTimeOptimality.Optimality

/-- The successor slab, when one exists. -/
@[expose] def TimePartition.successor {tEnd : {t : ℝ // 0 < t}}
    (P : TimePartition tEnd) (i : Fin P.slabCount) : Option (Fin P.slabCount) :=
  if h : i.val + 1 < P.slabCount then some ⟨i.val + 1, h⟩ else none

end SpaceTimeOptimality.Optimality
