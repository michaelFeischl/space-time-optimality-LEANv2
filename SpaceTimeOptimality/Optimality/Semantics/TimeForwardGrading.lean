module

public import SpaceTimeOptimality.Optimality.Semantics.TimeSlabLength
public import SpaceTimeOptimality.Optimality.Semantics.TimeSuccessor

public section

namespace SpaceTimeOptimality.Optimality

/-- One-sided temporal grading with a fixed constant at least one. -/
@[expose] def TimePartition.IsForwardGraded {tEnd : {t : ℝ // 0 < t}}
    (P : TimePartition tEnd) (Cgrad : {c : ℝ // 1 ≤ c}) : Prop :=
  ∀ (i j : Fin P.slabCount), P.successor i = some j →
    P.slabLength j ≤ Cgrad.val * P.slabLength i

end SpaceTimeOptimality.Optimality
