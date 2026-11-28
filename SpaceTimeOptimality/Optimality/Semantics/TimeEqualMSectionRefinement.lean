module

public import SpaceTimeOptimality.Optimality.Semantics.TimeEqualMSectionStep
public import Mathlib.Logic.Relation

public section

namespace SpaceTimeOptimality.Optimality

/-- Finite temporal refinement by zero or more equal `m`-sections at fixed degree `k`. -/
@[expose] def TimePartition.IsEqualMSectionRefinement
    {tEnd : {t : ℝ // 0 < t}} (k : {k : ℕ // 2 ≤ k})
    (P Q : TimePartition tEnd) : Prop :=
  Relation.ReflTransGen
    (fun A B : TimePartition tEnd => A.IsEqualMSectionStep B k) P Q

end SpaceTimeOptimality.Optimality
