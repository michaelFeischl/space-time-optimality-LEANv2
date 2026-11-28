module

public import SpaceTimeOptimality.Optimality.Semantics.EqualChildCut
public import Mathlib.Data.Set.Basic

public section

namespace SpaceTimeOptimality.Optimality

/-- One equal `m`-section of one slab, retaining every other temporal cut. -/
@[expose] def TimePartition.IsEqualMSectionStep
    {tEnd : {t : ℝ // 0 < t}}
    (P Q : TimePartition tEnd) (k : {k : ℕ // 2 ≤ k}) : Prop :=
  ∃ i : Fin P.slabCount,
    Q.slabCount + 1 = P.slabCount + temporalSubdivisionCount k ∧
      Set.range Q.cut =
        Set.range P.cut ∪ Set.range (P.equalChildCut i k)

end SpaceTimeOptimality.Optimality
