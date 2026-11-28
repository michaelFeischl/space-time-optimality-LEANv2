module

public import SpaceTimeOptimality.Optimality.Semantics.TimeSlabLength
public import SpaceTimeOptimality.Optimality.Semantics.TemporalSubdivisionCount
public import Mathlib.Algebra.Order.Field.Basic

public section

namespace SpaceTimeOptimality.Optimality

/-- The `j`-th cut when a time slab is split into equal children. -/
@[expose] noncomputable def TimePartition.equalChildCut {tEnd : {t : ℝ // 0 < t}}
    (P : TimePartition tEnd) (i : Fin P.slabCount)
    (k : {k : ℕ // 2 ≤ k})
    (j : Fin (temporalSubdivisionCount k + 1)) : ℝ :=
  P.cut i.castSucc +
    ((j.val : ℝ) / (temporalSubdivisionCount k : ℝ)) * P.slabLength i

end SpaceTimeOptimality.Optimality
