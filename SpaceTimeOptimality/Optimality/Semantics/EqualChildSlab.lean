module

public import SpaceTimeOptimality.Optimality.Semantics.EqualChildCut
public import Mathlib.Order.Interval.Set.Basic

public section

namespace SpaceTimeOptimality.Optimality

/-- The `j`-th half-open child of an equal subdivision of a time slab. -/
@[expose] noncomputable def TimePartition.equalChildSlab {tEnd : {t : ℝ // 0 < t}}
    (P : TimePartition tEnd) (i : Fin P.slabCount)
    (k : {k : ℕ // 2 ≤ k})
    (j : Fin (temporalSubdivisionCount k)) : Set ℝ :=
  Set.Ioc (P.equalChildCut i k j.castSucc) (P.equalChildCut i k j.succ)

end SpaceTimeOptimality.Optimality
