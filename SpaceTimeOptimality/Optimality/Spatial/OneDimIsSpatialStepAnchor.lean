module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimSpaceTimeMesh
public import SpaceTimeOptimality.Optimality.Spatial.OneDimTreeSplitAnchor

public section

namespace SpaceTimeOptimality.Optimality

/-- One exact midpoint bisection on one slab, with the time partition and all
other spatial trees unchanged. -/
@[expose] def OneDimSpaceTimeMesh.IsSpatialStep
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {tEnd : {t : ℝ // 0 < t}}
    (P Q : OneDimSpaceTimeMesh domain rootCount tEnd) : Prop :=
  ∃ htime : P.time = Q.time,
    ∃ i : Fin P.time.slabCount,
      ∃ root : Fin rootCount.val,
        OneDimTreeSplit ((P.spatial i).refinement root)
          ((Q.spatial (Fin.cast (congrArg TimePartition.slabCount htime) i)).refinement root) ∧
        (∀ other : Fin rootCount.val, other ≠ root →
          (Q.spatial (Fin.cast (congrArg TimePartition.slabCount htime) i)).refinement other =
            (P.spatial i).refinement other) ∧
        (∀ j : Fin P.time.slabCount, j ≠ i →
          Q.spatial (Fin.cast (congrArg TimePartition.slabCount htime) j) =
            P.spatial j)

end SpaceTimeOptimality.Optimality
