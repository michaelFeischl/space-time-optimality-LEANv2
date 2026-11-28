module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestAdjacentCells

public section

namespace SpaceTimeOptimality.Optimality

/-- Neighboring physical search cells have lengths within a factor of two. -/
@[expose] def OneDimForestMesh.IsTwoToOneGraded
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount) : Prop :=
  ∀ a b : SpatialInterval, M.AreAdjacentCells a b →
    (a.right - a.left ≤ 2 * (b.right - b.left)) ∧
    (b.right - b.left ≤ 2 * (a.right - a.left))

end SpaceTimeOptimality.Optimality
