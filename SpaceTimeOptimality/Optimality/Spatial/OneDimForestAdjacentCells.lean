module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestMeshCells

public section

namespace SpaceTimeOptimality.Optimality

/-- Two listed one-dimensional leaf cells share a physical endpoint. -/
@[expose] def OneDimForestMesh.AreAdjacentCells
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount)
    (a b : SpatialInterval) : Prop :=
  a ∈ M.cells ∧ b ∈ M.cells ∧
    (a.right = b.left ∨ b.right = a.left)

end SpaceTimeOptimality.Optimality
