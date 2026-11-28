module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestMeshCells
public import SpaceTimeOptimality.Optimality.Spatial.OneDimClosedCell

public section

namespace SpaceTimeOptimality.Optimality

/-- Physical refinement of a fixed one-dimensional midpoint forest mesh. -/
@[expose] def OneDimForestMesh.Refines
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M N : OneDimForestMesh domain rootCount) : Prop :=
  ∀ c, c ∈ N.cells →
    ∃ d, d ∈ M.cells ∧ c.oneDimClosedCell ⊆ d.oneDimClosedCell

end SpaceTimeOptimality.Optimality
