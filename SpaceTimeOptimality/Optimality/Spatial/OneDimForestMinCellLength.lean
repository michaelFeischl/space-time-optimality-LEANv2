module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestMeshCells

public section

namespace SpaceTimeOptimality.Optimality

/-- The minimum physical leaf-cell length of a finite one-dimensional forest
mesh, seeded by the length of its parent interval. This derived helper supplies
a positive fixed-mesh bound for the source mesh-size function. -/
@[expose] noncomputable def OneDimForestMesh.minCellLength
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount) : ℝ :=
  (M.cells.map fun c => c.right - c.left).foldl min
    (domain.right - domain.left)

end SpaceTimeOptimality.Optimality
