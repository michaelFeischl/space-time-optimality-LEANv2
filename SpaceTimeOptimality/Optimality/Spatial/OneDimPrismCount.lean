module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimSpaceTimeMesh
public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestMeshCells

public section

namespace SpaceTimeOptimality.Optimality

/-- The number of physical space-time prisms in a raw one-dimensional mesh. -/
@[expose] noncomputable def OneDimSpaceTimeMesh.prismCount
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {tEnd : {t : ℝ // 0 < t}}
    (Q : OneDimSpaceTimeMesh domain rootCount tEnd) : ℕ :=
  ((List.finRange Q.time.slabCount).map fun i => (Q.spatial i).cells.length).sum

end SpaceTimeOptimality.Optimality
