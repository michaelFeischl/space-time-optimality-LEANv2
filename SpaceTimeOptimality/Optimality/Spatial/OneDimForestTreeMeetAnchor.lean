module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestMesh
public import SpaceTimeOptimality.Optimality.Spatial.OneDimTreeMeetAnchor

public section

namespace SpaceTimeOptimality.Optimality

/-- Pointwise largest common coarsening of the root trees. -/
@[expose] def OneDimForestMesh.treeMeet
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M N : OneDimForestMesh domain rootCount) :
    OneDimForestMesh domain rootCount :=
  ⟨fun root => OneDimTreeRefines.meet (M.refinement root) (N.refinement root)⟩

end SpaceTimeOptimality.Optimality
