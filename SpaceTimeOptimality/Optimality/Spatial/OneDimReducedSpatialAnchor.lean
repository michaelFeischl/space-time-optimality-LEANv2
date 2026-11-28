module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimSpaceTimeMesh
public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestTreeMeetAnchor

public section

namespace SpaceTimeOptimality.Optimality

/-- The endpoint mesh on a slab: largest common coarsening with its successor,
or the slab's own spatial mesh when it is final. -/
@[expose] def OneDimSpaceTimeMesh.reducedSpatial
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {tEnd : {t : ℝ // 0 < t}}
    (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (i : Fin Q.time.slabCount) : OneDimForestMesh domain rootCount :=
  if h : i.val + 1 < Q.time.slabCount then
    (Q.spatial i).treeMeet (Q.spatial ⟨i.val + 1, h⟩)
  else Q.spatial i

end SpaceTimeOptimality.Optimality
