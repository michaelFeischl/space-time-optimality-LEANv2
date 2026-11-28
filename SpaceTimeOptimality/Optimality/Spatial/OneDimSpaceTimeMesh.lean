module

public import SpaceTimeOptimality.Optimality.Semantics.TimePartition
public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestMesh

public section

namespace SpaceTimeOptimality.Optimality

/-- A raw one-dimensional space-time mesh with one midpoint-forest mesh per time slab. -/
structure OneDimSpaceTimeMesh (domain : SpatialInterval)
    (rootCount : {n : ℕ // 0 < n}) (tEnd : {t : ℝ // 0 < t}) where
  time : TimePartition tEnd
  spatial : Fin time.slabCount → OneDimForestMesh domain rootCount

end SpaceTimeOptimality.Optimality
