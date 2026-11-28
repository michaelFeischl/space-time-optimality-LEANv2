module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimUniformRoot
public import SpaceTimeOptimality.Optimality.Spatial.OneDimDescendant

public section

namespace SpaceTimeOptimality.Optimality

/-- A cell of the one-dimensional midpoint forest, indexed by a root and a path. -/
@[expose] noncomputable def SpatialInterval.oneDimForestCell
    (I : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (root : Fin rootCount.val) (path : List Bool) : SpatialInterval :=
  (I.uniformRoot rootCount root).dyadicDescendant path

end SpaceTimeOptimality.Optimality
