module

public import SpaceTimeOptimality.Optimality.Spatial.SpatialMidpointChild
public import Mathlib.Data.List.Basic

public section

namespace SpaceTimeOptimality.Optimality

/-- The interval reached by a finite sequence of left/right midpoint splits. -/
@[expose] noncomputable def SpatialInterval.dyadicDescendant
    (I : SpatialInterval) (path : List Bool) : SpatialInterval :=
  path.foldl SpatialInterval.midpointChild I

end SpaceTimeOptimality.Optimality
