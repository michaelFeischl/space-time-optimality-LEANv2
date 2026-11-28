module

public import SpaceTimeOptimality.Optimality.Spatial.SpatialInterval
public import Mathlib.Analysis.InnerProductSpace.PiL2

public section

namespace SpaceTimeOptimality.Optimality

/-- The compact one-dimensional physical cell represented by an ordered interval. -/
@[expose] def SpatialInterval.oneDimClosedCell (I : SpatialInterval) :
    Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | I.left ≤ x 0 ∧ x 0 ≤ I.right}

end SpaceTimeOptimality.Optimality
