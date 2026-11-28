module

public import Mathlib.Geometry.Euclidean.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace SpaceTimeOptimality.Optimality

/-- A point in the physical plane. -/
abbrev NVBPlane := EuclideanSpace ℝ (Fin 2)

end SpaceTimeOptimality.Optimality
