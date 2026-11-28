module

public import Mathlib.Geometry.Euclidean.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace SpaceTimeOptimality.Optimality

/-- A point in the physical Euclidean space of dimension `n`. -/
abbrev HDPoint (n : ℕ) := EuclideanSpace ℝ (Fin n)

end SpaceTimeOptimality.Optimality
