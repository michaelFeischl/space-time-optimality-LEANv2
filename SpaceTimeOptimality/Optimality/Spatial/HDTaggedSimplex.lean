module

public import SpaceTimeOptimality.Optimality.Spatial.HDPoint
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic

@[expose] public section

namespace SpaceTimeOptimality.Optimality

/-- A nondegenerate ordered `n`-simplex with its Stevenson type. -/
structure HDTaggedSimplex (n : ℕ) where
  simplex : Affine.Simplex ℝ (HDPoint n) n
  kind : Fin n

end SpaceTimeOptimality.Optimality
