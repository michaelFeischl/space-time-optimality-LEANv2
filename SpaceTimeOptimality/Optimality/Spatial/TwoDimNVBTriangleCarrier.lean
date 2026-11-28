module

public import SpaceTimeOptimality.Optimality.Spatial.NVBPlane
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

@[expose] public section

open Affine

namespace SpaceTimeOptimality.Optimality

/-- A nondegenerate ordered plane triangle and the Stevenson type bit. -/
structure TwoDimNVBTriangle where
  triangle : Affine.Triangle ℝ NVBPlane
  kind : Fin 2

end SpaceTimeOptimality.Optimality
