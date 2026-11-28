module

public import SpaceTimeOptimality.Optimality.Spatial.TwoDimNVBTriangleCarrier
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint

@[expose] public section

open Affine

namespace SpaceTimeOptimality.Optimality
namespace TwoDimNVBTriangle

/-- The physical midpoint of the marked edge, which joins vertices zero and two. -/
noncomputable def edgeMidpoint (t : TwoDimNVBTriangle) : NVBPlane :=
  midpoint ℝ (t.triangle.points 0) (t.triangle.points 2)

end TwoDimNVBTriangle
end SpaceTimeOptimality.Optimality
