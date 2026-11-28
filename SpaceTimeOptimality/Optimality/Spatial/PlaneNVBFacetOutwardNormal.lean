module

public import SpaceTimeOptimality.Optimality.Spatial.TwoDimNVBTriangleCarrier
public import Mathlib.Geometry.Euclidean.Altitude

/-! The outward Euclidean unit normal of a planar triangle facet. -/

@[expose] public section

namespace SpaceTimeOptimality.Optimality.TwoDimNVBTriangle

/-- Unit normal to the opposite face at index i, pointing out of the triangle. -/
noncomputable def facetOutwardNormalInternal (t : TwoDimNVBTriangle) (i : Fin 3) : NVBPlane :=
  -(t.triangle.height i)⁻¹ • (t.triangle.points i-t.triangle.altitudeFoot i)

end SpaceTimeOptimality.Optimality.TwoDimNVBTriangle
