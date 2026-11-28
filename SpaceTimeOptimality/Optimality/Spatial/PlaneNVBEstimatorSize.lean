module

public import SpaceTimeOptimality.Optimality.Spatial.TwoDimNVBTriangleCarrier
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Real.Sqrt

/-! The physical area length used by the planar spatial estimator. -/

@[expose] public section

open MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The physical planar scale is the square root of the triangle's area. -/
noncomputable def TwoDimNVBTriangle.estimatorSizeInternal (t : TwoDimNVBTriangle) : ℝ :=
  Real.sqrt (volume.real t.triangle.closedInterior)

end SpaceTimeOptimality.Optimality
