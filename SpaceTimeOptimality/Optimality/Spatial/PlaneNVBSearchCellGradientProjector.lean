module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellGradientProjectionUnique

/-! The physical same-scalar-polynomial gradient L² orthogonal projector. -/

public section

open MeasureTheory

namespace SpaceTimeOptimality.Optimality.TwoDimNVBTriangle

@[expose] noncomputable def searchGradientProjectorInternal (B : TwoDimNVBTriangle) (p : ℕ) :
    Lp NVBPlane 2 (volume.restrict B.triangle.closedInterior) →L[ℝ] Lp NVBPlane 2 (volume.restrict B.triangle.closedInterior) :=
  (B.searchGradientMapInternal p).range.starProjection

end SpaceTimeOptimality.Optimality.TwoDimNVBTriangle
