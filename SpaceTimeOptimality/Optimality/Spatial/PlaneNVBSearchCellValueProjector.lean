module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellValueProjectionUnique

/-! The physical scalar polynomial L² orthogonal projector. -/

public section

open MeasureTheory

namespace SpaceTimeOptimality.Optimality.TwoDimNVBTriangle

@[expose] noncomputable def searchValueProjectorInternal (B : TwoDimNVBTriangle) (p : ℕ) :
    Lp ℝ 2 (volume.restrict B.triangle.closedInterior) →L[ℝ] Lp ℝ 2 (volume.restrict B.triangle.closedInterior) :=
  (B.searchPolynomialMapInternal p).range.starProjection

end SpaceTimeOptimality.Optimality.TwoDimNVBTriangle
