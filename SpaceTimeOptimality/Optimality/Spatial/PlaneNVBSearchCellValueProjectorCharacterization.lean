module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellValueProjector
import SpaceTimeOptimality.Optimality.Spatial.Providers.PlaneNVBSearchCellValueProjectorCharacterization

/-! Full membership/orthogonal-residual characterization of the actual physical projector. -/

public section

open MeasureTheory

namespace SpaceTimeOptimality.Optimality.TwoDimNVBTriangle

theorem searchValueProjector_eq_iff (B : TwoDimNVBTriangle) (p : ℕ)
    (f u : Lp ℝ 2 (volume.restrict B.triangle.closedInterior)) :
    u = B.searchValueProjectorInternal p f ↔
      u ∈ (B.searchPolynomialMapInternal p).range ∧ f - u ∈ (B.searchPolynomialMapInternal p).rangeᗮ :=

by exact SpaceTimeOptimality.Optimality.TwoDimNVBTriangle.Providers.searchValueProjector_eq_iff

end SpaceTimeOptimality.Optimality.TwoDimNVBTriangle

