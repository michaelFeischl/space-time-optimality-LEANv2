module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellGradientProjector
import SpaceTimeOptimality.Optimality.Spatial.Providers.PlaneNVBSearchCellGradientProjectorCharacterization

/-! Full membership/orthogonal-residual characterization of the actual physical projector. -/

public section

open MeasureTheory

namespace SpaceTimeOptimality.Optimality.TwoDimNVBTriangle

theorem searchGradientProjector_eq_iff (B : TwoDimNVBTriangle) (p : ℕ)
    (g u : Lp NVBPlane 2 (volume.restrict B.triangle.closedInterior)) :
    u = B.searchGradientProjectorInternal p g ↔
      u ∈ (B.searchGradientMapInternal p).range ∧ g - u ∈ (B.searchGradientMapInternal p).rangeᗮ :=

by exact SpaceTimeOptimality.Optimality.TwoDimNVBTriangle.Providers.searchGradientProjector_eq_iff

end SpaceTimeOptimality.Optimality.TwoDimNVBTriangle

