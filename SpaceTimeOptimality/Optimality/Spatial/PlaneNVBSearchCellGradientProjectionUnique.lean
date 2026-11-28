module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellGradientMap
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import SpaceTimeOptimality.Optimality.Spatial.Providers.PlaneNVBSearchCellGradientProjectionUnique

/-! Unique physical L² projection onto gradients of one degree-at-most-p scalar polynomial. -/

public section

open MeasureTheory

namespace SpaceTimeOptimality.Optimality.TwoDimNVBTriangle

theorem existsUnique_searchGradientProjection (B : TwoDimNVBTriangle) (p : ℕ)
    (g : Lp NVBPlane 2 (volume.restrict B.triangle.closedInterior)) :
    ∃! u : Lp NVBPlane 2 (volume.restrict B.triangle.closedInterior),
      u ∈ (B.searchGradientMapInternal p).range ∧ g - u ∈ (B.searchGradientMapInternal p).rangeᗮ :=

by exact SpaceTimeOptimality.Optimality.Providers.existsUnique_searchGradientProjection

end SpaceTimeOptimality.Optimality.TwoDimNVBTriangle

