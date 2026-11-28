module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellPolynomialMap
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import SpaceTimeOptimality.Optimality.Spatial.Providers.PlaneNVBSearchCellValueProjectionUnique

/-! Unique physical L² projection onto degree-at-most-p scalar polynomials. -/

public section

open MeasureTheory

namespace SpaceTimeOptimality.Optimality.TwoDimNVBTriangle

theorem existsUnique_searchValueProjection (B : TwoDimNVBTriangle) (p : ℕ)
    (f : Lp ℝ 2 (volume.restrict B.triangle.closedInterior)) :
    ∃! u : Lp ℝ 2 (volume.restrict B.triangle.closedInterior),
      u ∈ (B.searchPolynomialMapInternal p).range ∧ f - u ∈ (B.searchPolynomialMapInternal p).rangeᗮ :=

by exact SpaceTimeOptimality.Optimality.Providers.existsUnique_searchValueProjection

end SpaceTimeOptimality.Optimality.TwoDimNVBTriangle

