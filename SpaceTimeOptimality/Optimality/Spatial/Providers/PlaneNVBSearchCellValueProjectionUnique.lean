module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellPolynomialMap
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Existence and uniqueness of the cell value projection. -/

public section

open MeasureTheory

namespace SpaceTimeOptimality.Optimality.Providers

/-- The physical scalar polynomial range has a unique orthogonal projection value. -/
theorem existsUnique_searchValueProjection {B : TwoDimNVBTriangle} {p : ℕ}
    {f : Lp ℝ 2 (volume.restrict B.triangle.closedInterior)} :
    ∃! u : Lp ℝ 2 (volume.restrict B.triangle.closedInterior),
      u ∈ (B.searchPolynomialMapInternal p).range ∧ f - u ∈ (B.searchPolynomialMapInternal p).rangeᗮ := by
  let : CompleteSpace (B.searchPolynomialMapInternal p).range :=
    (B.searchPolynomialMapInternal p).range.isClosed_of_finiteDimensional.isComplete.completeSpace_coe
  refine ⟨(B.searchPolynomialMapInternal p).range.starProjection f,
    ⟨Submodule.starProjection_apply_mem _ _, Submodule.sub_starProjection_mem_orthogonal _⟩, ?_⟩
  intro u hu
  exact (Submodule.eq_starProjection_of_mem_orthogonal hu.1 hu.2).symm

end SpaceTimeOptimality.Optimality.Providers
