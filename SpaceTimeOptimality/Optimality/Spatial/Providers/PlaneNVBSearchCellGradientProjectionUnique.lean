module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellGradientMap
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Existence and uniqueness of the cell gradient projection. -/

public section

open MeasureTheory

namespace SpaceTimeOptimality.Optimality.Providers

/-- The physical same-polynomial gradient range has a unique orthogonal projection value. -/
theorem existsUnique_searchGradientProjection {B : TwoDimNVBTriangle} {p : ℕ}
    {g : Lp NVBPlane 2 (volume.restrict B.triangle.closedInterior)} :
    ∃! u : Lp NVBPlane 2 (volume.restrict B.triangle.closedInterior),
      u ∈ (B.searchGradientMapInternal p).range ∧ g - u ∈ (B.searchGradientMapInternal p).rangeᗮ := by
  let : CompleteSpace (B.searchGradientMapInternal p).range :=
    (B.searchGradientMapInternal p).range.isClosed_of_finiteDimensional.isComplete.completeSpace_coe
  refine ⟨(B.searchGradientMapInternal p).range.starProjection g,
    ⟨Submodule.starProjection_apply_mem _ _, Submodule.sub_starProjection_mem_orthogonal _⟩, ?_⟩
  intro u hu
  exact (Submodule.eq_starProjection_of_mem_orthogonal hu.1 hu.2).symm

end SpaceTimeOptimality.Optimality.Providers
