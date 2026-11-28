module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellGradientProjector

/-! Full membership/orthogonal-residual characterization of the actual physical projector. -/

public section

open MeasureTheory

namespace SpaceTimeOptimality.Optimality.TwoDimNVBTriangle.Providers

theorem searchGradientProjector_eq_iff {B : TwoDimNVBTriangle} {p : ℕ}
    {g u : Lp NVBPlane 2 (volume.restrict B.triangle.closedInterior)} :
    u = B.searchGradientProjectorInternal p g ↔
      u ∈ (B.searchGradientMapInternal p).range ∧ g - u ∈ (B.searchGradientMapInternal p).rangeᗮ := by
  have hp : B.searchGradientProjectorInternal p g ∈ (B.searchGradientMapInternal p).range ∧
      g - B.searchGradientProjectorInternal p g ∈ (B.searchGradientMapInternal p).rangeᗮ :=
    ⟨Submodule.starProjection_apply_mem _ _, Submodule.sub_starProjection_mem_orthogonal _⟩
  constructor
  · rintro rfl
    exact hp
  · intro hu
    exact (existsUnique_searchGradientProjection B p g).unique hu hp

end SpaceTimeOptimality.Optimality.TwoDimNVBTriangle.Providers
