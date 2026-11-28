module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellValueProjector

/-! Full membership/orthogonal-residual characterization of the actual physical projector. -/

public section

open MeasureTheory

namespace SpaceTimeOptimality.Optimality.TwoDimNVBTriangle.Providers

theorem searchValueProjector_eq_iff {B : TwoDimNVBTriangle} {p : ℕ}
    {f u : Lp ℝ 2 (volume.restrict B.triangle.closedInterior)} :
    u = B.searchValueProjectorInternal p f ↔
      u ∈ (B.searchPolynomialMapInternal p).range ∧ f - u ∈ (B.searchPolynomialMapInternal p).rangeᗮ := by
  have hp : B.searchValueProjectorInternal p f ∈ (B.searchPolynomialMapInternal p).range ∧
      f - B.searchValueProjectorInternal p f ∈ (B.searchPolynomialMapInternal p).rangeᗮ :=
    ⟨Submodule.starProjection_apply_mem _ _, Submodule.sub_starProjection_mem_orthogonal _⟩
  constructor
  · rintro rfl
    exact hp
  · intro hu
    exact (existsUnique_searchValueProjection B p f).unique hu hp

end SpaceTimeOptimality.Optimality.TwoDimNVBTriangle.Providers
