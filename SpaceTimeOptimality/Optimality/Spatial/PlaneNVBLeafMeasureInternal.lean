module

public import SpaceTimeOptimality.Optimality.Spatial.SimplicialCellPolynomialUniquenessInternal
public import Mathlib.Analysis.Convex.Measure

/-! Actual leaf-volume domination by domain volume, including the null boundary. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

theorem PlaneNVBMeshV2.leaf_volume_restrict_le_domain_internal
    {Ω : Opens NVBPlane} {r : ℕ}
    {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (node : PlaneNVBNode r) (hnode : node ∈ M.val.leafNodes) :
    volume.restrict (a.nodeTriangle node).triangle.closedInterior ≤
      volume.restrict (Ω : Set NVBPlane) := by
  let C := (a.nodeTriangle node).triangle.closedInterior
  have hconv : Convex ℝ C := by
    dsimp [C]
    rw [← (a.nodeTriangle node).triangle.convexHull_eq_closedInterior]
    exact convex_convexHull _ _
  have hae : interior C =ᵐ[volume] C :=
    interior_ae_eq_of_null_frontier (hconv.addHaar_frontier volume)
  rw [← Measure.restrict_congr_set hae]
  exact Measure.restrict_mono_set volume
    (M.cell_interior_nonempty_subset_domain_internal node hnode).2

end SpaceTimeOptimality.Optimality
