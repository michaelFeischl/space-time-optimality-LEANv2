module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCellL2Restriction

/-! Restriction of the global spatial L² class to an actual planar
physical triangle. The triangle boundary is Lebesgue null. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

theorem PlaneNVBMeshV2.cellL2Restriction_ae_internal
    {Ω : Opens NVBPlane} {r : ℕ}
    {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (node : PlaneNVBNode r) (hnode : node ∈ M.val.leafNodes)
    (f : SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) :
    (M.cellL2RestrictionInternal node hnode f : NVBPlane → ℝ) =ᵐ[
      volume.restrict (a.nodeTriangle node).triangle.closedInterior]
      (show Lp ℝ 2 (volume.restrict (Ω : Set NVBPlane)) from f) :=
  ((Lp.memLp _).mono_measure (M.leaf_volume_restrict_le_domain_internal node hnode)).coeFn_toLp

end SpaceTimeOptimality.Optimality
