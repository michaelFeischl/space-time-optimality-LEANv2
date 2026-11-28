module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCellL2Restriction
public import Mathlib.Data.Real.Sqrt

/-! The physical inverse-weighted mass norm on every planar NVB mesh
and every spatial L² datum. -/

@[expose] public section

open Set TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0<n})
local notation "H₂" => SpatialL2 n₂ Ω
local notation "Mesh" => PlaneNVBMeshV2 (Ω : Set NVBPlane) r a

/-- The source weight is the inverse squared **metric diameter of the actual
closed triangle**, times the actual H restriction energy on that cell. -/
noncomputable def PlaneNVBMeshV2.fullInvDiameterMassNormInternal
    (M : Mesh) (h : H₂) : ℝ :=
  Real.sqrt (∑ l : Fin M.val.leafNodes.length,
    let node := M.val.leafNodes.get l
    (Metric.diam (a.nodeTriangle node).triangle.closedInterior)⁻¹^2 *
      ‖M.cellL2RestrictionInternal node (List.get_mem _ l) h‖^2)

end SpaceTimeOptimality.Optimality
