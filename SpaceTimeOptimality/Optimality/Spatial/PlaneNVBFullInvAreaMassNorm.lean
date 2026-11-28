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

/-- The separate main-model weight uses physical area: in two dimensions
`h_M|_K = |K|^(1/2)`, hence its inverse square is `|K|⁻¹`. -/
noncomputable def PlaneNVBMeshV2.fullInvAreaMassNormInternal
    (M : Mesh) (h : H₂) : ℝ :=
  Real.sqrt (∑ l : Fin M.val.leafNodes.length,
    let node := M.val.leafNodes.get l
    (volume.real (a.nodeTriangle node).triangle.closedInterior)⁻¹ *
      ‖M.cellL2RestrictionInternal node (List.get_mem _ l) h‖^2)

end SpaceTimeOptimality.Optimality
