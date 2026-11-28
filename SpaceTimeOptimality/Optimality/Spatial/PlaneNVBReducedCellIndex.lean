module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBReducedCellExistsUnique

/-! The uniquely determined reduced cell containing a planar fine cell. -/

@[expose] public section

open TopologicalSpace

namespace SpaceTimeOptimality.Optimality

/-- Index of the unique actual reduced leaf whose closed triangle contains the whole fine cell. -/
noncomputable def planeNVBReducedCellIndexInternal
    {Ω : Opens NVBPlane} {r : ℕ}
    {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    {T : {t : ℝ // 0 < t}} (I : TimePartition T)
    (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (i : Fin I.slabCount) (n : Fin (M i).val.leafNodes.length) :
    Fin (planeNVBReducedSpatialInternal I M i).val.leafNodes.length :=
  (planeNVBReducedCell_existsUnique I M i n).choose

end SpaceTimeOptimality.Optimality
