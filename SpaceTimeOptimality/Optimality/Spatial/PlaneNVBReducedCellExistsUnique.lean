module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBReducedSpatial
import SpaceTimeOptimality.Optimality.Spatial.Providers.PlaneNVBReducedCellExistsUnique

/-! Unique physical reduced cell containing a selected planar fine cell. -/

@[expose] public section

open TopologicalSpace

namespace SpaceTimeOptimality.Optimality

/-- Every actual fine leaf lies in exactly one actual reduced leaf cell,
including the final slab where the reduced mesh is the current mesh. -/
theorem planeNVBReducedCell_existsUnique :
    ∀ {Ω : Opens NVBPlane} {r : ℕ}
      {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
      {T : {t : ℝ // 0 < t}} (I : TimePartition T)
      (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
      (i : Fin I.slabCount) (n : Fin (M i).val.leafNodes.length),
      ∃! m : Fin (planeNVBReducedSpatialInternal I M i).val.leafNodes.length,
        (a.nodeTriangle ((M i).val.leafNodes.get n)).triangle.closedInterior ⊆
          (a.nodeTriangle ((planeNVBReducedSpatialInternal I M i).val.leafNodes.get m)).triangle.closedInterior :=

by exact SpaceTimeOptimality.Optimality.Provider.planeNVBReducedCell_existsUnique

end SpaceTimeOptimality.Optimality

