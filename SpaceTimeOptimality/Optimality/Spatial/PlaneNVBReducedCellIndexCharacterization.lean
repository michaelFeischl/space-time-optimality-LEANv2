module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBReducedCellIndex
import SpaceTimeOptimality.Optimality.Spatial.Providers.PlaneNVBReducedCellIndexCharacterization

/-! Complete characterization of the unique reduced containing cell. -/

@[expose] public section

open TopologicalSpace

namespace SpaceTimeOptimality.Optimality

/-- Every actual reduced leaf contains the whole fine cell exactly when it is the chosen leaf. -/
theorem planeNVBReducedCellIndex_characterization :
    ∀ {Ω : Opens NVBPlane} {r : ℕ}
      {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
      {T : {t : ℝ // 0 < t}} (I : TimePartition T)
      (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
      (i : Fin I.slabCount) (n : Fin (M i).val.leafNodes.length)
      (m : Fin (planeNVBReducedSpatialInternal I M i).val.leafNodes.length),
      (a.nodeTriangle ((M i).val.leafNodes.get n)).triangle.closedInterior ⊆
          (a.nodeTriangle ((planeNVBReducedSpatialInternal I M i).val.leafNodes.get m)).triangle.closedInterior ↔
        m = planeNVBReducedCellIndexInternal I M i n :=

by exact SpaceTimeOptimality.Optimality.Provider.planeNVBReducedCellIndex_characterization

end SpaceTimeOptimality.Optimality

