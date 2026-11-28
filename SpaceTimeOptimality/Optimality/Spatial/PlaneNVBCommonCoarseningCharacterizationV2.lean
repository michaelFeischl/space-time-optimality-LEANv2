module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCommonCoarseningV2
import SpaceTimeOptimality.Optimality.Spatial.Providers.PlaneNVBCommonCoarseningCharacterizationV2

/-! Complete internal-history meaning of the corrected V2 largest common coarsening. -/

@[expose] public section

namespace SpaceTimeOptimality.Optimality

/-- A conforming V2 mesh is the common coarsening exactly when it has the intersection history. -/
theorem PlaneNVBMeshV2.commonCoarsening_characterization :
    ∀ {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
      (M N C : PlaneNVBMeshV2 Ω r a),
      C = M.commonCoarsening N ↔
        ∀ node : PlaneNVBNode r,
          PlaneNVBTree.isInternalAt (C.val.refinement node.root) node.path ↔
            PlaneNVBTree.isInternalAt (M.val.refinement node.root) node.path ∧
              PlaneNVBTree.isInternalAt (N.val.refinement node.root) node.path :=

by exact SpaceTimeOptimality.Optimality.Provider.planeNVBCommonCoarsening_characterization

end SpaceTimeOptimality.Optimality

