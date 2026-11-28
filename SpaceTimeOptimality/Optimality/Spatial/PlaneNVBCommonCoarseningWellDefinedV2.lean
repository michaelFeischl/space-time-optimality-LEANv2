module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBOverlayHistoryExtV2Internal
import SpaceTimeOptimality.Optimality.Spatial.Providers.PlaneNVBCommonCoarseningWellDefinedV2

/-! Unique corrected V2 conforming mesh with intersection split history. -/

@[expose] public section

namespace SpaceTimeOptimality.Optimality

/-- The largest common corrected V2 coarsening is the unique physically
conforming mesh that bisects exactly the intersection of the two histories. -/
theorem PlaneNVBMeshV2.commonCoarsening_existsUnique :
    ∀ {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
      (M N : PlaneNVBMeshV2 Ω r a),
      ∃! C : PlaneNVBMeshV2 Ω r a,
        ∀ node : PlaneNVBNode r,
          PlaneNVBTree.isInternalAt (C.val.refinement node.root) node.path ↔
            PlaneNVBTree.isInternalAt (M.val.refinement node.root) node.path ∧
              PlaneNVBTree.isInternalAt (N.val.refinement node.root) node.path :=

by exact SpaceTimeOptimality.Optimality.Provider.planeNVBCommonCoarsening_existsUnique

end SpaceTimeOptimality.Optimality

