module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBOverlayHistoryExtV2Internal
import SpaceTimeOptimality.Optimality.Spatial.Providers.PlaneNVBOverlayWellDefinedV2

/-! Unique corrected V2 conforming mesh with union split history. -/

@[expose] public section

namespace SpaceTimeOptimality.Optimality

/-- The least common corrected V2 refinement is the unique physically
conforming mesh that bisects exactly the union of the two split histories. -/
theorem PlaneNVBMeshV2.overlay_existsUnique :
    ∀ {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
      (M N : PlaneNVBMeshV2 Ω r a),
      ∃! O : PlaneNVBMeshV2 Ω r a,
        ∀ node : PlaneNVBNode r,
          PlaneNVBTree.isInternalAt (O.val.refinement node.root) node.path ↔
            PlaneNVBTree.isInternalAt (M.val.refinement node.root) node.path ∨
              PlaneNVBTree.isInternalAt (N.val.refinement node.root) node.path :=

by exact SpaceTimeOptimality.Optimality.Provider.planeNVBOverlay_existsUnique

end SpaceTimeOptimality.Optimality

