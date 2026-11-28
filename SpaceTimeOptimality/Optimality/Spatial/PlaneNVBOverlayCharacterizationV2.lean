module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBOverlayV2
import SpaceTimeOptimality.Optimality.Spatial.Providers.PlaneNVBOverlayCharacterizationV2

/-! Complete internal-history meaning of the corrected V2 least common refinement. -/

@[expose] public section

namespace SpaceTimeOptimality.Optimality

/-- A conforming V2 mesh is the overlay exactly when it has the union split history. -/
theorem PlaneNVBMeshV2.overlay_characterization :
    ∀ {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
      (M N O : PlaneNVBMeshV2 Ω r a),
      O = M.overlay N ↔
        ∀ node : PlaneNVBNode r,
          PlaneNVBTree.isInternalAt (O.val.refinement node.root) node.path ↔
            PlaneNVBTree.isInternalAt (M.val.refinement node.root) node.path ∨
              PlaneNVBTree.isInternalAt (N.val.refinement node.root) node.path :=

by exact SpaceTimeOptimality.Optimality.Provider.planeNVBOverlay_characterization

end SpaceTimeOptimality.Optimality

