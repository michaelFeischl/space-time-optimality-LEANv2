module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBOverlayV2

/-! Provider proof of the complete corrected V2 overlay characterization. -/

@[expose] public section

namespace SpaceTimeOptimality.Optimality.Provider

theorem planeNVBOverlay_characterization
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M N O : PlaneNVBMeshV2 Ω r a) :
    O = M.overlay N ↔
      ∀ node : PlaneNVBNode r,
        PlaneNVBTree.isInternalAt (O.val.refinement node.root) node.path ↔
          PlaneNVBTree.isInternalAt (M.val.refinement node.root) node.path ∨
            PlaneNVBTree.isInternalAt (N.val.refinement node.root) node.path := by
  constructor
  · intro h
    subst O
    exact (Classical.choose_spec (PlaneNVBMeshV2.overlay_existsUnique M N)).1
  · intro h
    exact (Classical.choose_spec (PlaneNVBMeshV2.overlay_existsUnique M N)).2 O h

end SpaceTimeOptimality.Optimality.Provider
