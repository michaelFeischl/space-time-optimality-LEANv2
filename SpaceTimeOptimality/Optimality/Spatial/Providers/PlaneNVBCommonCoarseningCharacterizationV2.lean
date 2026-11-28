module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCommonCoarseningV2

/-! Provider proof of the complete corrected V2 coarsening characterization. -/

@[expose] public section

namespace SpaceTimeOptimality.Optimality.Provider

theorem planeNVBCommonCoarsening_characterization
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M N C : PlaneNVBMeshV2 Ω r a) :
    C = M.commonCoarsening N ↔
      ∀ node : PlaneNVBNode r,
        PlaneNVBTree.isInternalAt (C.val.refinement node.root) node.path ↔
          PlaneNVBTree.isInternalAt (M.val.refinement node.root) node.path ∧
            PlaneNVBTree.isInternalAt (N.val.refinement node.root) node.path := by
  constructor
  · intro h
    subst C
    exact (Classical.choose_spec (PlaneNVBMeshV2.commonCoarsening_existsUnique M N)).1
  · intro h
    exact (Classical.choose_spec (PlaneNVBMeshV2.commonCoarsening_existsUnique M N)).2 C h

end SpaceTimeOptimality.Optimality.Provider
