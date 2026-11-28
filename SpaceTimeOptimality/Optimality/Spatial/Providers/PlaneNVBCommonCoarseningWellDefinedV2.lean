module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBOverlayHistoryExtV2Internal

/-! Provider proof for the corrected V2 largest common coarsening. -/

@[expose] public section

namespace SpaceTimeOptimality.Optimality.Provider

theorem planeNVBCommonCoarsening_existsUnique
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M N : PlaneNVBMeshV2 Ω r a) :
    ∃! C : PlaneNVBMeshV2 Ω r a,
      ∀ node : PlaneNVBNode r,
        PlaneNVBTree.isInternalAt (C.val.refinement node.root) node.path ↔
          PlaneNVBTree.isInternalAt (M.val.refinement node.root) node.path ∧
            PlaneNVBTree.isInternalAt (N.val.refinement node.root) node.path := by
  obtain ⟨C, hC⟩ := PlaneNVBMeshV2.exists_conforming_internal_inter M N
  refine ⟨C, hC, ?_⟩
  intro C' hC'
  apply PlaneNVBMeshV2.eq_of_internal_history_iff C' C
  intro node
  exact (hC' node).trans (hC node).symm

end SpaceTimeOptimality.Optimality.Provider
