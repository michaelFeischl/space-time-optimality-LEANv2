module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBOverlayHistoryExtV2Internal

/-! Provider proof for the corrected V2 least common refinement. -/

@[expose] public section

namespace SpaceTimeOptimality.Optimality.Provider

theorem planeNVBOverlay_existsUnique
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M N : PlaneNVBMeshV2 Ω r a) :
    ∃! O : PlaneNVBMeshV2 Ω r a,
      ∀ node : PlaneNVBNode r,
        PlaneNVBTree.isInternalAt (O.val.refinement node.root) node.path ↔
          PlaneNVBTree.isInternalAt (M.val.refinement node.root) node.path ∨
            PlaneNVBTree.isInternalAt (N.val.refinement node.root) node.path := by
  obtain ⟨O, hO⟩ := PlaneNVBMeshV2.exists_conforming_internal_union M N
  refine ⟨O, hO, ?_⟩
  intro O' hO'
  apply PlaneNVBMeshV2.eq_of_internal_history_iff O' O
  intro node
  exact (hO' node).trans (hO node).symm

end SpaceTimeOptimality.Optimality.Provider
