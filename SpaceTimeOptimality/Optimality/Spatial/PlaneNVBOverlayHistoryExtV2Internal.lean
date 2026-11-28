module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBOverlayConformityV2Internal

/-! Uniqueness of corrected V2 forest meshes from their root/path split histories. -/

@[expose] public section

namespace SpaceTimeOptimality.Optimality

theorem PlaneNVBMeshV2.eq_of_internal_history_iff
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (A B : PlaneNVBMeshV2 Ω r a)
    (h : ∀ node : PlaneNVBNode r,
      PlaneNVBTree.isInternalAt (A.val.refinement node.root) node.path ↔
        PlaneNVBTree.isInternalAt (B.val.refinement node.root) node.path) :
    A = B := by
  have href : A.val.refinement = B.val.refinement := by
    funext i
    apply OneDimTreeRefines.antisymm
    · apply (OneDimTreeRefines.iff_internalPaths_subset _ _).2
      intro path hpath
      exact (PlaneNVBTree.isInternalAt_iff_mem_internalPaths _ _).mp
        ((h ⟨i, path⟩).mp
          ((PlaneNVBTree.isInternalAt_iff_mem_internalPaths _ _).mpr hpath))
    · apply (OneDimTreeRefines.iff_internalPaths_subset _ _).2
      intro path hpath
      exact (PlaneNVBTree.isInternalAt_iff_mem_internalPaths _ _).mp
        ((h ⟨i, path⟩).mpr
          ((PlaneNVBTree.isInternalAt_iff_mem_internalPaths _ _).mpr hpath))
  cases A with | mk A hA =>
    cases B with | mk B hB =>
      cases A with | mk f =>
        cases B with | mk g =>
          apply Subtype.ext
          exact congrArg (fun trees : Fin r → BinaryTree Unit =>
            (⟨trees⟩ : PlaneNVBRawForestMeshV2 a)) href

end SpaceTimeOptimality.Optimality
