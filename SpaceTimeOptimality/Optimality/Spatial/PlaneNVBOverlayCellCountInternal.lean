module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBOverlayCharacterizationV2
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCommonCoarseningCharacterizationV2
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBForestLeafCountOrderV2Internal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBOverlayRawHistoryV2Internal

/-! Counting physical triangles in the conforming planar overlay and
common coarsening of two meshes in the same labelled NVB forest. -/

public section

namespace SpaceTimeOptimality.Optimality

private theorem tree_eq_of_paths {A B : BinaryTree Unit} (h : ∀ p,
    p∈OneDimTreeRefines.internalPaths A ↔ p∈OneDimTreeRefines.internalPaths B) : A=B :=
  OneDimTreeRefines.antisymm ((OneDimTreeRefines.iff_internalPaths_subset _ _).mpr (fun p hp => (h p).mp hp))
    ((OneDimTreeRefines.iff_internalPaths_subset _ _).mpr (fun p hp => (h p).mpr hp))

private theorem join_meet_nodes (A B : BinaryTree Unit) :
    (OneDimTreeRefines.join A B).numNodes+(OneDimTreeRefines.meet A B).numNodes=A.numNodes+B.numNodes := by
  induction A generalizing B with
  | nil => cases B <;> simp [OneDimTreeRefines.join,OneDimTreeRefines.meet]
  | node v l r hl hr =>
    cases B with
    | nil => simp [OneDimTreeRefines.join,OneDimTreeRefines.meet]
    | node v' s t =>
      cases v; cases v'
      simp only [OneDimTreeRefines.join,OneDimTreeRefines.meet,BinaryTree.numNodes]
      have := hl s
      have := hr t
      omega

namespace PlaneNVBMeshV2

variable {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M N : PlaneNVBMeshV2 Ω r a)

theorem overlay_refinement_eq_join_internal (i : Fin r) :
    (M.overlay N).val.refinement i=OneDimTreeRefines.join (M.val.refinement i) (N.val.refinement i) := by
  apply tree_eq_of_paths
  intro p
  rw [OneDimTreeRefines.internalPaths_join,Finset.mem_union]
  simp only [← PlaneNVBTree.isInternalAt_iff_mem_internalPaths]
  exact ((overlay_characterization M N _).mp rfl) ⟨i,p⟩

theorem commonCoarsening_refinement_eq_meet_internal (i : Fin r) :
    (M.commonCoarsening N).val.refinement i=OneDimTreeRefines.meet (M.val.refinement i) (N.val.refinement i) := by
  apply tree_eq_of_paths
  intro p
  rw [OneDimTreeRefines.internalPaths_meet,Finset.mem_inter]
  simp only [← PlaneNVBTree.isInternalAt_iff_mem_internalPaths]
  exact ((commonCoarsening_characterization M N _).mp rfl) ⟨i,p⟩

/-- Counts refer to distinct physical triangles, including meshes with
more than one initial root triangle. -/
theorem overlay_commonCoarsening_card_internal :
    (M.overlay N).val.cells.toFinset.card+(M.commonCoarsening N).val.cells.toFinset.card=
      M.val.cells.toFinset.card+N.val.cells.toFinset.card := by
  simp only [physical_cells_card_eq_roots_add_splits,← Fin.sum_univ_def,
    overlay_refinement_eq_join_internal,commonCoarsening_refinement_eq_meet_internal]
  have e := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => join_meet_nodes (M.val.refinement i) (N.val.refinement i))
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at e
  omega

theorem overlay_card_bounds_internal :
    M.val.cells.toFinset.card≤(M.overlay N).val.cells.toFinset.card ∧
      N.val.cells.toFinset.card≤(M.overlay N).val.cells.toFinset.card ∧
      (M.overlay N).val.cells.toFinset.card≤M.val.cells.toFinset.card+N.val.cells.toFinset.card := by
  have h := (overlay_characterization M N _).mp rfl
  refine ⟨?_,?_,by have := M.overlay_commonCoarsening_card_internal N; omega⟩
  · simp only [physical_cells_card_eq_leafNodes_length]
    exact M.val.leafNodes_length_le_of_internal_subset _ (fun z hz => (h z).mpr (.inl hz))
  · simp only [physical_cells_card_eq_leafNodes_length]
    exact N.val.leafNodes_length_le_of_internal_subset _ (fun z hz => (h z).mpr (.inr hz))

end PlaneNVBMeshV2
end SpaceTimeOptimality.Optimality
