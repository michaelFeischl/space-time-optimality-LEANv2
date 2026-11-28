module

public import SpaceTimeOptimality.Optimality.Spatial.SimplicialProjectedSlabSolveInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCommonCoarseningCharacterizationV2
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBTreeNoninternalAncestorV2Internal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBAncestorCellV2Internal

/-! The physical finite element space of a planar common coarsening embeds
into both adjacent conforming spaces. -/

public section

open Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality

private theorem leaf_address {r : ℕ} (base leaf : PlaneNVBNode r) (tree : BinaryTree Unit)
    (h : leaf ∈ base.leafNodes tree) :
    ∃ s : List Bool, leaf.root=base.root ∧ leaf.path=base.path++s ∧ ¬PlaneNVBTree.isInternalAt tree s := by
  induction tree generalizing base with
  | nil =>
    obtain rfl := List.mem_singleton.mp h
    exact ⟨[],rfl,(List.append_nil _).symm,by simp [PlaneNVBTree.isInternalAt]⟩
  | node v l r ihl ihr =>
    cases v
    rcases List.mem_append.mp h with hl | hr
    · obtain ⟨s,he,hp,hn⟩ := ihl (base.child false) hl
      exact ⟨false::s,he,by simpa [PlaneNVBNode.child,List.append_assoc] using hp,hn⟩
    · obtain ⟨s,he,hp,hn⟩ := ihr (base.child true) hr
      exact ⟨true::s,he,by simpa [PlaneNVBNode.child,List.append_assoc] using hp,hn⟩

theorem planeNVB_cell_cover_of_history_inclusion_internal
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r} (D M : PlaneNVBMeshV2 Ω r a)
    (h : ∀ b : PlaneNVBNode r, PlaneNVBTree.isInternalAt (D.val.refinement b.root) b.path →
      PlaneNVBTree.isInternalAt (M.val.refinement b.root) b.path) :
    ∀ C ∈ M.val.cells, ∃ B ∈ D.val.cells, C ⊆ B := by
  intro C hC
  obtain ⟨leaf,hf,rfl⟩ := List.mem_map.mp hC
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hf
  obtain ⟨s,he,hp,hn⟩ := leaf_address ⟨i,[]⟩ leaf (M.val.refinement i) hi
  have hs : leaf.path=s := by simpa using hp
  have hni : ¬PlaneNVBTree.isInternalAt (D.val.refinement i) s := fun hD => hn (h ⟨i,s⟩ hD)
  obtain ⟨b,hb,hr,hpre⟩ := PlaneNVBNode.ancestor_leaf_of_not_internalAt ⟨i,[]⟩ (D.val.refinement i) s hni
  have hleaf : b∈D.val.leafNodes := List.mem_flatMap.mpr ⟨i,by simp,hb⟩
  exact ⟨_,List.mem_map.mpr ⟨b,hleaf,rfl⟩,a.cell_subset_of_path_prefix b leaf (hr.trans he.symm)
    (by simpa only [hs,List.nil_append] using hpre)⟩

theorem planeNVBCommonCoarseningFESubmodule_le_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (p : {q : ℕ // 1≤q}) (M N : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) :
    planeNVBConformingFESubmoduleInternal p (M.commonCoarsening N) ≤ planeNVBConformingFESubmoduleInternal p M ∧
    planeNVBConformingFESubmoduleInternal p (M.commonCoarsening N) ≤ planeNVBConformingFESubmoduleInternal p N := by
  let D := M.commonCoarsening N
  have hh := (PlaneNVBMeshV2.commonCoarsening_characterization M N D).mp rfl
  have incl (A : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (hA : ∀ b : PlaneNVBNode r,
      PlaneNVBTree.isInternalAt (D.val.refinement b.root) b.path → PlaneNVBTree.isInternalAt (A.val.refinement b.root) b.path) :
      planeNVBConformingFESubmoduleInternal p D ≤ planeNVBConformingFESubmoduleInternal p A := by
    apply heatCellwiseFESubmodule_mono_of_cell_cover_internal
    intro l
    obtain ⟨B,hB,hsub⟩ := planeNVB_cell_cover_of_history_inclusion_internal D A hA _ (List.get_mem A.val.cells l)
    obtain ⟨b,rfl⟩ := List.mem_iff_get.mp hB
    exact ⟨b,hsub⟩
  exact ⟨incl M (fun b hb => ((hh b).mp hb).1),incl N (fun b hb => ((hh b).mp hb).2)⟩

end SpaceTimeOptimality.Optimality
