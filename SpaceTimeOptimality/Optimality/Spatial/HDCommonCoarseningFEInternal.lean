module

public import SpaceTimeOptimality.Optimality.Spatial.HDChildCellPartitionInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimTreeLattice
public import SpaceTimeOptimality.Optimality.Spatial.SimplicialProjectedSlabSolveInternal

/-! The greatest common selection of two tagged forests gives exactly the
intersection of their physical finite element spaces. -/

@[expose] public section

open Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality

private theorem hd_tree_cell_cover {n : ℕ} (hn : 2≤n) {A B : BinaryTree Unit}
    (h : OneDimTreeRefines A B) (s : HDTaggedSimplex n) :
    ∀ b∈HDTreeLeafPaths B, ∃ a∈HDTreeLeafPaths A,
      (s.descendant b).simplex.closedInterior ⊆ (s.descendant a).simplex.closedInterior := by
  induction h generalizing s with
  | leaf fine =>
    intro b hb
    refine ⟨[],by simp [HDTreeLeafPaths],?_⟩
    change _ ⊆ s.simplex.closedInterior
    rw [← hdTree_leafCells_cover_parent hn s fine]
    exact subset_iUnion_of_subset b (subset_iUnion_of_subset hb Subset.rfl)
  | node _ _ ihL ihR =>
    intro b hb
    rcases List.mem_append.mp hb with hl | hr
    · obtain ⟨suffix,hchild,rfl⟩ := List.mem_map.mp hl
      obtain ⟨a,ha,hs⟩ := ihL s.leftChild suffix hchild
      exact ⟨false::a,List.mem_append_left _ (List.mem_map.mpr ⟨a,ha,rfl⟩),hs⟩
    · obtain ⟨suffix,hchild,rfl⟩ := List.mem_map.mp hr
      obtain ⟨a,ha,hs⟩ := ihR s.rightChild suffix hchild
      exact ⟨true::a,List.mem_append_right _ (List.mem_map.mpr ⟨a,ha,rfl⟩),hs⟩

private theorem hd_leaf_in_operand (A B : BinaryTree Unit) (b : List Bool)
    (hb : b ∈ HDTreeLeafPaths (OneDimTreeRefines.meet A B)) :
    b∈HDTreeLeafPaths A ∨ b∈HDTreeLeafPaths B := by
  induction A generalizing B b with
  | nil => exact Or.inl (by simpa [OneDimTreeRefines.meet] using hb)
  | node _ L R ihL ihR =>
    cases B with
    | nil => exact Or.inr (by simpa [OneDimTreeRefines.meet] using hb)
    | node _ V W =>
      rcases List.mem_append.mp hb with hl | hr
      · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hl
        exact (ihL V s hs).imp (fun h => List.mem_append_left _ (List.mem_map.mpr ⟨s,h,rfl⟩))
          (fun h => List.mem_append_left _ (List.mem_map.mpr ⟨s,h,rfl⟩))
      · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
        exact (ihR W s hs).imp (fun h => List.mem_append_right _ (List.mem_map.mpr ⟨s,h,rfl⟩))
          (fun h => List.mem_append_right _ (List.mem_map.mpr ⟨s,h,rfl⟩))

namespace HDRawForestMesh

variable {n : {d : ℕ // 0<d}} {Ω : Opens (HDPoint n.val)} {r : ℕ} {F : HDInitial n.val r (Ω : Set (HDPoint n.val))}

/-- Intersection of split histories, taken rootwise in the fixed tagged forest. -/
def treeMeetInternal (A B : HDRawForestMesh F) : HDRawForestMesh F :=
  ⟨fun i => OneDimTreeRefines.meet (A.refinement i) (B.refinement i)⟩

private theorem leaf_iff (M : HDRawForestMesh F) (i : Fin r) (b : List Bool) :
    (⟨i,b⟩ : HDNode r) ∈ M.leafNodes ↔ b∈HDTreeLeafPaths (M.refinement i) := by
  simp [leafNodes]

theorem conformingFE_mono_of_refines_internal (hn : 2≤n.val) (p : {q : ℕ // 1≤q}) (A B : HDRawForestMesh F)
    (h : ∀ i, OneDimTreeRefines (A.refinement i) (B.refinement i)) :
    hdConformingFESubmoduleInternal (n:=n) p A ≤ hdConformingFESubmoduleInternal (n:=n) p B := by
  apply heatCellwiseFESubmodule_mono_of_cell_cover_internal
  rintro ⟨⟨i,b⟩,hb⟩
  obtain ⟨a,ha,hs⟩ := hd_tree_cell_cover hn (h i) (F.val i) b ((leaf_iff B i b).mp hb)
  exact ⟨⟨⟨i,a⟩,(leaf_iff A i a).mpr ha⟩,hs⟩

/-- The common tagged forest has precisely the H₀¹ values lying in both
operand finite element spaces. This identity requires no conformity of the
common forest beyond the physical finite element conditions. -/
theorem treeMeet_conformingFE_eq_inf_internal (hn : 2≤n.val) (p : {q : ℕ // 1≤q}) (A B : HDRawForestMesh F) :
    hdConformingFESubmoduleInternal (n:=n) p (A.treeMeetInternal B) =
      hdConformingFESubmoduleInternal (n:=n) p A ⊓ hdConformingFESubmoduleInternal (n:=n) p B := by
  apply le_antisymm
  · exact le_inf (conformingFE_mono_of_refines_internal hn p _ _ (fun _ => OneDimTreeRefines.meet_le_left _ _))
      (conformingFE_mono_of_refines_internal hn p _ _ (fun _ => OneDimTreeRefines.meet_le_right _ _))
  · intro u hu
    change u ∈ hdConformingFESubmoduleInternal (n:=n) p A ∧ u ∈ hdConformingFESubmoduleInternal (n:=n) p B at hu
    rw [hdConformingFESubmoduleInternal,mem_heatCellwiseFESubmodule_internal]
    rintro ⟨⟨i,b⟩,hb⟩
    obtain ha | hc := hd_leaf_in_operand (A.refinement i) (B.refinement i) b ((leaf_iff _ i b).mp hb)
    · exact (mem_heatCellwiseFESubmodule_internal ..).mp hu.1 ⟨⟨i,b⟩,(leaf_iff A i b).mpr ha⟩
    · exact (mem_heatCellwiseFESubmodule_internal ..).mp hu.2 ⟨⟨i,b⟩,(leaf_iff B i b).mpr hc⟩

end HDRawForestMesh
end SpaceTimeOptimality.Optimality
