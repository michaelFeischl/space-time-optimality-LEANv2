module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCommonCoarseningFEInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBOverlayCellCountInternal

/-! The actual planar greatest common coarsening realizes exactly the
intersection of the two physical conforming finite element spaces. -/

public section

open Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality

private theorem leaf_meet_in_operand {r : ℕ} (A B : BinaryTree Unit)
    (base z : PlaneNVBNode r) (hz : z ∈ base.leafNodes (OneDimTreeRefines.meet A B)) :
    z ∈ base.leafNodes A ∨ z ∈ base.leafNodes B := by
  induction A generalizing B base with
  | nil => exact Or.inl (by simpa [OneDimTreeRefines.meet] using hz)
  | node a L R ihL ihR =>
    cases a
    cases B with
    | nil => exact Or.inr (by simpa [OneDimTreeRefines.meet] using hz)
    | node b U V =>
      cases b
      rcases List.mem_append.mp hz with hl | hr
      · exact (ihL U (base.child false) hl).imp
          (fun h => List.mem_append_left _ h) (fun h => List.mem_append_left _ h)
      · exact (ihR V (base.child true) hr).imp
          (fun h => List.mem_append_right _ h) (fun h => List.mem_append_right _ h)

/-- Every leaf cell of the common pruning is a complete leaf cell of at
least one operand, not a union on which polynomial agreement is assumed. -/
theorem PlaneNVBMeshV2.commonCoarsening_cell_mem_operand_internal
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M N : PlaneNVBMeshV2 Ω r a) (C : Set NVBPlane)
    (hC : C ∈ (M.commonCoarsening N).val.cells) :
    C ∈ M.val.cells ∨ C ∈ N.val.cells := by
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hC
  obtain ⟨i, hi, hzi⟩ := List.mem_flatMap.mp hz
  change z ∈ (⟨i, []⟩ : PlaneNVBNode r).leafNodes
    ((M.commonCoarsening N).val.refinement i) at hzi
  rw [M.commonCoarsening_refinement_eq_meet_internal N i] at hzi
  rcases leaf_meet_in_operand (M.val.refinement i) (N.val.refinement i) ⟨i, []⟩ z hzi with hm | hn
  · exact Or.inl (List.mem_map.mpr ⟨z, List.mem_flatMap.mpr ⟨i, hi, hm⟩, rfl⟩)
  · exact Or.inr (List.mem_map.mpr ⟨z, List.mem_flatMap.mpr ⟨i, hi, hn⟩, rfl⟩)

/-- A physical H¹₀ function is a finite element function on the greatest
common planar coarsening exactly when it belongs to both operand spaces. -/
theorem planeNVBCommonCoarseningFESubmodule_eq_inf_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (p : {q : ℕ // 1 ≤ q}) (M N : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) :
    planeNVBConformingFESubmoduleInternal p (M.commonCoarsening N) =
      planeNVBConformingFESubmoduleInternal p M ⊓ planeNVBConformingFESubmoduleInternal p N := by
  apply le_antisymm
  · exact le_inf (planeNVBCommonCoarseningFESubmodule_le_internal p M N).1
      (planeNVBCommonCoarseningFESubmodule_le_internal p M N).2
  · intro u hu
    change u ∈ planeNVBConformingFESubmoduleInternal p M ∧
      u ∈ planeNVBConformingFESubmoduleInternal p N at hu
    change u ∈ heatCellwiseFESubmoduleInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω p
      (M.commonCoarsening N).val.cells.get
    rw [mem_heatCellwiseFESubmodule_internal]
    intro j
    rcases M.commonCoarsening_cell_mem_operand_internal N _ (List.get_mem _ j) with hm | hn
    · obtain ⟨i, hi⟩ := List.mem_iff_get.mp hm
      have h := (mem_heatCellwiseFESubmodule_internal ..).mp hu.1 i
      simpa only [hi] using h
    · obtain ⟨i, hi⟩ := List.mem_iff_get.mp hn
      have h := (mem_heatCellwiseFESubmodule_internal ..).mp hu.2 i
      simpa only [hi] using h

end SpaceTimeOptimality.Optimality
