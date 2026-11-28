module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimPhysicalPricedSearchInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimGradedCompletionPhysicalGradingInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimGradedOverlayInternal

/-! The combinatorial charge in the spatial price comparison. Any executed
patch outside a graded comparator has a mark outside its internal cells. -/

public section

open Classical

namespace SpaceTimeOptimality.Optimality.OneDimForestMesh

variable {domain : SpatialInterval} {roots : {m : ℕ // 0<m}}
local notation "Mesh" => OneDimForestMesh domain roots

theorem internalCells_mono_of_refines_internal {N M : Mesh} (h : N.Refines M) :
    N.internalCells⊆M.internalCells := by
  intro s hs
  obtain ⟨i,p,hp,rfl⟩ := (N.mem_internalCells_iff s).mp hs
  exact (M.mem_internalCells_iff _).mpr ⟨i,p,
    (OneDimTreeRefines.iff_internalPaths_subset _ _).mp ((N.refines_iff_structurallyRefines M).mp h i) hp,rfl⟩

theorem internalCells_treeJoin_internal (N S : Mesh) :
    (N.treeJoin S).internalCells=N.internalCells∪S.internalCells := by
  classical
  apply Finset.Subset.antisymm
  · intro s hs
    obtain ⟨i,p,hp,rfl⟩ := ((N.treeJoin S).mem_internalCells_iff s).mp hs
    change p∈OneDimTreeRefines.internalPaths (OneDimTreeRefines.join (N.refinement i) (S.refinement i)) at hp
    rw [OneDimTreeRefines.internalPaths_join] at hp
    exact (Finset.mem_union.mp hp).elim
      (fun h => Finset.mem_union_left _ ((N.mem_internalCells_iff _).mpr ⟨i,p,h,rfl⟩))
      (fun h => Finset.mem_union_right _ ((S.mem_internalCells_iff _).mpr ⟨i,p,h,rfl⟩))
  · exact Finset.union_subset (internalCells_mono_of_refines_internal (N.refines_treeJoin_left S))
      (internalCells_mono_of_refines_internal (N.refines_treeJoin_right S))

theorem internalCells_split_singleton_internal (N : Mesh) (s : SpatialInterval) (hs : s∈N.cells) :
    (N.splitMarkedCellsInternal {s}).internalCells=insert s N.internalCells := by
  classical
  let U := N.splitMarkedCellsInternal {s}
  have hin : s∈U.internalCells := by
    obtain ⟨r,_,hr⟩ := List.mem_flatMap.mp hs
    obtain ⟨p,_,hp⟩ := List.mem_map.mp hr
    have he : s=domain.oneDimForestCell roots r p := hp.symm
    have hc : s.midpointChild false∈U.cells := by
      rw [N.cells_splitMarkedCellsInternal]
      exact List.mem_flatMap.mpr ⟨s,hs,by simp⟩
    rw [he,← domain.oneDimForestCell_append_singleton] at hc
    exact he ▸ U.internalCell_of_leaf_strict_prefix r p [] false hc
  have hsub : insert s N.internalCells⊆U.internalCells :=
    Finset.insert_subset hin (internalCells_mono_of_refines_internal (N.refines_splitMarkedCellsInternal {s}))
  apply (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [Finset.card_insert_of_notMem (N.not_internalCell_of_mem_cells s hs)]
  have hN := N.internalCells_card_add_roots_eq_cells_length
  have hU := U.internalCells_card_add_roots_eq_cells_length
  have hnum : U.cells.length=N.cells.length+1 := N.split_singleton_cells_length_internal s hs
  change U.internalCells.card≤N.internalCells.card+1
  omega

/-- Necessity is tested on the true graded join of the current forest and
the comparator. The mark may be different from the cell physically split. -/
theorem pricedPatch_inside_of_mark_internal (N S : Mesh) (m s : SpatialInterval)
    (hg : N.IsTwoToOneGraded) (hS : S.IsTwoToOneGraded) (hs : s∈N.cells)
    (hneed : ∀ U : Mesh, N.Refines U → U.IsTwoToOneGraded → m∉U.cells →
      (N.splitMarkedCellsInternal {s}).Refines U) (hm : m∈S.internalCells) : s∈S.internalCells := by
  let J := N.treeJoin S
  have hmi : m∈J.internalCells := internalCells_mono_of_refines_internal (N.refines_treeJoin_right S) hm
  have hJ := hneed J (N.refines_treeJoin_left S) (N.treeJoin_isTwoToOneGraded S hg hS)
    (fun hleaf => J.not_internalCell_of_mem_cells m hleaf hmi)
  have hsJ : s∈J.internalCells := internalCells_mono_of_refines_internal hJ (by
    rw [N.internalCells_split_singleton_internal s hs]
    exact Finset.mem_insert_self ..)
  rw [N.internalCells_treeJoin_internal S] at hsJ
  exact (Finset.mem_union.mp hsJ).resolve_left (N.not_internalCell_of_mem_cells s hs)

end SpaceTimeOptimality.Optimality.OneDimForestMesh
