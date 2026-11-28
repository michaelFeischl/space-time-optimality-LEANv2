module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimSpaceTimeAdmissibilityInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestRefinesLattice
public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestMeshPartition
public import SpaceTimeOptimality.Optimality.Spatial.OneDimClosedCellContainment
public import SpaceTimeOptimality.Optimality.Spatial.OneDimClosedCellVolume

/-! The unique physical reduced cell containing a fine interval in the
spatial error indicator of the adaptive heat model. -/

@[expose] public section

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}} {tEnd : {t : ℝ // 0 < t}}
    (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (i : Fin Q.time.slabCount) (T : {c : SpatialInterval // c ∈ (Q.spatial i).cells})

/-- A positive-length fine leaf has exactly one containing physical leaf on the
largest common coarsening of the current and succeeding meshes. -/
theorem OneDimSpaceTimeMesh.reducedCell_existsUnique_internal :
    ∃! C : {c : SpatialInterval // c ∈ (Q.reducedSpatial i).cells},
      T.val.oneDimClosedCell ⊆ C.val.oneDimClosedCell := by
  let N := Q.reducedSpatial i
  have href : N.Refines (Q.spatial i) := by
    by_cases h : i.val + 1 < Q.time.slabCount
    · change (Q.reducedSpatial i).Refines _
      rw [Q.reducedSpatial_of_successor i h]
      exact OneDimForestMesh.refines_treeMeet_left _ _
    · change (Q.reducedSpatial i).Refines _
      rw [Q.reducedSpatial_of_final i h]
      exact OneDimForestMesh.refines_refl _
  obtain ⟨C, hC, hin⟩ := href T.val T.property
  refine ⟨⟨C, hC⟩, hin, ?_⟩
  intro D hD
  apply Subtype.ext
  by_contra hne
  obtain ⟨x, hxl, hxr⟩ := exists_between T.val.left_lt_right
  have heC := (T.val.oneDimClosedCell_subset_iff_endpoints C).mp hin
  have heD := (T.val.oneDimClosedCell_subset_iff_endpoints D.val).mp hD
  exact N.cells_interior_disjoint D.val C D.property hC hne x
    ⟨lt_of_le_of_lt heD.1 hxl, lt_of_lt_of_le hxr heD.2⟩
    ⟨lt_of_le_of_lt heC.1 hxl, lt_of_lt_of_le hxr heC.2⟩

/-- The reduced physical leaf T⁺ used by both cell and face multipliers. -/
noncomputable def OneDimSpaceTimeMesh.reducedCellInternal :
    {c : SpatialInterval // c ∈ (Q.reducedSpatial i).cells} :=
  (Q.reducedCell_existsUnique_internal i T).choose

theorem OneDimSpaceTimeMesh.reducedCellInternal_iff
    (C : {c : SpatialInterval // c ∈ (Q.reducedSpatial i).cells}) :
    C = Q.reducedCellInternal i T ↔ T.val.oneDimClosedCell ⊆ C.val.oneDimClosedCell := by
  let h := Q.reducedCell_existsUnique_internal i T
  constructor
  · rintro rfl
    exact h.choose_spec.1
  · intro hc
    exact h.choose_spec.2 C hc

theorem OneDimSpaceTimeMesh.length_le_reducedCellInternal :
    T.val.right - T.val.left ≤
      (Q.reducedCellInternal i T).val.right - (Q.reducedCellInternal i T).val.left := by
  have h := (T.val.oneDimClosedCell_subset_iff_endpoints _).mp
    ((Q.reducedCellInternal_iff i T _).mp rfl)
  exact sub_le_sub h.2 h.1

/-- On the last time slab the selected reduced leaf is precisely the fine leaf. -/
theorem OneDimSpaceTimeMesh.reducedCellInternal_of_final (h : ¬ i.val + 1 < Q.time.slabCount) :
    (Q.reducedCellInternal i T).val = T.val := by
  let C : {c : SpatialInterval // c ∈ (Q.reducedSpatial i).cells} :=
    ⟨T.val, by rw [Q.reducedSpatial_of_final i h]; exact T.property⟩
  have heq : C = Q.reducedCellInternal i T := (Q.reducedCellInternal_iff i T C).mpr Set.Subset.rfl
  exact (congrArg Subtype.val heq).symm

end SpaceTimeOptimality.Optimality
