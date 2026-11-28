module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimInitialProjectionRefinementInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimSpaceTimeAdmissibilityInternal

/-! A reduced right-endpoint value belongs to the current spatial FE space
and, at an interior cut, to the next one. -/

public section

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}} {tEnd : {t : ℝ // 0 < t}}

theorem OneDimSpaceTimeMesh.reducedFE_subset_current (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (p : {q : ℕ // 1 ≤ q}) (i : Fin Q.time.slabCount) :
    oneDimConformingFESpace domain rootCount p (Q.reducedSpatial i) ⊆
      oneDimConformingFESpace domain rootCount p (Q.spatial i) := by
  by_cases h : i.val + 1 < Q.time.slabCount
  · rw [Q.reducedSpatial_of_successor i h]
    exact oneDimConformingFESpace_subset_of_refines p (OneDimForestMesh.refines_treeMeet_left _ _)
  · rw [Q.reducedSpatial_of_final i h]

theorem OneDimSpaceTimeMesh.reducedFE_subset_next (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (p : {q : ℕ // 1 ≤ q}) (i : Fin Q.time.slabCount) (h : i.val + 1 < Q.time.slabCount) :
    oneDimConformingFESpace domain rootCount p (Q.reducedSpatial i) ⊆
      oneDimConformingFESpace domain rootCount p (Q.spatial ⟨i.val + 1, h⟩) := by
  rw [Q.reducedSpatial_of_successor i h]
  exact oneDimConformingFESpace_subset_of_refines p (OneDimForestMesh.refines_treeMeet_right _ _)

end SpaceTimeOptimality.Optimality
