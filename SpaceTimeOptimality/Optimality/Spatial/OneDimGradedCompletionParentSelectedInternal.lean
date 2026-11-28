module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimGradedCompletionAncestorStepInternal

/-! Transfer parent-neighbor geometry back to the exact finite selected set. -/

public section

namespace SpaceTimeOptimality.Optimality

/-- The source's finite set includes any existing immediate same-generation
neighbor of an original bisected physical interval. -/
theorem OneDimForestMesh.sameLevelNeighbor_mem_gradedCompletionCells
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount) (B U : SpatialInterval)
    (hB : B ∈ M.internalCells)
    (hU : U = B.sameLevelLeft ∨ U = B.sameLevelRight)
    (hUniform : SpatialInterval.IsUniformForestCell domain rootCount U) :
    U ∈ M.gradedCompletionCells := by
  classical
  simp only [OneDimForestMesh.gradedCompletionCells, Finset.mem_union]
  rcases hU with hleft | hright
  · left
    right
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_image.mpr ⟨B,hB,hleft.symm⟩,hUniform⟩
  · right
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_image.mpr ⟨B,hB,hright.symm⟩,hUniform⟩

end SpaceTimeOptimality.Optimality
