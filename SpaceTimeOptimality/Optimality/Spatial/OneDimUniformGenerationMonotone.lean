module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimTreeRefinesFullGeneration

public section

namespace SpaceTimeOptimality.Optimality

/-- The full midpoint tree has exactly its generation number as height. -/
theorem oneDimFullGenerationTree_height (g : ℕ) :
    (oneDimFullGenerationTree g).height = g := by
  induction g with
  | zero => rfl
  | succ g ih =>
      simp only [oneDimFullGenerationTree, BinaryTree.height, ih, max_self]

/-- Later uniform generations physically refine earlier ones on the same roots. -/
theorem oneDimUniformGenerationMesh_refines_of_le
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    {g h : ℕ} (hgh : g ≤ h) :
    (oneDimUniformGenerationMesh domain rootCount g).Refines
      (oneDimUniformGenerationMesh domain rootCount h) := by
  apply (oneDimUniformGenerationMesh domain rootCount g).refines_uniformGeneration_of_height_le h
  intro root
  change (oneDimFullGenerationTree g).height ≤ h
  simpa only [oneDimFullGenerationTree_height] using hgh

end SpaceTimeOptimality.Optimality
