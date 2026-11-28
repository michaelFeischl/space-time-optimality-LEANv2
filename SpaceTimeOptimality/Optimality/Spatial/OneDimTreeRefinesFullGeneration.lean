module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimUniformGenerationMesh
public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestRefinesStructural

public section

namespace SpaceTimeOptimality.Optimality

/-- A full uniform midpoint generation refines every tree of at most its depth. -/
theorem OneDimTreeRefines.to_fullGeneration_of_height_le
    (tree : BinaryTree Unit) (g : ℕ) (h : tree.height ≤ g) :
    OneDimTreeRefines tree (oneDimFullGenerationTree g) := by
  induction tree generalizing g with
  | nil => exact .leaf _
  | node value left right ihLeft ihRight =>
      cases value
      cases g with
      | zero =>
          simp only [BinaryTree.height] at h
          omega
      | succ g =>
          have hmax : max left.height right.height ≤ g := by
            simp only [BinaryTree.height] at h
            omega
          have hleft : left.height ≤ g :=
            (le_max_left left.height right.height).trans hmax
          have hright : right.height ≤ g :=
            (le_max_right left.height right.height).trans hmax
          exact .node (ihLeft g hleft) (ihRight g hright)

/-- A common height bound yields physical refinement by a uniform mesh. -/
theorem OneDimForestMesh.refines_uniformGeneration_of_height_le
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount) (g : ℕ)
    (h : ∀ root, (M.refinement root).height ≤ g) :
    M.Refines (oneDimUniformGenerationMesh domain rootCount g) := by
  apply (M.refines_iff_structurallyRefines _).2
  intro root
  exact OneDimTreeRefines.to_fullGeneration_of_height_le
    (M.refinement root) g (h root)

end SpaceTimeOptimality.Optimality
