module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestMeshPartition
public import Mathlib.Data.List.FinRange

public section

namespace SpaceTimeOptimality.Optimality

/-- The leaf-path enumeration has exactly the binary tree's number of leaves. -/
theorem OneDimForestMesh.leafPaths_length (tree : BinaryTree Unit) :
    (OneDimForestMesh.cells.leafPaths tree).length = tree.numLeaves := by
  induction tree with
  | nil => rfl
  | node _ left right ihLeft ihRight =>
      simp [OneDimForestMesh.cells.leafPaths, BinaryTree.numLeaves,
        ihLeft, ihRight]

/-- The physical cell count is the sum of leaf counts over all uniform roots. -/
theorem OneDimForestMesh.cells_length_eq_sum_numLeaves
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount) :
    M.cells.length =
      ((List.finRange rootCount.val).map fun root =>
        (M.refinement root).numLeaves).sum := by
  simp [OneDimForestMesh.cells, List.length_flatMap,
    OneDimForestMesh.leafPaths_length]

/-- There is at least one physical leaf cell per uniform root. -/
theorem OneDimForestMesh.rootCount_le_cells_length
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount) :
    rootCount.val ≤ M.cells.length := by
  have hbound (roots : List (Fin rootCount.val)) :
      roots.length ≤
        (roots.map fun root => (M.refinement root).numLeaves).sum := by
    induction roots with
    | nil => simp
    | cons root rest ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        have hpos := BinaryTree.numLeaves_pos (M.refinement root)
        omega
  rw [M.cells_length_eq_sum_numLeaves]
  simpa using hbound (List.finRange rootCount.val)

end SpaceTimeOptimality.Optimality
