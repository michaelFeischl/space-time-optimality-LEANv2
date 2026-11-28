module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimTreeRefinementCount
public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestMeshCells

public section

namespace SpaceTimeOptimality.Optimality

/-- One midpoint split at an explicitly named leaf path in a full binary tree. -/
inductive OneDimTreeSplitAt :
    List Bool → BinaryTree Unit → BinaryTree Unit → Prop
  | leaf : OneDimTreeSplitAt [] .nil (.node () .nil .nil)
  | left {path : List Bool} {before after right : BinaryTree Unit}
      (h : OneDimTreeSplitAt path before after) :
      OneDimTreeSplitAt (false :: path)
        (.node () before right) (.node () after right)
  | right {path : List Bool} {left before after : BinaryTree Unit}
      (h : OneDimTreeSplitAt path before after) :
      OneDimTreeSplitAt (true :: path)
        (.node () left before) (.node () left after)

/-- Forgetting the path gives the previously single-leaf split. -/
theorem OneDimTreeSplitAt.toSplit {path : List Bool}
    {before after : BinaryTree Unit}
    (h : OneDimTreeSplitAt path before after) : OneDimTreeSplit before after := by
  induction h with
  | leaf => exact .leaf
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

/-- The named path was a leaf of the tree before the split. -/
theorem OneDimTreeSplitAt.path_mem_leafPaths {path : List Bool}
    {before after : BinaryTree Unit}
    (h : OneDimTreeSplitAt path before after) :
    path ∈ OneDimForestMesh.cells.leafPaths before := by
  induction h with
  | leaf => simp [OneDimForestMesh.cells.leafPaths]
  | left _ ih => simp [OneDimForestMesh.cells.leafPaths, ih]
  | right _ ih => simp [OneDimForestMesh.cells.leafPaths, ih]

/-- One path-indexed midpoint split adds exactly one leaf. -/
theorem OneDimTreeSplitAt.numLeaves_eq_succ {path : List Bool}
    {before after : BinaryTree Unit}
    (h : OneDimTreeSplitAt path before after) :
    after.numLeaves = before.numLeaves + 1 :=
  h.toSplit.numLeaves_eq_succ

/-- Every existing one-leaf split admits an explicit path witness. -/
theorem OneDimTreeSplit.exists_splitAt {before after : BinaryTree Unit}
    (h : OneDimTreeSplit before after) :
    ∃ path : List Bool, OneDimTreeSplitAt path before after := by
  induction h with
  | leaf => exact ⟨[], .leaf⟩
  | left _ ih =>
      obtain ⟨path, hpath⟩ := ih
      exact ⟨false :: path, .left hpath⟩
  | right _ ih =>
      obtain ⟨path, hpath⟩ := ih
      exact ⟨true :: path, .right hpath⟩

end SpaceTimeOptimality.Optimality
