module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimTreeRefinement

public section

namespace SpaceTimeOptimality.Optimality

/-- Recursive midpoint refinement cannot decrease the number of leaf cells. -/
theorem OneDimTreeRefines.numLeaves_le {coarse fine : BinaryTree Unit}
    (h : OneDimTreeRefines coarse fine) :
    coarse.numLeaves ≤ fine.numLeaves := by
  induction h with
  | leaf fine =>
      simpa only [BinaryTree.numLeaves] using Nat.succ_le_iff.mpr fine.numLeaves_pos
  | node hLeft hRight ihLeft ihRight =>
      simpa using Nat.add_le_add ihLeft ihRight

/-- An elementary midpoint split creates exactly one additional leaf cell. -/
theorem OneDimTreeSplit.numLeaves_eq_succ {before after : BinaryTree Unit}
    (h : OneDimTreeSplit before after) :
    after.numLeaves = before.numLeaves + 1 := by
  induction h with
  | leaf => simp
  | left _ ih =>
      simp only [BinaryTree.numLeaves] at ih ⊢
      omega
  | right _ ih =>
      simp only [BinaryTree.numLeaves] at ih ⊢
      omega

end SpaceTimeOptimality.Optimality
