module

public import Mathlib.Data.Tree.Basic

public section

namespace SpaceTimeOptimality.Optimality

/-- Recursive expansion of a finite full binary tree by midpoint leaf splits. -/
inductive OneDimTreeRefines : BinaryTree Unit → BinaryTree Unit → Prop
  | leaf (fine : BinaryTree Unit) : OneDimTreeRefines .nil fine
  | node {coarseLeft coarseRight fineLeft fineRight : BinaryTree Unit}
      (left : OneDimTreeRefines coarseLeft fineLeft)
      (right : OneDimTreeRefines coarseRight fineRight) :
      OneDimTreeRefines (.node () coarseLeft coarseRight)
        (.node () fineLeft fineRight)

end SpaceTimeOptimality.Optimality
