module

public import Mathlib.Data.Tree.Basic

/-! Path-level internal-node predicate for finite full-binary NVB trees. -/

@[expose] public section

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBTree

/-- The requested bit history identifies a split node of the finite tree. -/
def isInternalAt : BinaryTree Unit → List Bool → Prop
  | .nil, _ => False
  | .node () _ _, [] => True
  | .node () left _, false :: rest => isInternalAt left rest
  | .node () _ right, true :: rest => isInternalAt right rest

end PlaneNVBTree
end SpaceTimeOptimality.Optimality
