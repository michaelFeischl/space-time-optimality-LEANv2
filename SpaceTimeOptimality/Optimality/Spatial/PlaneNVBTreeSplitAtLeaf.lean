module

public import Mathlib.Data.Tree.Basic

/-!
# One exact local bisection in a finite planar NVB split tree
-/

@[expose] public section

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBTree

/-- Bisect exactly the leaf at `path`; return `none` if `path` does not name
a current leaf. `false` and `true` follow left and right branches. -/
def splitAtLeaf : BinaryTree Unit → List Bool → Option (BinaryTree Unit)
  | .nil, [] => some (.node () .nil .nil)
  | .nil, _ :: _ => none
  | .node () _ _, [] => none
  | .node () left right, false :: path =>
      (splitAtLeaf left path).map fun left' => .node () left' right
  | .node () left right, true :: path =>
      (splitAtLeaf right path).map fun right' => .node () left right'

end PlaneNVBTree
end SpaceTimeOptimality.Optimality
