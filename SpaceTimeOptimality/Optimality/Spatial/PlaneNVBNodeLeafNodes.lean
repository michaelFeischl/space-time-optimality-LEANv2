module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBNodeChild
public import Mathlib.Data.Tree.Basic

@[expose] public section

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBNode

/-- History-identified leaves below a node for a finite split tree. -/
def leafNodes {r : ℕ} (node : PlaneNVBNode r) :
    BinaryTree Unit → List (PlaneNVBNode r)
  | .nil => [node]
  | .node () left right =>
      leafNodes (node.child false) left ++ leafNodes (node.child true) right

end PlaneNVBNode
end SpaceTimeOptimality.Optimality
