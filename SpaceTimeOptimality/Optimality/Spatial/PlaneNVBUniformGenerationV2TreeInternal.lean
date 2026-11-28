module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBUniformTreeSplitLeaves

/-!
# Leafwise expansion of finite planar NVB split trees
-/

@[expose] public section

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBUniformTree

/-- Leafwise expansion appends exactly one child bit to each old leaf path. -/
theorem leafNodes_splitLeaves {r : ℕ}
    (node : PlaneNVBNode r) (tree : BinaryTree Unit) :
    node.leafNodes (splitLeaves tree) =
      (node.leafNodes tree).flatMap fun leaf =>
        [leaf.child false, leaf.child true] := by
  induction tree generalizing node with
  | nil => simp [splitLeaves, PlaneNVBNode.leafNodes]
  | node value left right ihl ihr =>
      cases value
      simp [splitLeaves, PlaneNVBNode.leafNodes,
        ihl, ihr, List.flatMap_append]

end PlaneNVBUniformTree
end SpaceTimeOptimality.Optimality
