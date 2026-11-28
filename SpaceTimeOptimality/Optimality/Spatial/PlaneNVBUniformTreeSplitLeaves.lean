module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBNodeLeafNodes

/-!
# Simultaneous splitting of every leaf of a planar NVB history tree
-/

@[expose] public section

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBUniformTree

/-- Split every existing leaf once, preserving all earlier split histories. -/
def splitLeaves : BinaryTree Unit → BinaryTree Unit
  | .nil => .node () .nil .nil
  | .node () left right =>
      .node () (splitLeaves left) (splitLeaves right)

end PlaneNVBUniformTree
end SpaceTimeOptimality.Optimality
