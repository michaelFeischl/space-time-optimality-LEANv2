module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBNodeLeafNodes

/-! Selectively bisect leaves of a binary refinement tree. -/

@[expose] public section

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBSelectiveSplitV2

/-- At each current leaf, split precisely when that history is selected. -/
def splitSelected {r : ℕ} (P : Finset (PlaneNVBNode r))
    (node : PlaneNVBNode r) : BinaryTree Unit → BinaryTree Unit
  | .nil => if node ∈ P then .node () .nil .nil else .nil
  | .node () left right =>
      .node ()
        (splitSelected P (node.child false) left)
        (splitSelected P (node.child true) right)

end PlaneNVBSelectiveSplitV2
end SpaceTimeOptimality.Optimality
