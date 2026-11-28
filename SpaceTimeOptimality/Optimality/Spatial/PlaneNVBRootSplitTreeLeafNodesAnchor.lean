module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRootSplitTreeCarrierAnchor
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBNodeLeafNodes

@[expose] public section

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBRootSplitTree

/-- The actual descendant nodes selected by the tree's leaves. -/
def leafNodes {r : ℕ} (tree : PlaneNVBRootSplitTree r) :
    List (PlaneNVBNode r) :=
  (⟨tree.root, []⟩ : PlaneNVBNode r).leafNodes tree.splits

end PlaneNVBRootSplitTree
end SpaceTimeOptimality.Optimality
