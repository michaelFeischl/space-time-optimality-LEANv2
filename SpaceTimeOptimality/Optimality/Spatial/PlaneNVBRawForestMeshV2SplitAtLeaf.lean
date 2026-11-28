module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBTreeSplitAtLeaf
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRawForestMeshV2Carrier
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBNodeCarrier

/-!
# One requested local bisection in a corrected planar V2 raw forest
-/

@[expose] public section

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBRawForestMeshV2

/-- Bisect one currently selected leaf history and change no other root
tree. Return `none` when the request does not name a current leaf. This is
the raw bisection before conforming spatial completion. -/
def splitAtLeaf {Ω : Set NVBPlane} {r : ℕ}
    {a : PlaneNVBInitialV2 Ω r} (M : PlaneNVBRawForestMeshV2 a)
    (node : PlaneNVBNode r) : Option (PlaneNVBRawForestMeshV2 a) :=
  (PlaneNVBTree.splitAtLeaf (M.refinement node.root) node.path).map
    fun tree => ⟨Function.update M.refinement node.root tree⟩

end PlaneNVBRawForestMeshV2
end SpaceTimeOptimality.Optimality
