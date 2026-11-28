module

public import SpaceTimeOptimality.Optimality.Spatial.TwoDimNVBLeftChild
public import SpaceTimeOptimality.Optimality.Spatial.TwoDimNVBRightChild

@[expose] public section

namespace SpaceTimeOptimality.Optimality
namespace TwoDimNVBTriangle

/-- The actual ordered, tagged child selected by a bit. -/
noncomputable def selectedChild (t : TwoDimNVBTriangle) (side : Bool) :
    TwoDimNVBTriangle :=
  if side then t.rightChild else t.leftChild

end TwoDimNVBTriangle
end SpaceTimeOptimality.Optimality
