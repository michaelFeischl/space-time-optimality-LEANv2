module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimTreeRefinesAnchor

public section

namespace SpaceTimeOptimality.Optimality

/-- The largest common midpoint coarsening of two full binary root trees. -/
@[expose] def OneDimTreeRefines.meet :
    BinaryTree Unit → BinaryTree Unit → BinaryTree Unit
  | .node () left right, .node () left' right' =>
      .node () (meet left left') (meet right right')
  | _, _ => .nil

end SpaceTimeOptimality.Optimality
