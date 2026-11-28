module

public import SpaceTimeOptimality.Optimality.Spatial.HDTaggedSimplexLeftChild
public import SpaceTimeOptimality.Optimality.Spatial.HDTaggedSimplexRightChild

@[expose] public section

namespace SpaceTimeOptimality.Optimality

/-- Select the actual published ordered Stevenson child by the forest bit. -/
noncomputable def HDTaggedSimplex.selectedChild {n : ℕ}
    (s : HDTaggedSimplex n) (side : Bool) : HDTaggedSimplex n :=
  if side then s.rightChild else s.leftChild

end SpaceTimeOptimality.Optimality
