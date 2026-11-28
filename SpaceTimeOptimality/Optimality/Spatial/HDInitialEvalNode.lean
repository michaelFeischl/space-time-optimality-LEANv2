module

public import SpaceTimeOptimality.Optimality.Spatial.HDInitial
public import SpaceTimeOptimality.Optimality.Spatial.HDNode
public import SpaceTimeOptimality.Optimality.Spatial.HDTaggedSimplexDescendant

@[expose] public section

namespace SpaceTimeOptimality.Optimality
namespace HDInitial

/-- Evaluate the ordered tagged simplex at one root-and-history forest node. -/
noncomputable def evalNode {n r : ℕ} {Ω : Set (HDPoint n)}
    (F : HDInitial n r Ω) (node : HDNode r) : HDTaggedSimplex n :=
  (F.val node.root).descendant node.path

end HDInitial
end SpaceTimeOptimality.Optimality
