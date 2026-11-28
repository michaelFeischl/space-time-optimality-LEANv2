module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBNodeCarrier
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBNodeDescendant

@[expose] public section

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBInitial

/-- Evaluate the tagged physical triangle at a history-identified forest node. -/
noncomputable def nodeTriangle {Ω : Set NVBPlane} {r : ℕ}
    (a : PlaneNVBInitial Ω r) (node : PlaneNVBNode r) : TwoDimNVBTriangle :=
  (a.val node.root).descendant node.path

end PlaneNVBInitial
end SpaceTimeOptimality.Optimality
