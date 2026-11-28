module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBInitialV2
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBNodeCarrier
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBNodeDescendant

@[expose] public section

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBInitialV2

/-- Evaluate the tagged physical triangle at a history-identified forest node. -/
noncomputable def nodeTriangle {Ω : Set NVBPlane} {r : ℕ}
    (a : PlaneNVBInitialV2 Ω r) (node : PlaneNVBNode r) : TwoDimNVBTriangle :=
  (a.val node.root).descendant node.path

end PlaneNVBInitialV2
end SpaceTimeOptimality.Optimality
