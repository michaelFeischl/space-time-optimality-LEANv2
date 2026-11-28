module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBNodeCarrier

@[expose] public section

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBNode

/-- Append a child choice while preserving the root identity and history. -/
def child {r : ℕ} (node : PlaneNVBNode r) (side : Bool) : PlaneNVBNode r :=
  ⟨node.root, node.path ++ [side]⟩

end PlaneNVBNode
end SpaceTimeOptimality.Optimality
