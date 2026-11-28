module

public import SpaceTimeOptimality.Optimality.Spatial.HDNode

@[expose] public section

namespace SpaceTimeOptimality.Optimality
namespace HDNode

/-- Append a published child choice while preserving the root and history. -/
def child {r : ℕ} (node : HDNode r) (side : Bool) : HDNode r :=
  ⟨node.root, node.path ++ [side]⟩

end HDNode
end SpaceTimeOptimality.Optimality
