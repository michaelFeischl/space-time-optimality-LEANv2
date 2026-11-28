module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBUniformTreeSplitLeaves

/-!
# Full planar NVB split tree at a fixed uniform generation
-/

@[expose] public section

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBUniformTree

/-- The full binary refinement tree after exactly `g` simultaneous splits. -/
def fullTree : ℕ → BinaryTree Unit
  | 0 => .nil
  | g + 1 => splitLeaves (fullTree g)

end PlaneNVBUniformTree
end SpaceTimeOptimality.Optimality
