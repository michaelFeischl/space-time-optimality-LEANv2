module

public import Mathlib.Data.Tree.Basic

public section

namespace SpaceTimeOptimality.Optimality

/-- The full binary midpoint tree after exactly `g` uniform generations. -/
@[expose] def oneDimFullGenerationTree : ℕ → BinaryTree Unit
  | 0 => .nil
  | g + 1 => .node () (oneDimFullGenerationTree g) (oneDimFullGenerationTree g)

end SpaceTimeOptimality.Optimality
