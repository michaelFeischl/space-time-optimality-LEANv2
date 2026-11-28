module

public import Mathlib.Data.Tree.Basic

@[expose] public section

namespace SpaceTimeOptimality.Optimality

/-- A finite full-binary split tree attached to one initial root. -/
structure PlaneNVBRootSplitTree (r : ℕ) where
  root : Fin r
  splits : BinaryTree Unit

end SpaceTimeOptimality.Optimality
