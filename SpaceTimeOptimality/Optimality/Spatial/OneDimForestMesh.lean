module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestCell
public import Mathlib.Data.Tree.Basic

public section

namespace SpaceTimeOptimality.Optimality

/-- A finite one-dimensional mesh selected by midpoint refinement at each uniform root. -/
structure OneDimForestMesh (domain : SpatialInterval)
    (rootCount : {n : ℕ // 0 < n}) where
  refinement : Fin rootCount.val → BinaryTree Unit

end SpaceTimeOptimality.Optimality
