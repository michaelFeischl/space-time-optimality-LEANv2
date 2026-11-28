module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBInitialV2
public import Mathlib.Data.Tree.Basic

@[expose] public section

namespace SpaceTimeOptimality.Optimality

/-- An unrestricted finite selection of split trees in one common planar forest. -/
structure PlaneNVBRawForestMeshV2 {Ω : Set NVBPlane} {r : ℕ}
    (a : PlaneNVBInitialV2 Ω r) where
  refinement : Fin r → BinaryTree Unit

end SpaceTimeOptimality.Optimality
