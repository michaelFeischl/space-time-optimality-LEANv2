module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBInitial
public import Mathlib.Data.Tree.Basic

@[expose] public section

namespace SpaceTimeOptimality.Optimality

/-- An unrestricted finite selection of split trees in one common planar forest. -/
structure PlaneNVBRawForestMesh {Ω : Set NVBPlane} {r : ℕ}
    (a : PlaneNVBInitial Ω r) where
  refinement : Fin r → BinaryTree Unit

end SpaceTimeOptimality.Optimality
