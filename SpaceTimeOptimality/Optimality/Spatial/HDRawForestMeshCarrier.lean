module

public import SpaceTimeOptimality.Optimality.Spatial.HDInitial
public import Mathlib.Data.Tree.Basic

@[expose] public section

namespace SpaceTimeOptimality.Optimality

/-- An unrestricted finite selection of split trees in one common HD forest. -/
structure HDRawForestMesh {n r : ℕ} {Ω : Set (HDPoint n)}
    (F : HDInitial n r Ω) where
  refinement : Fin r → BinaryTree Unit

end SpaceTimeOptimality.Optimality
