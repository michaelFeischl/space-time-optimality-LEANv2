module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBInitial

@[expose] public section

namespace SpaceTimeOptimality.Optimality

/-- A root identity and a finite sequence of child choices. -/
structure PlaneNVBNode (r : ℕ) where
  root : Fin r
  path : List Bool
deriving DecidableEq

end SpaceTimeOptimality.Optimality
