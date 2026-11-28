module

public import SpaceTimeOptimality.Optimality.Spatial.HDInitial

@[expose] public section

namespace SpaceTimeOptimality.Optimality

/-- A root identity and a finite sequence of published child choices. -/
structure HDNode (r : ℕ) where
  root : Fin r
  path : List Bool
deriving DecidableEq

end SpaceTimeOptimality.Optimality
