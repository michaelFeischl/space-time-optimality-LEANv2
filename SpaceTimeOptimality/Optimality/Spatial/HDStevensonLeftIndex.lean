module

public import SpaceTimeOptimality.Optimality.Spatial.HDTaggedSimplex
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint

@[expose] public section

namespace SpaceTimeOptimality.Optimality

namespace HDStevensonChildInternal

def leftIndex (n : ℕ) (i : Fin (n + 1)) : Fin (n + 1) :=
  ⟨if i.val = 0 then 0 else if i.val = 1 then n else i.val - 1, by
    split_ifs <;> omega⟩

end HDStevensonChildInternal

end SpaceTimeOptimality.Optimality
