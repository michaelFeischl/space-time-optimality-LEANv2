module

public import SpaceTimeOptimality.Optimality.Spatial.HDTaggedSimplex
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint

@[expose] public section

namespace SpaceTimeOptimality.Optimality

namespace HDStevensonChildInternal

def rightIndex {n : ℕ} (γ : Fin n) (i : Fin (n + 1)) : Fin (n + 1) :=
  ⟨if i.val = 0 then n else if i.val = 1 then 0 else if i.val ≤ γ.val + 1
    then i.val - 1 else n + γ.val + 1 - i.val, by
    split_ifs <;> omega⟩

end HDStevensonChildInternal

end SpaceTimeOptimality.Optimality
