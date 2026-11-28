module

public import SpaceTimeOptimality.Optimality.Spatial.HDTaggedSimplex
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint

@[expose] public section

namespace SpaceTimeOptimality.Optimality

namespace HDStevensonChildInternal

def nextKind {n : ℕ} (γ : Fin n) : Fin n :=
  ⟨(γ.val + 1) % n, Nat.mod_lt _ (by have := γ.isLt; omega : 0 < n)⟩

end HDStevensonChildInternal

end SpaceTimeOptimality.Optimality
