module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchMemory
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-! Literal core of one capped planar spatial search: LeafSum. -/

@[expose] public section

open Set

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBCappedSearchMemory

variable {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}

/-- The retained spatial leaf sum, derived from the actual current leaves. -/
noncomputable def leafSum (s : PlaneNVBCappedSearchMemory a)
    (w : PlaneNVBNode r → NNReal) : NNReal :=
  ∑ n : Fin s.mesh.val.leafNodes.length, w (s.mesh.val.leafNodes.get n)

end PlaneNVBCappedSearchMemory
end SpaceTimeOptimality.Optimality
