module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMeshV2
public import Mathlib.Basic.NNReal.Defs

/-! Literal core of one capped planar spatial search: Memory. -/

@[expose] public section

open Set

namespace SpaceTimeOptimality.Optimality

/-- Current physical leaves, their penalties, and the independent patch cost. -/
structure PlaneNVBCappedSearchMemory {Ω : Set NVBPlane} {r : ℕ}
    (a : PlaneNVBInitialV2 Ω r) where
  mesh : PlaneNVBMeshV2 Ω r a
  penalty : {n : PlaneNVBNode r // n ∈ mesh.val.leafNodes} → NNReal
  cost : ℕ

end SpaceTimeOptimality.Optimality
