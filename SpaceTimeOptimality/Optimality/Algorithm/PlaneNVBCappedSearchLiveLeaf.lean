module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchMemory

/-! Literal core of one capped planar spatial search: LiveLeaf. -/

@[expose] public section

open Set

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBCappedSearchMemory

variable {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}

/-- Penalties have values only at actual live node identities. -/
abbrev LiveLeaf (s : PlaneNVBCappedSearchMemory a) :=
  {n : PlaneNVBNode r // n ∈ s.mesh.val.leafNodes}

end PlaneNVBCappedSearchMemory
end SpaceTimeOptimality.Optimality
