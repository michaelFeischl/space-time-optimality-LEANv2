module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchLiveLeaf

/-! Literal core of one capped planar spatial search: Priority. -/

@[expose] public section

open Set

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBCappedSearchMemory

variable {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}

/-- The source modified priority, including its explicit zero-weight case. -/
noncomputable def priority (s : PlaneNVBCappedSearchMemory a)
    (w : PlaneNVBNode r → NNReal) (n : s.LiveLeaf) : NNReal :=
  if 0 < w n.val then (s.penalty n + (w n.val)⁻¹)⁻¹ else 0

end PlaneNVBCappedSearchMemory
end SpaceTimeOptimality.Optimality
