module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchLiveLeaf

/-! Literal core of one capped planar spatial search: MarkedPenalty. -/

@[expose] public section

open Set

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBCappedSearchMemory

variable {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}

/-- Change the selected leaf's penalty before assigning survivor/child values. -/
noncomputable def markedPenalty (s : PlaneNVBCappedSearchMemory a)
    (w : PlaneNVBNode r → NNReal) (mark n : s.LiveLeaf) : NNReal :=
  if n.val = mark.val then s.penalty n + (w mark.val)⁻¹ else s.penalty n

end PlaneNVBCappedSearchMemory
end SpaceTimeOptimality.Optimality
