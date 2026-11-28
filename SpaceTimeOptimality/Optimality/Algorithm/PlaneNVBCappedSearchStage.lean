module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchLiveLeaf

/-! Literal core of one capped planar spatial search: Stage. -/

@[expose] public section

open Set

namespace SpaceTimeOptimality.Optimality

/-- A pending mark is retained across the cap boundary without a penalty update. -/
inductive PlaneNVBCappedSearchStage {Ω : Set NVBPlane} {r : ℕ}
    (a : PlaneNVBInitialV2 Ω r) where
  | ready
  | skipped
  | running (memory : PlaneNVBCappedSearchMemory a)
  | marked (memory : PlaneNVBCappedSearchMemory a) (mark : memory.LiveLeaf)
  | capped (memory : PlaneNVBCappedSearchMemory a) (mark : memory.LiveLeaf)
  | retained (memory : PlaneNVBCappedSearchMemory a)

end SpaceTimeOptimality.Optimality
