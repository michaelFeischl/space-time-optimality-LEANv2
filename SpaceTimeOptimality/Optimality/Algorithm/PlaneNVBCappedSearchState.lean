module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchStage

/-! Literal core of one capped planar spatial search: State. -/

@[expose] public section

open Set

namespace SpaceTimeOptimality.Optimality

/-- One local attempt, including its positive cap and resumable status. -/
structure PlaneNVBCappedSearchState {Ω : Set NVBPlane} {r : ℕ}
    (a : PlaneNVBInitialV2 Ω r) where
  budget : {b : ℕ // 0 < b}
  stage : PlaneNVBCappedSearchStage a

end SpaceTimeOptimality.Optimality
