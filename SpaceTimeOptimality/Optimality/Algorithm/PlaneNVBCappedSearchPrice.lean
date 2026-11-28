module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchState

/-! Literal core of one capped planar spatial search: Price. -/

@[expose] public section

open Set

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBCappedSearchState

variable {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}

/-- The manuscript's price at the unchanged positive phase target. -/
noncomputable def price (s : PlaneNVBCappedSearchState a)
    (target : {t : NNReal // 0 < t}) : NNReal :=
  target.val ^ 2 / (s.budget.val : NNReal)

end PlaneNVBCappedSearchState
end SpaceTimeOptimality.Optimality
