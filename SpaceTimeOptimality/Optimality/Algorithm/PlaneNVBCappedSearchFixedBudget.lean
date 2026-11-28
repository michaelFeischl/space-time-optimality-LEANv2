module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchEvent
import SpaceTimeOptimality.Optimality.Providers.PlaneNVBCappedSearchFixedBudget

public section

namespace SpaceTimeOptimality.Optimality

/-- Every sequence of capped-search events at a fixed positive budget is
well founded, including every permitted maximizing tie. -/
theorem PlaneNVBCappedSearchEvent.fixed_budget_well_founded
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (floor : PlaneNVBMeshV2 Ω r a) (w : PlaneNVBNode r → NNReal)
    (target : {t : NNReal // 0 < t}) :
    WellFounded (fun after before : PlaneNVBCappedSearchState a =>
      before.budget = after.budget ∧
        ∃ action : PlaneNVBCappedSearchAction r,
          PlaneNVBCappedSearchEvent floor w target before action after) :=

by exact SpaceTimeOptimality.Optimality.Provider.planeNVBCappedSearchFixedBudget

end SpaceTimeOptimality.Optimality

