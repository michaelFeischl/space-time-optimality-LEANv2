module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchCatalogEvent
import SpaceTimeOptimality.Optimality.Providers.PlaneNVBCappedSearchCatalogFixedBudget

public section

namespace SpaceTimeOptimality.Optimality

/-- Every permitted event sequence on the finite catalog at one fixed positive
budget is well founded, independently of processing order and local ties. -/
theorem PlaneNVBCappedSearchCatalogEvent.fixed_budget_well_founded
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (catalog : Finset (ℝ × ℝ))
    (floor : {node : ℝ × ℝ // node ∈ catalog} → PlaneNVBMeshV2 Ω r a)
    (w : {node : ℝ × ℝ // node ∈ catalog} → PlaneNVBNode r → NNReal)
    (target : {t : NNReal // 0 < t}) (budget : {b : ℕ // 0 < b}) :
    WellFounded (fun after before : PlaneNVBCappedSearchCatalogState a catalog =>
      ∃ label : {node : ℝ × ℝ // node ∈ catalog} ×
          Option (PlaneNVBCappedSearchAction r),
        PlaneNVBCappedSearchCatalogEvent catalog floor w target budget
          before label after) :=

by exact SpaceTimeOptimality.Optimality.Provider.planeNVBCappedSearchCatalogFixedBudget

end SpaceTimeOptimality.Optimality

