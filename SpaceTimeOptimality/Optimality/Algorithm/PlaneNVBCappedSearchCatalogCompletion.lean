module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchCatalogEvent
public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchCatalogInitial
import SpaceTimeOptimality.Optimality.Providers.PlaneNVBCappedSearchCatalogCompletion

public section

namespace SpaceTimeOptimality.Optimality

theorem PlaneNVBCappedSearchCatalogEvent.exists_initialized_completed_extension
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (catalog : Finset (ℝ × ℝ))
    (floor : {node : ℝ × ℝ // node ∈ catalog} → PlaneNVBMeshV2 Ω r a)
    (w : {node : ℝ × ℝ // node ∈ catalog} → PlaneNVBNode r → NNReal)
    (target : {t : NNReal // 0 < t}) (budget : {b : ℕ // 0 < b})
    (start : PlaneNVBCappedSearchCatalogState a catalog)
    (history : Relation.ReflTransGen
        (fun before after : PlaneNVBCappedSearchCatalogState a catalog =>
          ∃ label : {node : ℝ × ℝ // node ∈ catalog} ×
              Option (PlaneNVBCappedSearchAction r),
            PlaneNVBCappedSearchCatalogEvent catalog floor w target budget
              before label after)
        (PlaneNVBCappedSearchCatalogState.initial a catalog) start) :
    ∃ last : PlaneNVBCappedSearchCatalogState a catalog,
      Relation.ReflTransGen
        (fun before after : PlaneNVBCappedSearchCatalogState a catalog =>
          ∃ label : {node : ℝ × ℝ // node ∈ catalog} ×
              Option (PlaneNVBCappedSearchAction r),
            PlaneNVBCappedSearchCatalogEvent catalog floor w target budget
              before label after)
        start last ∧
      Relation.ReflTransGen
        (fun before after : PlaneNVBCappedSearchCatalogState a catalog =>
          ∃ label : {node : ℝ × ℝ // node ∈ catalog} ×
              Option (PlaneNVBCappedSearchAction r),
            PlaneNVBCappedSearchCatalogEvent catalog floor w target budget
              before label after)
        (PlaneNVBCappedSearchCatalogState.initial a catalog) last ∧
      last.pending = ∅ ∧
      (∀ node : {node : ℝ × ℝ // node ∈ catalog},
        (last.stages node = .skipped ∨
          (∃ (memory : PlaneNVBCappedSearchMemory a) (mark : memory.LiveLeaf),
            last.stages node = .capped memory mark) ∨
          (∃ memory : PlaneNVBCappedSearchMemory a,
            last.stages node = .retained memory)) ∧
        Relation.ReflTransGen
          (fun before after : PlaneNVBCappedSearchState a =>
            before.budget = after.budget ∧
              ∃ action : PlaneNVBCappedSearchAction r,
                PlaneNVBCappedSearchEvent (floor node) (w node) target
                  before action after)
          ⟨budget, .ready⟩ ⟨budget, last.stages node⟩) ∧
      (¬ ∃ (label : {node : ℝ × ℝ // node ∈ catalog} ×
            Option (PlaneNVBCappedSearchAction r))
          (next : PlaneNVBCappedSearchCatalogState a catalog),
        PlaneNVBCappedSearchCatalogEvent catalog floor w target budget
          last label next) :=

by exact SpaceTimeOptimality.Optimality.Provider.planeNVBCappedSearchCatalogCompletion

end SpaceTimeOptimality.Optimality

