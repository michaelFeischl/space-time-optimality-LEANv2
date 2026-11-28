module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchEvent
public import SpaceTimeOptimality.Optimality.Providers.PlaneNVBCappedSearchCompletion

public section

namespace SpaceTimeOptimality.Optimality

/-- Every initialized finite legal prefix has a finite completed extension
at its current budget. The output includes its actual initialized provenance
and terminality for budget-preserving events. Earlier resumptions in the
input history are allowed; no resumption occurs in the returned extension. -/
theorem PlaneNVBCappedSearchEvent.exists_fixed_budget_completed_extension
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (floor : PlaneNVBMeshV2 Ω r a) (w : PlaneNVBNode r → NNReal)
    (target : {t : NNReal // 0 < t})
    (initialBudget : {b : ℕ // 0 < b})
    (start : PlaneNVBCappedSearchState a)
    (history : Relation.ReflTransGen
      (fun before after : PlaneNVBCappedSearchState a =>
        ∃ action : PlaneNVBCappedSearchAction r,
          PlaneNVBCappedSearchEvent floor w target before action after)
      ⟨initialBudget, .ready⟩ start) :
    ∃ last : PlaneNVBCappedSearchState a,
      Relation.ReflTransGen
        (fun before after : PlaneNVBCappedSearchState a =>
          before.budget = after.budget ∧
            ∃ action : PlaneNVBCappedSearchAction r,
              PlaneNVBCappedSearchEvent floor w target before action after)
        start last ∧
      Relation.ReflTransGen
        (fun before after : PlaneNVBCappedSearchState a =>
          ∃ action : PlaneNVBCappedSearchAction r,
            PlaneNVBCappedSearchEvent floor w target before action after)
        ⟨initialBudget, .ready⟩ last ∧
      last.budget = start.budget ∧
      (last.stage = .skipped ∨
        (∃ (s : PlaneNVBCappedSearchMemory a) (mark : s.LiveLeaf),
          last.stage = .capped s mark) ∨
        (∃ s : PlaneNVBCappedSearchMemory a, last.stage = .retained s)) ∧
      (¬ ∃ (action : PlaneNVBCappedSearchAction r)
          (next : PlaneNVBCappedSearchState a),
        last.budget = next.budget ∧
          PlaneNVBCappedSearchEvent floor w target last action next) :=

by exact SpaceTimeOptimality.Optimality.Provider.planeNVBCappedSearchCompletion

end SpaceTimeOptimality.Optimality

