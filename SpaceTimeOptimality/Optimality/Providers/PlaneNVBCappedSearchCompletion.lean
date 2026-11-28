module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchEvent
import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchProgressInternal
import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchReachabilityInternal

/-! Actual completed continuations of every initialized capped-search prefix. -/

public section

namespace SpaceTimeOptimality.Optimality.Provider

/-- Choose one reachable terminal and preserve the supplied initialized history. -/
theorem planeNVBCappedSearchCompletion
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    {floor : PlaneNVBMeshV2 Ω r a} {w : PlaneNVBNode r → NNReal}
    {target : {t : NNReal // 0 < t}}
    {initialBudget : {b : ℕ // 0 < b}}
    {start : PlaneNVBCappedSearchState a}
    (history : Relation.ReflTransGen
      (fun before after : PlaneNVBCappedSearchState a =>
        ∃ action : PlaneNVBCappedSearchAction r,
          PlaneNVBCappedSearchEvent floor w target before action after)
      ⟨initialBudget, .ready⟩ start := by assumption) :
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
by
  obtain ⟨last, extension, budget, terminal⟩ :=
    PlaneNVBCappedSearchEvent.exists_fixed_budget_terminal_extension floor w target start
  exact ⟨last, extension,
    history.trans (PlaneNVBCappedSearchEvent.history_of_fixed_budget_chain extension),
    budget, (PlaneNVBCappedSearchEvent.fixed_budget_terminal_iff floor w target last).mp terminal,
    terminal⟩

end SpaceTimeOptimality.Optimality.Provider
