module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchFixedBudget
import Mathlib.Order.WellFounded

/-! Reachable minimal endpoints for the actual equal-budget event relation. -/

public section

namespace SpaceTimeOptimality.Optimality.PlaneNVBCappedSearchEvent

/-- Every finite equal-budget event chain preserves its starting budget. -/
theorem budget_eq_of_fixed_budget_chain
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    {floor : PlaneNVBMeshV2 Ω r a} {w : PlaneNVBNode r → NNReal}
    {target : {t : NNReal // 0 < t}}
    {start last : PlaneNVBCappedSearchState a}
    (chain : Relation.ReflTransGen
      (fun before after : PlaneNVBCappedSearchState a =>
        before.budget = after.budget ∧
          ∃ action : PlaneNVBCappedSearchAction r,
            PlaneNVBCappedSearchEvent floor w target before action after)
      start last) : last.budget = start.budget := by
  induction chain with
  | refl => rfl
  | tail _ edge ih => exact edge.1.symm.trans ih

/-- A finite equal-budget chain is an actual event history when its budget
annotations are forgotten. -/
theorem history_of_fixed_budget_chain
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    {floor : PlaneNVBMeshV2 Ω r a} {w : PlaneNVBNode r → NNReal}
    {target : {t : NNReal // 0 < t}}
    {start last : PlaneNVBCappedSearchState a}
    (chain : Relation.ReflTransGen
      (fun before after : PlaneNVBCappedSearchState a =>
        before.budget = after.budget ∧
          ∃ action : PlaneNVBCappedSearchAction r,
            PlaneNVBCappedSearchEvent floor w target before action after)
      start last) :
    Relation.ReflTransGen
      (fun before after : PlaneNVBCappedSearchState a =>
        ∃ action : PlaneNVBCappedSearchAction r,
          PlaneNVBCappedSearchEvent floor w target before action after)
      start last := by
  exact Relation.ReflTransGen.mono (fun _ _ h => h.2) _ _ chain

/-- Reversed well-foundedness gives one reachable endpoint with no further
actual equal-budget event, from every raw starting state. -/
theorem exists_fixed_budget_terminal_extension
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (floor : PlaneNVBMeshV2 Ω r a) (w : PlaneNVBNode r → NNReal)
    (target : {t : NNReal // 0 < t}) (start : PlaneNVBCappedSearchState a) :
    ∃ last : PlaneNVBCappedSearchState a,
      Relation.ReflTransGen
        (fun before after : PlaneNVBCappedSearchState a =>
          before.budget = after.budget ∧
            ∃ action : PlaneNVBCappedSearchAction r,
              PlaneNVBCappedSearchEvent floor w target before action after)
        start last ∧
      last.budget = start.budget ∧
      (¬ ∃ (action : PlaneNVBCappedSearchAction r)
          (next : PlaneNVBCappedSearchState a),
        last.budget = next.budget ∧
          PlaneNVBCappedSearchEvent floor w target last action next) := by
  let forward := fun before after : PlaneNVBCappedSearchState a =>
    before.budget = after.budget ∧
      ∃ action : PlaneNVBCappedSearchAction r,
        PlaneNVBCappedSearchEvent floor w target before action after
  let reachable : Set (PlaneNVBCappedSearchState a) :=
    {last | Relation.ReflTransGen forward start last}
  have nonempty : reachable.Nonempty := ⟨start, Relation.ReflTransGen.refl⟩
  obtain ⟨last, chain, minimal⟩ :=
    (fixed_budget_well_founded floor w target).has_min reachable nonempty
  refine ⟨last, chain, budget_eq_of_fixed_budget_chain chain, ?_⟩
  rintro ⟨action, next, budget, event⟩
  have edge : forward last next := ⟨budget, action, event⟩
  exact minimal next (chain.tail edge) edge

end SpaceTimeOptimality.Optimality.PlaneNVBCappedSearchEvent
