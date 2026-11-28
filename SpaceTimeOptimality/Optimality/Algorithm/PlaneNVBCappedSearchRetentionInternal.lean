module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchAffordabilityInternal
public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchCompletionV2
public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchProgressInternal

/-! Strict comparator affordability forces retention at the current budget. -/

public section

namespace SpaceTimeOptimality.Optimality.PlaneNVBCappedSearchEvent

variable {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
variable {floor : PlaneNVBMeshV2 Ω r a} {w : PlaneNVBNode r → NNReal}
    {target : {t : NNReal // 0 < t}}

/-- Every initialized terminal endpoint is retained when an independent
comparator is strictly affordable. This includes every permitted tie choice. -/
theorem retained_of_terminal_of_strict_comparator_affordability
    (subadditive : ∀ z : PlaneNVBNode r,
      w (z.child false) + w (z.child true) ≤ w z)
    (initialBudget : {b : ℕ // 0 < b}) (last : PlaneNVBCappedSearchState a)
    (history : Relation.ReflTransGen
      (fun before after : PlaneNVBCappedSearchState a =>
        ∃ action, PlaneNVBCappedSearchEvent floor w target before action after)
      ⟨initialBudget, .ready⟩ last)
    (length : ℕ) (comparator : Fin (length + 1) → PlaneNVBMeshV2 Ω r a)
    (start : comparator 0 = floor)
    (steps : ∀ i : Fin length,
      PlaneNVBMeshV2.FixedPatchStep (comparator i.castSucc) (comparator i.succ))
    (affordable :
      (∑ i : Fin (comparator (Fin.last length)).val.leafNodes.length,
        w ((comparator (Fin.last length)).val.leafNodes.get i)) +
        last.price target * ((floor.val.cells.toFinset.card + length : ℕ) : NNReal) <
          last.price target * (last.budget.val : NNReal))
    (terminal : ¬ ∃ (action : PlaneNVBCappedSearchAction r)
      (next : PlaneNVBCappedSearchState a),
      last.budget = next.budget ∧
        PlaneNVBCappedSearchEvent floor w target last action next) :
    ∃ s : PlaneNVBCappedSearchMemory a, last.stage = .retained s := by
  rcases (fixed_budget_terminal_iff floor w target last).mp terminal with
    skipped | capped | retained
  · exact (not_skipped_of_strict_comparator_affordability
      initialBudget last history length comparator affordable skipped).elim
  · exact (not_capped_of_strict_comparator_affordability subadditive
      initialBudget last history length comparator start steps affordable capped).elim
  · exact retained

/-- An affordable initialized prefix admits a retained extension at exactly its
current budget. The same output retains the full initialized provenance. -/
theorem exists_retained_extension_of_strict_comparator_affordability
    (subadditive : ∀ z : PlaneNVBNode r,
      w (z.child false) + w (z.child true) ≤ w z)
    (initialBudget : {b : ℕ // 0 < b}) (start : PlaneNVBCappedSearchState a)
    (history : Relation.ReflTransGen
      (fun before after : PlaneNVBCappedSearchState a =>
        ∃ action, PlaneNVBCappedSearchEvent floor w target before action after)
      ⟨initialBudget, .ready⟩ start)
    (length : ℕ) (comparator : Fin (length + 1) → PlaneNVBMeshV2 Ω r a)
    (comparatorStart : comparator 0 = floor)
    (steps : ∀ i : Fin length,
      PlaneNVBMeshV2.FixedPatchStep (comparator i.castSucc) (comparator i.succ))
    (affordable :
      (∑ i : Fin (comparator (Fin.last length)).val.leafNodes.length,
        w ((comparator (Fin.last length)).val.leafNodes.get i)) +
        start.price target * ((floor.val.cells.toFinset.card + length : ℕ) : NNReal) <
          start.price target * (start.budget.val : NNReal)) :
    ∃ (last : PlaneNVBCappedSearchState a) (s : PlaneNVBCappedSearchMemory a),
      Relation.ReflTransGen
        (fun before after : PlaneNVBCappedSearchState a =>
          before.budget = after.budget ∧
            ∃ action, PlaneNVBCappedSearchEvent floor w target before action after)
        start last ∧
      Relation.ReflTransGen
        (fun before after : PlaneNVBCappedSearchState a =>
          ∃ action, PlaneNVBCappedSearchEvent floor w target before action after)
        ⟨initialBudget, .ready⟩ last ∧
      last.budget = start.budget ∧ last.stage = .retained s ∧
      (¬ ∃ (action : PlaneNVBCappedSearchAction r)
        (next : PlaneNVBCappedSearchState a),
        last.budget = next.budget ∧
          PlaneNVBCappedSearchEvent floor w target last action next) := by
  obtain ⟨last, chain, initialized, budget, _, terminal⟩ :=
    exists_fixed_budget_completed_extension floor w target initialBudget start history
  have price : last.price target = start.price target := by
    simp only [PlaneNVBCappedSearchState.price, budget]
  have affordableLast :
      (∑ i : Fin (comparator (Fin.last length)).val.leafNodes.length,
        w ((comparator (Fin.last length)).val.leafNodes.get i)) +
        last.price target * ((floor.val.cells.toFinset.card + length : ℕ) : NNReal) <
          last.price target * (last.budget.val : NNReal) := by
    rw [price, budget]
    exact affordable
  obtain ⟨s, retained⟩ := retained_of_terminal_of_strict_comparator_affordability
    subadditive initialBudget last initialized length comparator comparatorStart steps
    affordableLast terminal
  exact ⟨last, s, chain, initialized, budget, retained, terminal⟩

end SpaceTimeOptimality.Optimality.PlaneNVBCappedSearchEvent
