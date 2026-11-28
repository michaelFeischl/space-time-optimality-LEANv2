module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchCatalogContinuationInternal
public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchRetentionInternal

/-!
Simultaneous retention of a selected part of one completed catalog. The start
may be a genuine resumed state: its actual initialized local histories are
extended by projection of the supplied catalog history. This conditional
composition proves no physical affordability estimate or budget acceptance.
-/

public section

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBCappedSearchCatalogEvent

/-- At one common completed catalog endpoint, every selected node with a
strictly affordable patch comparator is retained. The supplied history starts
with all indices pending, and the initialized local histories belong to its
actual starting stages. No comparator or retention is required for unselected
nodes, and every legal worklist order and local maximizing tie is covered. -/
theorem retained_on_subset_of_completed_history_of_strict_comparator_affordability_internal
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (catalog : Finset (ℝ × ℝ))
    (floor : {node : ℝ × ℝ // node ∈ catalog} → PlaneNVBMeshV2 Ω r a)
    (w : {node : ℝ × ℝ // node ∈ catalog} → PlaneNVBNode r → NNReal)
    (target : {t : NNReal // 0 < t})
    (initialBudget budget : {b : ℕ // 0 < b})
    (start state : PlaneNVBCappedSearchCatalogState a catalog)
    (pending : start.pending = Finset.univ)
    (histories : ∀ node : {node : ℝ × ℝ // node ∈ catalog},
      Relation.ReflTransGen
        (fun before after : PlaneNVBCappedSearchState a =>
          ∃ action, PlaneNVBCappedSearchEvent (floor node) (w node) target
            before action after)
        ⟨initialBudget, .ready⟩ ⟨budget, start.stages node⟩)
    (history : Relation.ReflTransGen
      (fun before after : PlaneNVBCappedSearchCatalogState a catalog =>
        ∃ label : {node : ℝ × ℝ // node ∈ catalog} ×
            Option (PlaneNVBCappedSearchAction r),
          PlaneNVBCappedSearchCatalogEvent catalog floor w target budget
            before label after)
      start state)
    (empty : state.pending = ∅)
    (selected : Finset {node : ℝ × ℝ // node ∈ catalog})
    (subadditive : ∀ node, node ∈ selected → ∀ z : PlaneNVBNode r,
      w node (z.child false) + w node (z.child true) ≤ w node z)
    (length : ∀ node, node ∈ selected → ℕ)
    (comparator : ∀ node (member : node ∈ selected),
      Fin (length node member + 1) → PlaneNVBMeshV2 Ω r a)
    (comparatorStart : ∀ node (member : node ∈ selected),
      comparator node member 0 = floor node)
    (steps : ∀ node (member : node ∈ selected) (i : Fin (length node member)),
      PlaneNVBMeshV2.FixedPatchStep
        (comparator node member i.castSucc) (comparator node member i.succ))
    (affordable : ∀ node (member : node ∈ selected),
      (∑ i : Fin (comparator node member (Fin.last (length node member))).val.leafNodes.length,
        w node ((comparator node member (Fin.last (length node member))).val.leafNodes.get i)) +
        (⟨budget, state.stages node⟩ : PlaneNVBCappedSearchState a).price target *
          ((floor node).val.cells.toFinset.card + length node member : ℕ) <
        (⟨budget, state.stages node⟩ : PlaneNVBCappedSearchState a).price target *
          (budget.val : NNReal)) :
    ∀ node, node ∈ selected →
      ∃ memory : PlaneNVBCappedSearchMemory a, state.stages node = .retained memory := by
  intro node member
  have projection := projected_local_history_from_start_internal
    catalog floor w target budget start state history node
  have initialized : Relation.ReflTransGen
      (fun before after : PlaneNVBCappedSearchState a =>
        ∃ action, PlaneNVBCappedSearchEvent (floor node) (w node) target
          before action after)
      ⟨initialBudget, .ready⟩ ⟨budget, state.stages node⟩ := by
    refine (histories node).trans (Relation.ReflTransGen.mono ?_ _ _ projection)
    intro _ _ event
    exact event.2
  have completed := removed_stage_completed_of_all_pending_internal
    catalog floor w target budget start state pending history node
      (by
        rw [empty]
        exact Finset.notMem_empty node)
  exact PlaneNVBCappedSearchEvent.retained_of_terminal_of_strict_comparator_affordability
    (subadditive node member) initialBudget ⟨budget, state.stages node⟩ initialized
    (length node member) (comparator node member) (comparatorStart node member)
    (steps node member) (affordable node member)
    ((PlaneNVBCappedSearchEvent.fixed_budget_terminal_iff
      (floor node) (w node) target ⟨budget, state.stages node⟩).mpr completed)

end PlaneNVBCappedSearchCatalogEvent
end SpaceTimeOptimality.Optimality
