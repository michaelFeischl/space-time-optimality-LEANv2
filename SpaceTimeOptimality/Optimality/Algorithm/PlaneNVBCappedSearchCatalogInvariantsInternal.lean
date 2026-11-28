module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchCatalogEvent
public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchCatalogInitial
public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchProgressInternal
public import Mathlib.Logic.Relation

/-!
Internal fixed-budget invariants for finite catalog processing. These concern
actual catalog events and the literal first-budget ready initialization.
-/

public section

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBCappedSearchCatalogEvent

variable {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}

/-- A raw catalog worklist is terminal exactly when no index is pending. -/
theorem terminal_iff_pending_empty_internal
    (catalog : Finset (ℝ × ℝ))
    (floor : {node : ℝ × ℝ // node ∈ catalog} → PlaneNVBMeshV2 Ω r a)
    (w : {node : ℝ × ℝ // node ∈ catalog} → PlaneNVBNode r → NNReal)
    (target : {t : NNReal // 0 < t}) (budget : {b : ℕ // 0 < b})
    (state : PlaneNVBCappedSearchCatalogState a catalog) :
    (¬ ∃ (label : {node : ℝ × ℝ // node ∈ catalog} ×
          Option (PlaneNVBCappedSearchAction r))
        (next : PlaneNVBCappedSearchCatalogState a catalog),
      PlaneNVBCappedSearchCatalogEvent catalog floor w target budget
        state label next) ↔ state.pending = ∅ := by
  classical
  constructor
  · intro terminal
    by_contra notEmpty
    obtain ⟨node, pending⟩ := Finset.nonempty_iff_ne_empty.mpr notEmpty
    let localState : PlaneNVBCappedSearchState a := ⟨budget, state.stages node⟩
    by_cases completed : state.stages node = .skipped ∨
        (∃ (memory : PlaneNVBCappedSearchMemory a) (mark : memory.LiveLeaf),
          state.stages node = .capped memory mark) ∨
        (∃ memory : PlaneNVBCappedSearchMemory a,
          state.stages node = .retained memory)
    · exact terminal ⟨(node, none), _,
        PlaneNVBCappedSearchCatalogEvent.finish state node pending completed⟩
    · have existsLocal : ∃ (action : PlaneNVBCappedSearchAction r)
          (next : PlaneNVBCappedSearchState a),
          localState.budget = next.budget ∧
            PlaneNVBCappedSearchEvent (floor node) (w node) target
              localState action next := by
        by_contra noLocal
        exact completed ((PlaneNVBCappedSearchEvent.fixed_budget_terminal_iff
          (floor node) (w node) target localState).mp noLocal)
      obtain ⟨action, ⟨nextBudget, nextStage⟩, same, event⟩ := existsLocal
      change budget = nextBudget at same
      cases same
      exact terminal ⟨(node, some action), _,
        PlaneNVBCappedSearchCatalogEvent.local state node pending action nextStage event⟩
  · intro empty ⟨label, next, event⟩
    cases event with
    | «local» node pending action next event => simp [empty] at pending
    | finish node pending completed => simp [empty] at pending

/-- Every removed coordinate of an initialized catalog history keeps a
completed local stage. This is a history invariant, not raw state data. -/
theorem removed_stage_completed_internal
    (catalog : Finset (ℝ × ℝ))
    (floor : {node : ℝ × ℝ // node ∈ catalog} → PlaneNVBMeshV2 Ω r a)
    (w : {node : ℝ × ℝ // node ∈ catalog} → PlaneNVBNode r → NNReal)
    (target : {t : NNReal // 0 < t}) (budget : {b : ℕ // 0 < b})
    (state : PlaneNVBCappedSearchCatalogState a catalog)
    (history : Relation.ReflTransGen
      (fun before after : PlaneNVBCappedSearchCatalogState a catalog =>
        ∃ label : {node : ℝ × ℝ // node ∈ catalog} ×
            Option (PlaneNVBCappedSearchAction r),
          PlaneNVBCappedSearchCatalogEvent catalog floor w target budget
            before label after)
      (PlaneNVBCappedSearchCatalogState.initial a catalog) state) :
    ∀ node : {node : ℝ × ℝ // node ∈ catalog},
      node ∉ state.pending →
        state.stages node = .skipped ∨
          (∃ (memory : PlaneNVBCappedSearchMemory a) (mark : memory.LiveLeaf),
            state.stages node = .capped memory mark) ∨
          (∃ memory : PlaneNVBCappedSearchMemory a,
            state.stages node = .retained memory) := by
  classical
  induction history with
  | refl =>
      intro node absent
      have present : node ∈ (PlaneNVBCappedSearchCatalogState.initial a catalog).pending := by
        simp [PlaneNVBCappedSearchCatalogState.initial]
      exact (absent present).elim
  | tail history step ih =>
      obtain ⟨label, event⟩ := step
      cases event with
      | «local» changed pending action next localEvent =>
          intro node absent
          have distinct : node ≠ changed := by
            intro same
            subst changed
            exact absent pending
          have completed := ih node (by exact absent)
          simpa [Function.update_of_ne distinct] using completed
      | finish changed pending completed =>
          intro node absent
          by_cases same : node = changed
          · subst changed
            simpa using completed
          · exact ih node (by
              intro present
              exact absent (Finset.mem_erase.mpr ⟨same, present⟩))

/-- Projection of an actual initialized catalog history is an actual local
history at this unchanged budget, for every stored coordinate. -/
theorem projected_local_history_internal
    (catalog : Finset (ℝ × ℝ))
    (floor : {node : ℝ × ℝ // node ∈ catalog} → PlaneNVBMeshV2 Ω r a)
    (w : {node : ℝ × ℝ // node ∈ catalog} → PlaneNVBNode r → NNReal)
    (target : {t : NNReal // 0 < t}) (budget : {b : ℕ // 0 < b})
    (state : PlaneNVBCappedSearchCatalogState a catalog)
    (history : Relation.ReflTransGen
      (fun before after : PlaneNVBCappedSearchCatalogState a catalog =>
        ∃ label : {node : ℝ × ℝ // node ∈ catalog} ×
            Option (PlaneNVBCappedSearchAction r),
          PlaneNVBCappedSearchCatalogEvent catalog floor w target budget
            before label after)
      (PlaneNVBCappedSearchCatalogState.initial a catalog) state)
    (node : {node : ℝ × ℝ // node ∈ catalog}) :
    Relation.ReflTransGen
      (fun before after : PlaneNVBCappedSearchState a =>
        before.budget = after.budget ∧
          ∃ action : PlaneNVBCappedSearchAction r,
            PlaneNVBCappedSearchEvent (floor node) (w node) target
              before action after)
      ⟨budget, .ready⟩ ⟨budget, state.stages node⟩ := by
  classical
  induction history with
  | refl =>
      simpa [PlaneNVBCappedSearchCatalogState.initial] using
        (Relation.ReflTransGen.refl : Relation.ReflTransGen
          (fun before after : PlaneNVBCappedSearchState a =>
            before.budget = after.budget ∧
              ∃ action : PlaneNVBCappedSearchAction r,
                PlaneNVBCappedSearchEvent (floor node) (w node) target
                  before action after)
          ⟨budget, .ready⟩ ⟨budget, .ready⟩)
  | tail history step ih =>
      obtain ⟨label, event⟩ := step
      cases event with
      | «local» changed pending action next localEvent =>
          by_cases same : node = changed
          · subst changed
            apply Relation.ReflTransGen.tail ih
            refine ⟨rfl, action, ?_⟩
            simpa [Function.update_self] using localEvent
          · simpa [Function.update_of_ne same] using ih
      | finish changed pending completed =>
          simpa using ih

end PlaneNVBCappedSearchCatalogEvent
end SpaceTimeOptimality.Optimality
