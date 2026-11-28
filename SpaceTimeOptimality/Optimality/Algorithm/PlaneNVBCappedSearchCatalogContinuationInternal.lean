module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchCatalogEvent
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Logic.Relation

/-!
Internal invariants of catalog processing from an arbitrary raw start, as used
after a doubled budget resumes the stored searches. Such a start need not have
ready stages, so the first-budget invariants do not apply to it directly.
-/

public section

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBCappedSearchCatalogEvent

/-- Projection of an actual catalog history from any start is an actual local
history at this unchanged budget, for every stored coordinate. -/
theorem projected_local_history_from_start_internal
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (catalog : Finset (ℝ × ℝ))
    (floor : {node : ℝ × ℝ // node ∈ catalog} → PlaneNVBMeshV2 Ω r a)
    (w : {node : ℝ × ℝ // node ∈ catalog} → PlaneNVBNode r → NNReal)
    (target : {t : NNReal // 0 < t}) (budget : {b : ℕ // 0 < b})
    (start state : PlaneNVBCappedSearchCatalogState a catalog)
    (history : Relation.ReflTransGen
      (fun before after : PlaneNVBCappedSearchCatalogState a catalog =>
        ∃ label : {node : ℝ × ℝ // node ∈ catalog} ×
            Option (PlaneNVBCappedSearchAction r),
          PlaneNVBCappedSearchCatalogEvent catalog floor w target budget
            before label after)
      start state)
    (node : {node : ℝ × ℝ // node ∈ catalog}) :
    Relation.ReflTransGen
      (fun before after : PlaneNVBCappedSearchState a =>
        before.budget = after.budget ∧
          ∃ action : PlaneNVBCappedSearchAction r,
            PlaneNVBCappedSearchEvent (floor node) (w node) target
              before action after)
      ⟨budget, start.stages node⟩ ⟨budget, state.stages node⟩ := by
  classical
  induction history with
  | refl => exact Relation.ReflTransGen.refl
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

/-- If every index is pending at the start, every index removed along an actual
catalog history keeps a completed local stage. Only finishing removes indices. -/
theorem removed_stage_completed_of_all_pending_internal
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (catalog : Finset (ℝ × ℝ))
    (floor : {node : ℝ × ℝ // node ∈ catalog} → PlaneNVBMeshV2 Ω r a)
    (w : {node : ℝ × ℝ // node ∈ catalog} → PlaneNVBNode r → NNReal)
    (target : {t : NNReal // 0 < t}) (budget : {b : ℕ // 0 < b})
    (start state : PlaneNVBCappedSearchCatalogState a catalog)
    (pending : start.pending = Finset.univ)
    (history : Relation.ReflTransGen
      (fun before after : PlaneNVBCappedSearchCatalogState a catalog =>
        ∃ label : {node : ℝ × ℝ // node ∈ catalog} ×
            Option (PlaneNVBCappedSearchAction r),
          PlaneNVBCappedSearchCatalogEvent catalog floor w target budget
            before label after)
      start state) :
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
      exact (absent (pending ▸ Finset.mem_univ node)).elim
  | tail history step ih =>
      obtain ⟨label, event⟩ := step
      cases event with
      | «local» changed present action next localEvent =>
          intro node absent
          have distinct : node ≠ changed := by
            intro same
            subst changed
            exact absent present
          have completed := ih node (by exact absent)
          simpa [Function.update_of_ne distinct] using completed
      | finish changed present completed =>
          intro node absent
          by_cases same : node = changed
          · subst changed
            simpa using completed
          · exact ih node (by
              intro stillPresent
              exact absent (Finset.mem_erase.mpr ⟨same, stillPresent⟩))

end PlaneNVBCappedSearchCatalogEvent
end SpaceTimeOptimality.Optimality
