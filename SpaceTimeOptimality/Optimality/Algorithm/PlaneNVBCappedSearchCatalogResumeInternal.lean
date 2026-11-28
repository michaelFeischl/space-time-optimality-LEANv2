module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchCatalogInitial
public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchInitializedGuardsInternal
public import Mathlib.Logic.Relation

/-!
Internal doubled-budget resume of a completed finite catalog worklist. The
catalog, floors, weights and target are fixed while the budget doubles. Every
index is resumed by one actual local resume event from its stored stage:
skipped to ready, capped to marked with the identical memory and pending mark,
and retained to running on the same memory. No retain test is asserted at the
new price. All indices become pending again.
-/

public section

namespace SpaceTimeOptimality.Optimality

/-- A completed catalog worklist with actual initialized local histories resumes
at the doubled budget, each index by its actual local resume event, with every
index pending and every extended history again actual. -/
theorem PlaneNVBCappedSearchCatalogState.exists_doubled_resume_internal
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (catalog : Finset (ℝ × ℝ))
    (floor : {node : ℝ × ℝ // node ∈ catalog} → PlaneNVBMeshV2 Ω r a)
    (w : {node : ℝ × ℝ // node ∈ catalog} → PlaneNVBNode r → NNReal)
    (target : {t : NNReal // 0 < t})
    (initialBudget B B' : {b : ℕ // 0 < b})
    (before : PlaneNVBCappedSearchCatalogState a catalog)
    (completed : ∀ node : {node : ℝ × ℝ // node ∈ catalog},
      before.stages node = .skipped ∨
        (∃ (memory : PlaneNVBCappedSearchMemory a) (mark : memory.LiveLeaf),
          before.stages node = .capped memory mark) ∨
        (∃ memory : PlaneNVBCappedSearchMemory a,
          before.stages node = .retained memory))
    (histories : ∀ node : {node : ℝ × ℝ // node ∈ catalog},
      Relation.ReflTransGen
        (fun old next : PlaneNVBCappedSearchState a =>
          ∃ action, PlaneNVBCappedSearchEvent (floor node) (w node) target old action next)
        ⟨initialBudget, .ready⟩ ⟨B, before.stages node⟩)
    (doubled : B'.val = 2 * B.val) :
    ∃ after : PlaneNVBCappedSearchCatalogState a catalog,
      after.pending = Finset.univ ∧
      (∀ node : {node : ℝ × ℝ // node ∈ catalog},
        PlaneNVBCappedSearchEvent (floor node) (w node) target
          ⟨B, before.stages node⟩ .resume ⟨B', after.stages node⟩) ∧
      (∀ node : {node : ℝ × ℝ // node ∈ catalog},
        Relation.ReflTransGen
          (fun old next : PlaneNVBCappedSearchState a =>
            ∃ action, PlaneNVBCappedSearchEvent (floor node) (w node) target old action next)
          ⟨initialBudget, .ready⟩ ⟨B', after.stages node⟩) := by
  classical
  obtain ⟨next, step⟩ : ∃ next : {node : ℝ × ℝ // node ∈ catalog} →
      PlaneNVBCappedSearchStage a,
      ∀ node : {node : ℝ × ℝ // node ∈ catalog},
        PlaneNVBCappedSearchEvent (floor node) (w node) target
            ⟨B, before.stages node⟩ .resume ⟨B', next node⟩ ∧
          Relation.ReflTransGen
            (fun old next : PlaneNVBCappedSearchState a =>
              ∃ action, PlaneNVBCappedSearchEvent (floor node) (w node) target
                old action next)
            ⟨initialBudget, .ready⟩ ⟨B', next node⟩ := by
    refine ⟨fun node =>
      match before.stages node with
      | .skipped => .ready
      | .capped memory mark => .marked memory mark
      | .retained memory => .running memory
      | stage => stage, fun node => ?_⟩
    have history := histories node
    dsimp only
    rcases completed node with skipped | ⟨memory, mark, capped⟩ | ⟨memory, retained⟩
    · rw [skipped] at history ⊢
      exact PlaneNVBCappedSearchEvent.resume_skipped_of_initialized_history
        initialBudget B B' history doubled
    · rw [capped] at history ⊢
      exact PlaneNVBCappedSearchEvent.resume_capped_of_initialized_history
        initialBudget B B' memory mark history doubled
    · rw [retained] at history ⊢
      exact PlaneNVBCappedSearchEvent.resume_retained_of_initialized_history
        initialBudget B B' memory history doubled
  exact ⟨⟨Finset.univ, next⟩, rfl, fun node => (step node).1,
    fun node => (step node).2⟩

end SpaceTimeOptimality.Optimality
