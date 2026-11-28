module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchCatalogFixedBudget
public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchCatalogInvariantsInternal
public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchCatalogContinuationInternal
public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchCatalogResumeInternal
public import Mathlib.Logic.Relation

/-!
Internal completion of a finite catalog worklist after a genuine doubled-budget
resumption. These are conditional compositions of already-produced histories:
they assert finite processing at one fixed budget only, and no acceptance,
retained comparison path, or bound on the number of budget doublings.
-/

public section

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBCappedSearchCatalogEvent

/-- Any actual finite prefix after an all-pending catalog start has a terminal
extension at the same budget. At that common endpoint nothing is pending, every
stored stage is completed, and each coordinate has an actual equal-budget local
history from its stage at the all-pending start. No readiness, completedness,
affordability or initialization of the starting stages is assumed. -/
theorem exists_completed_extension_of_all_pending_internal
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (catalog : Finset (ℝ × ℝ))
    (floor : {node : ℝ × ℝ // node ∈ catalog} → PlaneNVBMeshV2 Ω r a)
    (w : {node : ℝ × ℝ // node ∈ catalog} → PlaneNVBNode r → NNReal)
    (target : {t : NNReal // 0 < t}) (budget : {b : ℕ // 0 < b})
    (resumed start : PlaneNVBCappedSearchCatalogState a catalog)
    (pending : resumed.pending = Finset.univ)
    (history : Relation.ReflTransGen
      (fun before after : PlaneNVBCappedSearchCatalogState a catalog =>
        ∃ label : {node : ℝ × ℝ // node ∈ catalog} ×
            Option (PlaneNVBCappedSearchAction r),
          PlaneNVBCappedSearchCatalogEvent catalog floor w target budget
            before label after)
      resumed start) :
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
        resumed last ∧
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
          ⟨budget, resumed.stages node⟩ ⟨budget, last.stages node⟩) ∧
      (¬ ∃ (label : {node : ℝ × ℝ // node ∈ catalog} ×
            Option (PlaneNVBCappedSearchAction r))
          (next : PlaneNVBCappedSearchCatalogState a catalog),
        PlaneNVBCappedSearchCatalogEvent catalog floor w target budget
          last label next) := by
  obtain ⟨last, reach, minimal⟩ :=
    (fixed_budget_well_founded catalog floor w target budget).has_min
      {state | Relation.ReflTransGen
        (fun before after : PlaneNVBCappedSearchCatalogState a catalog =>
          ∃ label : {node : ℝ × ℝ // node ∈ catalog} ×
              Option (PlaneNVBCappedSearchAction r),
            PlaneNVBCappedSearchCatalogEvent catalog floor w target budget
              before label after)
        start state}
      ⟨start, Relation.ReflTransGen.refl⟩
  have terminal : ¬ ∃ (label : {node : ℝ × ℝ // node ∈ catalog} ×
        Option (PlaneNVBCappedSearchAction r))
      (next : PlaneNVBCappedSearchCatalogState a catalog),
      PlaneNVBCappedSearchCatalogEvent catalog floor w target budget
        last label next := by
    rintro ⟨label, next, event⟩
    exact minimal next (Relation.ReflTransGen.tail reach ⟨label, event⟩) ⟨label, event⟩
  have full := history.trans reach
  have empty := (terminal_iff_pending_empty_internal catalog floor w target budget
    last).mp terminal
  refine ⟨last, reach, full, empty, fun node => ⟨?_, ?_⟩, terminal⟩
  · exact removed_stage_completed_of_all_pending_internal catalog floor w target budget
      resumed last pending full node (by simp [empty])
  · exact projected_local_history_from_start_internal catalog floor w target budget
      resumed last full node

/-- From an actual completed catalog state with actual initialized local
histories, the genuine doubled-budget resume followed by actual catalog events
at the doubled budget reaches a common terminal endpoint at which every stage
is completed and has an actual initialized local history. This is a
conditional composition of produced histories; it asserts no acceptance, no
retained path, and no finite bound on the number of budgets. -/
theorem exists_doubled_completed_catalog_internal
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
    ∃ resumed last : PlaneNVBCappedSearchCatalogState a catalog,
      resumed.pending = Finset.univ ∧
      (∀ node : {node : ℝ × ℝ // node ∈ catalog},
        PlaneNVBCappedSearchEvent (floor node) (w node) target
          ⟨B, before.stages node⟩ .resume ⟨B', resumed.stages node⟩) ∧
      Relation.ReflTransGen
        (fun old next : PlaneNVBCappedSearchCatalogState a catalog =>
          ∃ label : {node : ℝ × ℝ // node ∈ catalog} ×
              Option (PlaneNVBCappedSearchAction r),
            PlaneNVBCappedSearchCatalogEvent catalog floor w target B'
              old label next)
        resumed last ∧
      last.pending = ∅ ∧
      (∀ node : {node : ℝ × ℝ // node ∈ catalog},
        (last.stages node = .skipped ∨
          (∃ (memory : PlaneNVBCappedSearchMemory a) (mark : memory.LiveLeaf),
            last.stages node = .capped memory mark) ∨
          (∃ memory : PlaneNVBCappedSearchMemory a,
            last.stages node = .retained memory)) ∧
        Relation.ReflTransGen
          (fun old next : PlaneNVBCappedSearchState a =>
            ∃ action,
              PlaneNVBCappedSearchEvent (floor node) (w node) target old action next)
          ⟨initialBudget, .ready⟩ ⟨B', last.stages node⟩) ∧
      (¬ ∃ (label : {node : ℝ × ℝ // node ∈ catalog} ×
            Option (PlaneNVBCappedSearchAction r))
          (next : PlaneNVBCappedSearchCatalogState a catalog),
        PlaneNVBCappedSearchCatalogEvent catalog floor w target B'
          last label next) := by
  obtain ⟨resumed, allPending, resumes, initialized⟩ :=
    PlaneNVBCappedSearchCatalogState.exists_doubled_resume_internal catalog floor w
      target initialBudget B B' before completed histories doubled
  obtain ⟨last, -, full, empty, perNode, terminal⟩ :=
    exists_completed_extension_of_all_pending_internal catalog floor w target B'
      resumed resumed allPending Relation.ReflTransGen.refl
  refine ⟨resumed, last, allPending, resumes, full, empty, fun node => ⟨(perNode node).1, ?_⟩,
    terminal⟩
  refine (initialized node).trans (Relation.ReflTransGen.mono ?_ _ _ (perNode node).2)
  intro _ _ edge
  exact edge.2

end PlaneNVBCappedSearchCatalogEvent
end SpaceTimeOptimality.Optimality
