module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchCatalogEvent
public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchCatalogInitial
import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchCatalogFixedBudget
import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchCatalogInvariantsInternal
import Mathlib.Order.WellFounded

/-! One completed catalog extension of every actual initialized finite prefix. -/

public section

namespace SpaceTimeOptimality.Optimality.Provider

/-- Preserve the supplied initialized history at one common reachable terminal. -/
theorem planeNVBCappedSearchCatalogCompletion
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    {catalog : Finset (ℝ × ℝ)}
    {floor : {node : ℝ × ℝ // node ∈ catalog} → PlaneNVBMeshV2 Ω r a}
    {w : {node : ℝ × ℝ // node ∈ catalog} → PlaneNVBNode r → NNReal}
    {target : {t : NNReal // 0 < t}} {budget : {b : ℕ // 0 < b}}
    {start : PlaneNVBCappedSearchCatalogState a catalog}
    (history : Relation.ReflTransGen
        (fun before after : PlaneNVBCappedSearchCatalogState a catalog =>
          ∃ label : {node : ℝ × ℝ // node ∈ catalog} ×
              Option (PlaneNVBCappedSearchAction r),
            PlaneNVBCappedSearchCatalogEvent catalog floor w target budget
              before label after)
        (PlaneNVBCappedSearchCatalogState.initial a catalog) start := by assumption) :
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
by
  let forward := fun before after : PlaneNVBCappedSearchCatalogState a catalog =>
    ∃ label : {node : ℝ × ℝ // node ∈ catalog} ×
        Option (PlaneNVBCappedSearchAction r),
      PlaneNVBCappedSearchCatalogEvent catalog floor w target budget before label after
  let reachable : Set (PlaneNVBCappedSearchCatalogState a catalog) :=
    {last | Relation.ReflTransGen forward start last}
  have nonempty : reachable.Nonempty := ⟨start, Relation.ReflTransGen.refl⟩
  obtain ⟨last, extension, minimal⟩ :=
    (PlaneNVBCappedSearchCatalogEvent.fixed_budget_well_founded
      catalog floor w target budget).has_min reachable nonempty
  have terminal : ¬ ∃ (label : {node : ℝ × ℝ // node ∈ catalog} ×
      Option (PlaneNVBCappedSearchAction r))
      (next : PlaneNVBCappedSearchCatalogState a catalog),
      PlaneNVBCappedSearchCatalogEvent catalog floor w target budget last label next := by
    rintro ⟨label, next, event⟩
    have edge : forward last next := ⟨label, event⟩
    exact minimal next (extension.tail edge) edge
  have initialized : Relation.ReflTransGen forward
      (PlaneNVBCappedSearchCatalogState.initial a catalog) last :=
    history.trans extension
  have empty : last.pending = ∅ :=
    (PlaneNVBCappedSearchCatalogEvent.terminal_iff_pending_empty_internal
      catalog floor w target budget last).mp terminal
  refine ⟨last, extension, initialized, empty, ?_, terminal⟩
  intro node
  constructor
  · exact PlaneNVBCappedSearchCatalogEvent.removed_stage_completed_internal
      catalog floor w target budget last initialized node (by
        rw [empty]
        exact Finset.notMem_empty node)
  · exact PlaneNVBCappedSearchCatalogEvent.projected_local_history_internal
      catalog floor w target budget last initialized node

end SpaceTimeOptimality.Optimality.Provider
