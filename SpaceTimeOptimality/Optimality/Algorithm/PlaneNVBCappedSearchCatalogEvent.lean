module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchCatalogState
public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchEvent
public import Mathlib.Data.Finset.Erase
public import Mathlib.Logic.Function.Basic

/-! Genuine local events and completion removal at one unchanged budget. -/

public section

namespace SpaceTimeOptimality.Optimality

/-- Any pending time node can take one actual local event, or be removed when
its search is completed. The label records the time node and the local action;
`none` is completion removal. Other nodes retain their entire local stage. -/
inductive PlaneNVBCappedSearchCatalogEvent {Ω : Set NVBPlane} {r : ℕ}
    {a : PlaneNVBInitialV2 Ω r} (catalog : Finset (ℝ × ℝ))
    (floor : {node : ℝ × ℝ // node ∈ catalog} → PlaneNVBMeshV2 Ω r a)
    (w : {node : ℝ × ℝ // node ∈ catalog} → PlaneNVBNode r → NNReal)
    (target : {t : NNReal // 0 < t}) (budget : {b : ℕ // 0 < b}) :
    PlaneNVBCappedSearchCatalogState a catalog →
    ({node : ℝ × ℝ // node ∈ catalog} × Option (PlaneNVBCappedSearchAction r)) →
    PlaneNVBCappedSearchCatalogState a catalog → Prop where
  | local (state : PlaneNVBCappedSearchCatalogState a catalog)
      (node : {node : ℝ × ℝ // node ∈ catalog})
      (pending : node ∈ state.pending) (action : PlaneNVBCappedSearchAction r)
      (next : PlaneNVBCappedSearchStage a)
      (event : PlaneNVBCappedSearchEvent (floor node) (w node) target
        ⟨budget, state.stages node⟩ action ⟨budget, next⟩) :
      PlaneNVBCappedSearchCatalogEvent catalog floor w target budget state
        (node, some action)
        (by classical exact ⟨state.pending, Function.update state.stages node next⟩)
  | finish (state : PlaneNVBCappedSearchCatalogState a catalog)
      (node : {node : ℝ × ℝ // node ∈ catalog})
      (pending : node ∈ state.pending)
      (completed : state.stages node = .skipped ∨
        (∃ (memory : PlaneNVBCappedSearchMemory a) (mark : memory.LiveLeaf),
          state.stages node = .capped memory mark) ∨
        (∃ memory : PlaneNVBCappedSearchMemory a,
          state.stages node = .retained memory)) :
      PlaneNVBCappedSearchCatalogEvent catalog floor w target budget state (node, none)
        (by classical exact ⟨state.pending.erase node, state.stages⟩)

end SpaceTimeOptimality.Optimality
