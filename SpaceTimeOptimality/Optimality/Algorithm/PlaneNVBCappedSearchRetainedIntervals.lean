module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchCatalogState

/-! The physical endpoints of the catalog nodes whose actual stored stage is
retained. This is the literal vertex set of the retained-interval path graph. -/

@[expose] public section

namespace SpaceTimeOptimality.Optimality

/-- The physical endpoints of exactly those catalog indices whose stored stage
is `.retained memory` for some memory. It does not certify that the search has
finished, and keeps every retained node without selecting among ties. -/
noncomputable def PlaneNVBCappedSearchCatalogState.retainedIntervalsInternal
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r} {catalog : Finset (ℝ × ℝ)}
    (state : PlaneNVBCappedSearchCatalogState a catalog) : Finset (ℝ × ℝ) :=
  open Classical in
  (catalog.attach.filter fun node =>
      ∃ memory : PlaneNVBCappedSearchMemory a, state.stages node = .retained memory).map
    (Function.Embedding.subtype _)

end SpaceTimeOptimality.Optimality
