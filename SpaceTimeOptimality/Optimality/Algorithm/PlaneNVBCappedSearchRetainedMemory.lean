module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchCatalogState

/-! The stored memory is available to the retained-path graph exactly at a
retained catalog stage. Other stages supply no retained output. -/

@[expose] public section

namespace SpaceTimeOptimality.Optimality

/-- The actual stored retained memory, when present, at this catalog index.
This literal projection makes no choice of a successful search continuation. -/
def PlaneNVBCappedSearchCatalogState.retainedMemoryOption
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    {catalog : Finset (ℝ × ℝ)} (state : PlaneNVBCappedSearchCatalogState a catalog)
    (node : {x : ℝ × ℝ // x ∈ catalog}) : Option (PlaneNVBCappedSearchMemory a) :=
  match state.stages node with
  | .retained memory => some memory
  | _ => none

end SpaceTimeOptimality.Optimality
