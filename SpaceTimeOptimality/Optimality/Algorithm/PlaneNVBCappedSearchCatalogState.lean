module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchStage
public import Mathlib.Data.Finset.Basic

/-! Literal memory for processing a finite catalog of physical time nodes. -/

@[expose] public section

namespace SpaceTimeOptimality.Optimality

/-- Pending candidate time nodes and the stored local stage at every catalog
index. Removed nodes keep their stage for the retained-path and resume steps. -/
structure PlaneNVBCappedSearchCatalogState {Ω : Set NVBPlane} {r : ℕ}
    (a : PlaneNVBInitialV2 Ω r) (catalog : Finset (ℝ × ℝ)) where
  pending : Finset {node : ℝ × ℝ // node ∈ catalog}
  stages : {node : ℝ × ℝ // node ∈ catalog} → PlaneNVBCappedSearchStage a

end SpaceTimeOptimality.Optimality
