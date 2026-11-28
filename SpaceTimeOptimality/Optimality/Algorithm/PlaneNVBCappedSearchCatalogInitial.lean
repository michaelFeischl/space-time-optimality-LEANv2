module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchCatalogState
public import Mathlib.Data.Fintype.Sets

/-! The first budget starts every actual catalog index in the ready stage. -/

@[expose] public section

namespace SpaceTimeOptimality.Optimality.PlaneNVBCappedSearchCatalogState

/-- Initially every candidate time node is pending, with no stored search
memory. Doubled budgets will resume existing stages through actual events. -/
noncomputable def initial {Ω : Set NVBPlane} {r : ℕ}
    (a : PlaneNVBInitialV2 Ω r) (catalog : Finset (ℝ × ℝ)) :
    PlaneNVBCappedSearchCatalogState a catalog := by
  classical
  exact ⟨Finset.univ, fun _ => .ready⟩

end SpaceTimeOptimality.Optimality.PlaneNVBCappedSearchCatalogState
