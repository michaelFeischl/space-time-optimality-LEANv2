module

public import SpaceTimeOptimality.Optimality.Analytic.HeatCellPolynomialLinearInternal
public import SpaceTimeOptimality.Optimality.Spatial.SimplicialCellPolynomialUniquenessInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCellPolynomialLinearCharacterization

/-! The unique polynomial on a selected physical simplex depends linearly on
the finite-element function. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

theorem PlaneNVBMeshV2.cellPolynomialLinear_germ_internal
    {Ω : Opens NVBPlane} {r : ℕ}
    {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (p : {q : ℕ // 1 ≤ q}) (node : PlaneNVBNode r)
    (hnode : node ∈ M.val.leafNodes)
    (u : planeNVBConformingFESubmoduleInternal p M) :
    heatCellPolynomialValueGermInternal ⟨2, Nat.zero_lt_succ 1⟩ Ω p
        (a.nodeTriangle node).triangle.closedInterior
        (M.cellPolynomialLinear_internal p node hnode u) =
      heatCellSobolevValueGermInternal ⟨2, Nat.zero_lt_succ 1⟩ Ω
        (a.nodeTriangle node).triangle.closedInterior u.val := by
  exact ((M.cellPolynomialLinear_characterization p node hnode
    (M.cellPolynomialLinear_internal p node hnode)).2 rfl) u

end SpaceTimeOptimality.Optimality
