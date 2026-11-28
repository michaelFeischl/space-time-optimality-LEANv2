module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCellPolynomialLinear
import SpaceTimeOptimality.Optimality.Spatial.Providers.PlaneNVBCellPolynomialLinearCharacterization

/-! Complete characterization of physical-cell polynomial recovery. -/

@[expose] public section

open TopologicalSpace

namespace SpaceTimeOptimality.Optimality

/-- Every linear map recovers all actual cell values exactly when it is the chosen map. -/
theorem PlaneNVBMeshV2.cellPolynomialLinear_characterization :
    ∀ {Ω : Opens NVBPlane} {r : ℕ}
      {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
      (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
      (p : {q : ℕ // 1 ≤ q}) (node : PlaneNVBNode r)
      (hnode : node ∈ M.val.leafNodes)
      (L : planeNVBConformingFESubmoduleInternal p M →ₗ[ℝ]
        MvPolynomial.restrictTotalDegree (Fin 2) ℝ p.val),
      (∀ u : planeNVBConformingFESubmoduleInternal p M,
        heatCellPolynomialValueGermInternal ⟨2, Nat.zero_lt_succ 1⟩ Ω p
            (a.nodeTriangle node).triangle.closedInterior (L u) =
          heatCellSobolevValueGermInternal ⟨2, Nat.zero_lt_succ 1⟩ Ω
            (a.nodeTriangle node).triangle.closedInterior u.val) ↔
        L = M.cellPolynomialLinear_internal p node hnode :=

by exact SpaceTimeOptimality.Optimality.Provider.planeNVBCellPolynomialLinear_characterization

end SpaceTimeOptimality.Optimality

