module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBConformingFESubmodule
import SpaceTimeOptimality.Optimality.Spatial.Providers.PlaneNVBCellPolynomialLinearExistsUnique

/-! Unique physical-cell polynomial recovery on the actual planar FE space. -/

public section

open TopologicalSpace

namespace SpaceTimeOptimality.Optimality

/-- On each actual planar NVB leaf, one real-linear recovery operator assigns
all conforming FE functions their unique degree-bounded physical polynomial. -/
theorem PlaneNVBMeshV2.cellPolynomialLinear_existsUnique :
    ∀ {Ω : Opens NVBPlane} {r : ℕ}
      {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
      (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
      (p : {q : ℕ // 1 ≤ q})
      (node : PlaneNVBNode r) (hnode : node ∈ M.val.leafNodes),
      ∃! L : (planeNVBConformingFESubmoduleInternal p M) →ₗ[ℝ]
          MvPolynomial.restrictTotalDegree (Fin 2) ℝ p.val,
        ∀ u : planeNVBConformingFESubmoduleInternal p M,
          heatCellPolynomialValueGermInternal ⟨2, Nat.zero_lt_succ 1⟩ Ω p
              (a.nodeTriangle node).triangle.closedInterior (L u) =
            heatCellSobolevValueGermInternal ⟨2, Nat.zero_lt_succ 1⟩ Ω
              (a.nodeTriangle node).triangle.closedInterior u.val :=

by exact SpaceTimeOptimality.Optimality.Provider.planeNVBCellPolynomialLinear_existsUnique

end SpaceTimeOptimality.Optimality

