module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCellPolynomialLinear

/-! Complete all-operator characterization from the unique recovery theorem. -/

public section

open TopologicalSpace

namespace SpaceTimeOptimality.Optimality.Provider

theorem planeNVBCellPolynomialLinear_characterization :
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
by
  intro Ω r a M p node hnode L
  constructor
  · exact (M.cellPolynomialLinear_existsUnique p node hnode).choose_spec.2 L
  · rintro rfl
    exact (M.cellPolynomialLinear_existsUnique p node hnode).choose_spec.1

end SpaceTimeOptimality.Optimality.Provider
