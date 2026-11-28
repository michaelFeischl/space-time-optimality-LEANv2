module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBConformingFESubmodule
import SpaceTimeOptimality.Optimality.Analytic.HeatCellPolynomialLinearInternal
import SpaceTimeOptimality.Optimality.Spatial.SimplicialCellPolynomialUniquenessInternal

/-! Existence and uniqueness of linear physical-cell polynomial recovery
on the actual planar conforming finite-element space. -/

public section

open TopologicalSpace

namespace SpaceTimeOptimality.Optimality.Provider

/-- One linear map recovers the unique physical polynomial of every FE value
on the selected actual planar leaf. -/
theorem planeNVBCellPolynomialLinear_existsUnique :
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
              (a.nodeTriangle node).triangle.closedInterior u.val := by
  intro Ω r a M p node hnode
  have hS : ∀ u : planeNVBConformingFESubmoduleInternal p M,
      heatCellSobolevValueGermInternal ⟨2, Nat.zero_lt_succ 1⟩ Ω
          (a.nodeTriangle node).triangle.closedInterior u.val ∈
        LinearMap.range (heatCellPolynomialValueGermInternal ⟨2, Nat.zero_lt_succ 1⟩ Ω p
          (a.nodeTriangle node).triangle.closedInterior) := by
    intro u
    have hu : u.val ∈ planeNVBConformingFESpace p M := by
      rw [← planeNVBConformingFESubmodule_coe_internal p M]
      exact u.property
    obtain ⟨q, hq, _⟩ := M.cellPolynomialWitness_existsUnique_internal p u.val hu node hnode
    exact ⟨q, hq⟩
  have hT := M.cellPolynomialValueGerm_injective_internal p node hnode
  let L := heatCellPolynomialLinearOfRangeInternal ⟨2, Nat.zero_lt_succ 1⟩ Ω p
    (a.nodeTriangle node).triangle.closedInterior
    (planeNVBConformingFESubmoduleInternal p M) hS hT
  have hL (u : planeNVBConformingFESubmoduleInternal p M) :
      heatCellPolynomialValueGermInternal ⟨2, Nat.zero_lt_succ 1⟩ Ω p
          (a.nodeTriangle node).triangle.closedInterior (L u) =
        heatCellSobolevValueGermInternal ⟨2, Nat.zero_lt_succ 1⟩ Ω
          (a.nodeTriangle node).triangle.closedInterior u.val :=
    heatCellPolynomialLinearOfRange_germ_internal ⟨2, Nat.zero_lt_succ 1⟩ Ω p
      (a.nodeTriangle node).triangle.closedInterior
      (planeNVBConformingFESubmoduleInternal p M) hS hT u
  refine ⟨L, hL, ?_⟩
  intro L' hL'
  apply LinearMap.ext
  intro u
  exact hT ((hL' u).trans (hL u).symm)

end SpaceTimeOptimality.Optimality.Provider
