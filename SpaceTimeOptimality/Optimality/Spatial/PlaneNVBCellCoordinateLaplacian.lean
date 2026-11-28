module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCellPolynomialLinearCharacterization
public import SpaceTimeOptimality.Optimality.Analytic.HeatCellCoordinateLaplacian
public import SpaceTimeOptimality.Optimality.Analytic.HeatSimplexPolynomialEvalLp

/-! The physical-cell Laplacian of an actual planar finite-element value,
computed from its uniquely characterized physical polynomial representative. -/

@[expose] public section

open MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

noncomputable def PlaneNVBMeshV2.cellCoordinateLaplacianLp_internal
    {Ω : Opens NVBPlane} {r : ℕ}
    {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (p : {q : ℕ // 1 ≤ q}) (node : PlaneNVBNode r)
    (hnode : node ∈ M.val.leafNodes) :
    planeNVBConformingFESubmoduleInternal p M →ₗ[ℝ]
      Lp ℝ 2 (volume.restrict (a.nodeTriangle node).triangle.closedInterior) :=
  (heatSimplexPolynomialEvalLpInternal 2 (a.nodeTriangle node).triangle).comp
    ((heatCellCoordinateLaplacianInternal 2).comp
      ((Submodule.subtype (MvPolynomial.restrictTotalDegree (Fin 2) ℝ p.val)).comp
        (M.cellPolynomialLinear_internal p node hnode)))

end SpaceTimeOptimality.Optimality
