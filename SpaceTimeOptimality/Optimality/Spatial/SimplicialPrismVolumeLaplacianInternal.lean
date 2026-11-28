module

public import SpaceTimeOptimality.Optimality.Spatial.SimplicialFECellPolynomialLinearInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatSimplexPolynomialVolumeInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCellCoordinateLaplacian

/-! Local coordinate-polynomial Laplacian fields on actual planar and higher-dimensional
simplex cells. The identification with the analytic Laplacian is a separate theorem. -/

public section

open MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

theorem PlaneNVBMeshV2.cellCoordinateLaplacianLp_ae_internal
    {Ω : Opens NVBPlane} {r : ℕ}
    {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (p : {q : ℕ // 1 ≤ q}) (node : PlaneNVBNode r)
    (hnode : node ∈ M.val.leafNodes)
    (u : planeNVBConformingFESubmoduleInternal p M) :
    ⇑(M.cellCoordinateLaplacianLp_internal p node hnode u) =ᵐ[
      volume.restrict (a.nodeTriangle node).triangle.closedInterior]
      fun x => MvPolynomial.eval (fun i => x i)
        (heatCellCoordinateLaplacianInternal 2
          (M.cellPolynomialLinear_internal p node hnode u).val) := by
  exact heatSimplexPolynomialEvalLp_ae_internal 2
    (a.nodeTriangle node).triangle _

end SpaceTimeOptimality.Optimality
