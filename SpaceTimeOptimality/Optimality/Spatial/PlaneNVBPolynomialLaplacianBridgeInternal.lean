module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetDirectionalDerivativeInternal
public import SpaceTimeOptimality.Optimality.Spatial.SimplicialPrismVolumeLaplacianInternal

/-! The coordinate second derivatives of a physical planar polynomial. -/

public section

open MvPolynomial MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

theorem planeNVBPolynomial_secondDirectionalDeriv_internal
    (N x : NVBPlane) (q : MvPolynomial (Fin 2) ℝ) :
    deriv (fun s : ℝ => deriv
      (fun t : ℝ => MvPolynomial.eval (fun i => x i + t * N i) q) s) 0 =
      MvPolynomial.eval (fun i => x i)
        (planeNVBNormalPolynomialInternal N (planeNVBNormalPolynomialInternal N q)) := by
  have hfun : (fun s : ℝ => deriv
      (fun t : ℝ => MvPolynomial.eval (fun i => x i + t * N i) q) s) =
      fun s => MvPolynomial.eval (fun i => x i + s * N i)
        (planeNVBNormalPolynomialInternal N q) := by
    funext s
    exact (planeNVBNormalPolynomial_hasDerivAt_internal N x q s).deriv
  rw [hfun]
  exact planeNVBNormalPolynomial_deriv_internal N x (planeNVBNormalPolynomialInternal N q)

private theorem planeNVBNormalPolynomial_basis_internal (i : Fin 2)
    (q : MvPolynomial (Fin 2) ℝ) :
    planeNVBNormalPolynomialInternal (EuclideanSpace.single i 1) q =
      MvPolynomial.pderiv i q := by
  classical
  simp [planeNVBNormalPolynomialInternal, EuclideanSpace.single]

theorem planeNVBPolynomial_coordinateLaplacian_eq_secondDerivs_internal
    (x : NVBPlane) (q : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial.eval (fun i => x i) (heatCellCoordinateLaplacianInternal 2 q) =
      ∑ i : Fin 2, deriv (fun s : ℝ => deriv
        (fun t : ℝ => MvPolynomial.eval
          (fun j => x j + t * (EuclideanSpace.single i (1 : ℝ) : NVBPlane) j) q) s) 0 := by
  classical
  change MvPolynomial.eval (fun i => x i)
    (∑ i : Fin 2, MvPolynomial.pderiv i (MvPolynomial.pderiv i q)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [planeNVBPolynomial_secondDirectionalDeriv_internal]
  simp only [planeNVBNormalPolynomial_basis_internal]

/-- On an actual selected planar FE triangle, the local L² Laplacian field
agrees almost everywhere with the sum of ordinary physical second
coordinate derivatives of its unique polynomial representative. -/
theorem PlaneNVBMeshV2.cellCoordinateLaplacianLp_physical_ae_internal
    {Ω : Opens NVBPlane} {r : ℕ}
    {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (p : {q : ℕ // 1 ≤ q}) (node : PlaneNVBNode r)
    (hnode : node ∈ M.val.leafNodes)
    (u : planeNVBConformingFESubmoduleInternal p M) :
    ⇑(M.cellCoordinateLaplacianLp_internal p node hnode u) =ᵐ[
      volume.restrict (a.nodeTriangle node).triangle.closedInterior]
      fun x => ∑ i : Fin 2, deriv (fun s : ℝ => deriv
        (fun t : ℝ => MvPolynomial.eval
          (fun j => x j + t * (EuclideanSpace.single i (1 : ℝ) : NVBPlane) j)
          (M.cellPolynomialLinear_internal p node hnode u).val) s) 0 := by
  filter_upwards [M.cellCoordinateLaplacianLp_ae_internal p node hnode u] with x hx
  exact hx.trans (planeNVBPolynomial_coordinateLaplacian_eq_secondDerivs_internal x _)

end SpaceTimeOptimality.Optimality
