module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetFluxJump

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetIncidenceInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetNormalInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetPolynomialTraceInternal
public import SpaceTimeOptimality.Optimality.Spatial.SimplicialFECellPolynomialLinearInternal
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10NormInstances
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! The signed physical flux jump of an actual global conforming FE function
on a full interior facet of a planar NVB mesh. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace
open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality.PlaneNVBMeshV2

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]

/-- Its arclength representative is the difference of actual normal
derivatives (each taken on its owning triangle's polynomial). -/
theorem facetFluxJump_ae_internal (p : {k : ℕ // 1≤k}) (n : Fin M.val.leafNodes.length) (i : Fin 3)
    (k : M.facetNeighborsInternal n i) (u : planeNVBConformingFESubmoduleInternal p M) :
    let t := a.nodeTriangle (M.val.leafNodes.get n)
    let N := t.facetOutwardNormalInternal i
    let q := (M.cellPolynomialLinear_internal p _ (List.get_mem M.val.leafNodes n) u).val
    let z := (M.cellPolynomialLinear_internal p _ (List.get_mem M.val.leafNodes k.val.1) u).val
    ⇑(M.facetFluxJumpInternal p n i k u)=ᵐ[(μH[1]).restrict (t.triangle.faceOpposite i).closedInterior] fun x =>
      deriv (fun s : ℝ => MvPolynomial.eval (fun j => x j+s*N j) q) 0-
      deriv (fun s : ℝ => MvPolynomial.eval (fun j => x j+s*N j) z) 0 := by
  intro t N q z
  change ⇑(planeNVBFacetPolynomialTraceInternal t i (planeNVBNormalPolynomialLinearInternal N (q-z)))=ᵐ[(μH[1]).restrict (t.triangle.faceOpposite i).closedInterior] _
  rw [planeNVBNormalPolynomialLinear_apply_internal,planeNVBNormalPolynomial_sub_internal]
  apply (planeNVBFacetPolynomialTrace_ae_internal ..).trans
  exact Filter.Eventually.of_forall fun x => by
    dsimp only
    rw [map_sub,planeNVBNormalPolynomial_deriv_internal,planeNVBNormalPolynomial_deriv_internal]

end SpaceTimeOptimality.Optimality.PlaneNVBMeshV2
