module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetIncidenceInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetNormalInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetPolynomialTraceInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCellPolynomialLinearCharacterization
public import SpaceTimeOptimality.Optimality.Spatial.SimplicialConformingFEDimensionInternal
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10NormInstances
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! The signed physical normal-flux jump of every actual planar FE value,
using the uniquely characterized polynomials of its two incident cells. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace
open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality.PlaneNVBMeshV2

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]

/-- The parent cell supplies the outward normal. The neighboring cell comes
from the mesh's finite full-facet incidence enumeration. -/
noncomputable def facetFluxJumpInternal (p : {k : ℕ // 1≤k}) (n : Fin M.val.leafNodes.length) (i : Fin 3)
    (k : M.facetNeighborsInternal n i) :
    let t := a.nodeTriangle (M.val.leafNodes.get n)
    planeNVBConformingFESubmoduleInternal p M →L[ℝ] Lp ℝ 2 ((μH[1]).restrict (t.triangle.faceOpposite i).closedInterior) := by
  intro t
  letI := planeNVBConformingFESubmodule_finiteDimensional_internal p M
  let Q := (MvPolynomial.restrictTotalDegree (Fin 2) ℝ p.val).subtype
  let A := M.cellPolynomialLinear_internal p _ (List.get_mem M.val.leafNodes n)
  let B := M.cellPolynomialLinear_internal p _ (List.get_mem M.val.leafNodes k.val.1)
  let J := ((planeNVBFacetPolynomialTraceInternal t i).comp
    (planeNVBNormalPolynomialLinearInternal (t.facetOutwardNormalInternal i))).comp (Q.comp (A-B))
  exact J.toContinuousLinearMap

end SpaceTimeOptimality.Optimality.PlaneNVBMeshV2
