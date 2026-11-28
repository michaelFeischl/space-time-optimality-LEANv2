module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBPolynomialFacetTraceFixedInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCellL2RestrictionInternal

/-! Nodal functionals obtained by taking the physical cell polynomial L² projection
before evaluating at a point. The argument of each functional is an L² class. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

/-- Evaluation on the finite-dimensional physical polynomial subspace. -/
noncomputable def TwoDimNVBTriangle.evalPolynomialRange
    (B : TwoDimNVBTriangle) (p : ℕ) (z : NVBPlane) :
    (B.searchPolynomialMapInternal p).range →L[ℝ] ℝ :=
  let e := LinearEquiv.ofInjective _ (B.searchPolynomialMap_injective_internal p)
  let eval : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ := (MvPolynomial.aeval (fun j => z j)).toLinearMap
  (eval.comp ((MvPolynomial.restrictTotalDegree (Fin 2) ℝ p).subtype.comp e.symm.toLinearMap)).toContinuousLinearMap

/-- Evaluation of the cell L² polynomial projector at a specified physical point. -/
noncomputable def TwoDimNVBTriangle.projectedNodalValue
    (B : TwoDimNVBTriangle) (p : ℕ) (z : NVBPlane) :
    Lp ℝ 2 (volume.restrict B.triangle.closedInterior) →L[ℝ] ℝ :=
  (B.evalPolynomialRange p z).comp (B.searchPolynomialMapInternal p).range.orthogonalProjectionOnto

/-- This nodal functional reproduces point values of cell polynomials of degree at most `p`. -/
theorem TwoDimNVBTriangle.projectedNodalValue_polynomial
    (B : TwoDimNVBTriangle) (p : ℕ) (z : NVBPlane)
    (q : MvPolynomial.restrictTotalDegree (Fin 2) ℝ p) :
    B.projectedNodalValue p z (B.searchPolynomialMapInternal p q) =
      MvPolynomial.eval (fun j => z j) q.val := by
  let e := LinearEquiv.ofInjective _ (B.searchPolynomialMap_injective_internal p)
  change B.evalPolynomialRange p z ((B.searchPolynomialMapInternal p).range.orthogonalProjectionOnto (e q).val) = _
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  simp [TwoDimNVBTriangle.evalPolynomialRange,e,MvPolynomial.aeval_eq_eval]

/-- Nodal value for a chosen incident mesh cell, defined continuously on the global L² space. -/
noncomputable def PlaneNVBMeshV2.cellProjectedNodalValue
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (t : PlaneNVBNode r) (ht : t ∈ M.val.leafNodes)
    (p : ℕ) (z : NVBPlane) : SpatialL2 ⟨2,by decide⟩ Ω →L[ℝ] ℝ :=
  ((a.nodeTriangle t).projectedNodalValue p z).comp (M.cellL2RestrictionInternal t ht)

/-- When the global L² class is represented by a polynomial on the chosen cell,
the nodal functional yields that polynomial's value at the given point. -/
theorem PlaneNVBMeshV2.cellProjectedNodalValue_eq_of_ae
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (t : PlaneNVBNode r) (ht : t ∈ M.val.leafNodes)
    (p : ℕ) (z : NVBPlane) (f : SpatialL2 ⟨2,by decide⟩ Ω)
    (q : MvPolynomial.restrictTotalDegree (Fin 2) ℝ p)
    (hq : (fun x => (show Lp ℝ 2 (volume.restrict (Ω : Set NVBPlane)) from f) x)
      =ᵐ[volume.restrict (a.nodeTriangle t).triangle.closedInterior]
        fun x => MvPolynomial.eval (fun j => x j) q.val) :
    M.cellProjectedNodalValue t ht p z f = MvPolynomial.eval (fun j => z j) q.val := by
  have he : M.cellL2RestrictionInternal t ht f = (a.nodeTriangle t).searchPolynomialMapInternal p q := by
    apply Lp.ext
    exact (M.cellL2Restriction_ae_internal t ht f).trans (hq.trans ((a.nodeTriangle t).searchPolynomialMap_ae_internal p q).symm)
  change (a.nodeTriangle t).projectedNodalValue p z (M.cellL2RestrictionInternal t ht f) = _
  rw [he,TwoDimNVBTriangle.projectedNodalValue_polynomial]

end SpaceTimeOptimality.Optimality
