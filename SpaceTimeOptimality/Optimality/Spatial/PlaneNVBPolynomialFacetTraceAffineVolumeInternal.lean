module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBPolynomialFacetTraceAffineSimplexInternal
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.FDeriv.Add

/-! Exact two-dimensional volume integral covariance under a physical
invertible affine coordinate change. -/

@[expose] public section

open Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The image integral under an invertible planar affine map has exactly
the constant Jacobian supplied by the continuous linear equivalence. -/
theorem planeNVB_affineVolumeIntegral_internal
    (e : NVBPlane ≃L[ℝ] NVBPlane) (v : NVBPlane)
    (K : Set NVBPlane) (hK : MeasurableSet K) (g : NVBPlane → ℝ) :
    (∫ y in (fun x => v+e x) '' K,g y) =
      |e.toContinuousLinearMap.det| * ∫ x in K,g (v+e x) := by
  let F : NVBPlane → NVBPlane := fun x => v+e x
  have hderiv : ∀ x∈K, HasFDerivWithinAt F e.toContinuousLinearMap K x := by
    intro x hx
    exact ((e.toContinuousLinearMap.hasFDerivAt).const_add v).hasFDerivWithinAt
  have hinj : InjOn F K := by
    intro x hx y hy h
    exact e.injective (add_left_cancel h)
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume hK hderiv hinj g
  simpa only [F,smul_eq_mul,integral_const_mul] using h

/-- The reference-to-physical vertex affine equivalence has constant
Jacobian equal to the ratio of the physical triangle areas. The same
identity applies to arbitrary integrands on the physical triangle. -/
theorem TwoDimNVBTriangle.vertexAffine_cellIntegral_internal
    (s t : TwoDimNVBTriangle) (g : NVBPlane → ℝ) :
    let F := s.vertexAffineEquivInternal t
    (∫ y in t.triangle.closedInterior,g y) =
      |F.linear.toContinuousLinearEquiv.toContinuousLinearMap.det| *
        ∫ x in s.triangle.closedInterior,g (F x) := by
  intro F
  let L := F.linear.toContinuousLinearEquiv
  have hF (x : NVBPlane) : F x=F 0+L x := by
    have hh : F x = F.linear x + F 0 := by
      simpa using F.map_vadd (0:NVBPlane) x
    simpa only [L, LinearEquiv.coe_toContinuousLinearEquiv',
      Function.comp_apply, add_comm] using hh
  have h := planeNVB_affineVolumeIntegral_internal L (F 0)
    s.triangle.closedInterior s.triangle.isClosed_closedInterior.measurableSet g
  simp_rw [←hF] at h
  rw [s.vertexAffineEquiv_image_cell_internal t] at h
  exact h

end SpaceTimeOptimality.Optimality
