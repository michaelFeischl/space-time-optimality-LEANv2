module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBTriangleSmoothGreen
public import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul

/-! Comparison of each cell mean with its physical edge means. -/

public section

open Set MeasureTheory Metric

namespace SpaceTimeOptimality.Optimality

/-- Difference of a volume mean and any one edge mean, estimated using
only the physical volume gradient on that triangle. -/
theorem TwoDimNVBTriangle.smooth_cell_edge_mean_sq (B : TwoDimNVBTriangle) (i : Fin 3)
    (f : NVBPlane → ℝ) (cf : ContDiff ℝ 1 f) :
    let K := B.triangle.closedInterior
    let F := (B.triangle.faceOpposite i).closedInterior
    4 * volume.real K * ((⨍ x in F, f x ∂μH[1]) - ⨍ x in K, f x)^2 ≤
      (diam K)^2 * ∫ x in K, ‖fderiv ℝ f x‖^2 := by
  intro K F
  let A := volume.real K
  let ν := (μH[1]).restrict F
  let l := ν.real univ
  let h := B.triangle.height i
  let P := B.triangle.points i
  let v (x : NVBPlane) := fderiv ℝ f x (x-P)
  let d := diam K
  have hA : 0<A := B.area_pos_internal
  have hl : 0<l := ENNReal.toReal_pos (B.facet_measure_internal i).2.2.1.ne' (B.facet_measure_internal i).2.2.2.ne
  have mass : 2*A=h*l := by
    have e := B.smooth_radial_green i (fun _ => (1:ℝ)) contDiff_const
    simpa [A,l,h,ν,K,F,integral_const,measureReal_restrict_apply_univ,mul_comm] using e
  have cv : Continuous v := (cf.continuous_fderiv (by simp)).clm_apply (continuous_id.sub continuous_const)
  have eq : (∫ x in K,v x) = h*(∫ x,f x ∂ν)-2*(∫ x in K,f x) := by
    have e := B.smooth_radial_green i f cf
    have hF : IntegrableOn (fun x => 2*f x) K volume := (cf.continuous.continuousOn.integrableOn_compact B.triangle.isCompact_closedInterior).const_mul 2
    have hv : IntegrableOn v K volume := cv.continuousOn.integrableOn_compact B.triangle.isCompact_closedInterior
    change (∫ x in K,2*f x+v x)=h*∫ x,f x ∂ν at e
    rw [integral_add hF hv,integral_const_mul] at e
    exact eq_sub_of_add_eq' e
  have mean : (⨍ x in K,v x) = 2*((⨍ x in F,f x ∂μH[1])-(⨍ x in K,f x)) := by
    have side : (μH[1] : Measure NVBPlane).real F=l := (measureReal_restrict_apply_univ F).symm
    simp only [setAverage_eq,smul_eq_mul,side,eq]
    change A⁻¹*(h*(∫ x,f x ∂ν)-2*(∫ x in K,f x)) = 2*(l⁻¹*(∫ x,f x ∂ν)-A⁻¹*(∫ x in K,f x))
    field_simp [hA.ne',hl.ne']
    nlinarith only [congrArg (fun a : ℝ => a*(∫ x,f x ∂ν)) mass]
  have hb (x) (hx : x∈K) : v x^2≤d^2*‖fderiv ℝ f x‖^2 := by
    have dist := dist_le_diam_of_mem B.triangle.isCompact_closedInterior.isBounded hx (B.triangle.point_mem_closedInterior i)
    have ev := ((fderiv ℝ f x).le_opNorm (x-P)).trans (mul_le_mul_of_nonneg_left dist (norm_nonneg _))
    rw [mul_comm] at ev
    rw [←sq_abs,←mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ev 2
  have iV : IntegrableOn (fun x => v x^2) K volume := (cv.pow 2).continuousOn.integrableOn_compact B.triangle.isCompact_closedInterior
  have iG : IntegrableOn (fun x => d^2*‖fderiv ℝ f x‖^2) K volume :=
    (((cf.continuous_fderiv (by simp)).norm.pow 2).continuousOn.integrableOn_compact B.triangle.isCompact_closedInterior).const_mul _
  have hi := setIntegral_mono_on iV iG B.triangle.isClosed_closedInterior.measurableSet hb
  rw [integral_const_mul] at hi
  have jensen := (show Even (2:ℕ) by decide).convexOn_pow.map_set_average_le
    (μ:=volume) (t:=K) (f:=v) (continuousOn_pow 2) isClosed_univ
    (ENNReal.toReal_pos_iff.mp hA).1.ne' (ENNReal.toReal_pos_iff.mp hA).2.ne
    (ae_of_all _ fun _ => mem_univ _) (cv.continuousOn.integrableOn_compact B.triangle.isCompact_closedInterior)
    ((cv.pow 2).continuousOn.integrableOn_compact B.triangle.isCompact_closedInterior)
  have j : (⨍ x in K,v x)^2 ≤ A⁻¹*(∫ x in K,v x^2) := by
    simpa only [setAverage_eq,smul_eq_mul] using jensen
  rw [mean] at j
  have bound := mul_le_mul_of_nonneg_left j hA.le
  rw [←mul_assoc,mul_inv_cancel₀ hA.ne',one_mul] at bound
  refine le_of_eq_of_le ?_ (bound.trans hi)
  change 4*A*_=A*(2*_)^2
  ring

end SpaceTimeOptimality.Optimality
