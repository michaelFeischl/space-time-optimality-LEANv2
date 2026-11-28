module

public import SpaceTimeOptimality.Optimality.Analytic.HeatLoadProjectionOscillationPrimitiveInternal
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! Physical-slab Bochner L² bounds for the primitive of a load defect. -/

@[expose] public section

open MeasureTheory Set
open scoped Interval

namespace SpaceTimeOptimality.Optimality

theorem heatLoadSlab_norm_sq_integral_internal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : ℝ) (r : Lp E 2 (volume.restrict (Ioo a b))) :
    (∫ t : ℝ, ‖r t‖ ^ 2 ∂(volume.restrict (Ioo a b))) = ‖r‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq r, L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun t =>
    (real_inner_self_eq_norm_sq (r t)).symm)

/-- Cauchy–Schwarz on the actual restricted open slab with the constant-one
function. This is the scalar ingredient for the Bochner Volterra bound. -/
theorem heatLoadSlab_integral_norm_sq_le_internal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : ℝ) (hab : a < b)
    (r : Lp E 2 (volume.restrict (Ioo a b))) :
    (∫ t : ℝ, ‖r t‖ ∂(volume.restrict (Ioo a b))) ^ 2 ≤
      (b - a) * ‖r‖ ^ 2 := by
  let μ : Measure ℝ := volume.restrict (Ioo a b)
  haveI : IsFiniteMeasure μ := by infer_instance
  have hOne : MemLp (fun _ : ℝ => (1 : ℝ)) (ENNReal.ofReal (2 : ℝ)) μ :=
    memLp_const 1
  have hr : MemLp (fun t : ℝ => ‖r t‖) (ENNReal.ofReal (2 : ℝ)) μ := by
    convert (Lp.memLp r).norm using 1 <;> norm_num
  have hCS := integral_mul_norm_le_Lp_mul_Lq (μ := μ)
    (f := fun _ : ℝ => (1 : ℝ)) (g := fun t : ℝ => ‖r t‖)
    Real.HolderConjugate.two_two hOne hr
  have hwidth : (∫ _t : ℝ, (1 : ℝ) ^ (2 : ℝ) ∂μ) = b - a := by
    simp [μ, Real.volume_Ioo, hab.le, measureReal_def]
  have henergy : (∫ t : ℝ, ‖r t‖ ^ (2 : ℝ) ∂μ) = ‖r‖ ^ 2 := by
    simpa only [μ, Real.rpow_two]
      using heatLoadSlab_norm_sq_integral_internal a b r
  have hnonneg : 0 ≤ ∫ t : ℝ, ‖r t‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
  have hwidthnonneg : 0 ≤ b - a := sub_nonneg.mpr hab.le
  have hnormnonneg : 0 ≤ ‖r‖ ^ 2 := sq_nonneg _
  simp only [Real.norm_eq_abs, abs_one, abs_of_nonneg (norm_nonneg _),
    one_mul] at hCS
  rw [hwidth, henergy, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hCS
  have hsq := (sq_le_sq₀ hnonneg
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr hCS
  simpa only [mul_pow, Real.sq_sqrt hwidthnonneg,
    Real.sq_sqrt hnormnonneg] using hsq

end SpaceTimeOptimality.Optimality
