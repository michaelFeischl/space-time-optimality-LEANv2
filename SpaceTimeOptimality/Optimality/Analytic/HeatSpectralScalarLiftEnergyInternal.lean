module

public import SpaceTimeOptimality.Optimality.Analytic.HeatSpectralPolynomialEnergyInternal
public import Mathlib.MeasureTheory.Function.L2Space

/-! Actual integral inequalities used by the scalar temporal lift. -/
public section
open MeasureTheory Set Polynomial
namespace SpaceTimeOptimality.Optimality

private theorem integral_sub_sq_le {μ : Measure ℝ} {f g : ℝ → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ t, (f t-g t)^2 ∂μ) ≤ 2*(∫ t, (f t)^2 ∂μ)+2*(∫ t, (g t)^2 ∂μ) := by
  have hfi := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
  have hgi := (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mp hg
  have hdi := (memLp_two_iff_integrable_sq (hf.sub hg).aestronglyMeasurable).mp (hf.sub hg)
  have h := integral_mono_ae hdi ((hfi.add hgi).const_mul 2)
    (Filter.Eventually.of_forall (fun t => by
      change (f t-g t)^2≤2*((f t)^2+(g t)^2)
      nlinarith only [sq_nonneg (f t+g t)]))
  change (∫ t,(f t-g t)^2 ∂μ)≤∫ t,2*((f t)^2+(g t)^2) ∂μ at h
  rw [integral_const_mul,integral_add hfi hgi,mul_add] at h
  exact h

/-- Subtracting an actual L² discrepancy costs twice the actual polynomial
correction energy and twice the discrepancy energy. -/
theorem heatSpectralScalarLift_error_energy_internal
    {a b eig : ℝ} (hab : a<b) (heig : 0<eig) (P : ℝ[X])
    (d : ℝ → ℝ) (hd : ContinuousOn d (Icc a b))
    (g : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    eig*(∫ t in Ioo a b, (P.eval t-d t)^2) +
      eig⁻¹*(∫ t in Ioo a b, (P.derivative.eval t-g t)^2) ≤
      2*(eig*(∫ t in a..b, (P.eval t)^2)+eig⁻¹*(∫ t in a..b, (P.derivative.eval t)^2))+
      2*(eig*(∫ t in Ioo a b, (d t)^2)+eig⁻¹*‖g‖^2) := by
  have mem (f : ℝ → ℝ) (hf : ContinuousOn f (Icc a b)) :
      MemLp f 2 (volume.restrict (Ioo a b)) := by
    exact ((memLp_two_iff_integrable_sq (hf.aestronglyMeasurable measurableSet_Icc)).mpr
      (hf.pow 2).integrableOn_Icc).mono_measure
        (Measure.restrict_mono_set volume Ioo_subset_Icc_self)
  have h1 := integral_sub_sq_le (mem _ P.continuous.continuousOn) (mem _ hd)
  have h2 := integral_sub_sq_le (mem _ P.derivative.continuous.continuousOn) (Lp.memLp g)
  have hn : ‖g‖^2 = ∫ t in Ioo a b, (g t)^2 := by
    rw [← real_inner_self_eq_norm_sq g,L2.inner_def]
    simp only [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
  have h := add_le_add (mul_le_mul_of_nonneg_left h1 heig.le)
    (mul_le_mul_of_nonneg_left h2 (inv_pos.mpr heig).le)
  simp only [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo, hn]
  exact h.trans_eq (by ring)

/-- The final scalar constant follows from the actual correction estimate and
nonnegative broken energy and initial/interface penalty. -/
theorem heatSpectralScalarLift_constants_internal {C E J Q R : ℝ}
    (hC : 1≤C) (hE : 0≤E) (hJ : 0≤J)
    (hQ : Q≤64*C*E+3*J) (hR : R≤3*Q+2*E) :
    R≤200*C*(E+J) := by
  have hCE : 0≤(C-1)*E := mul_nonneg (sub_nonneg.mpr hC) hE
  have hCJ : 0≤(C-1)*J := mul_nonneg (sub_nonneg.mpr hC) hJ
  nlinarith only [hQ,hR,hCE,hCJ,hE,hJ]

end SpaceTimeOptimality.Optimality
