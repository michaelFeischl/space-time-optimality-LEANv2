module

public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeMomentInterfaceComparisonInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPhysicalTimePolynomialInverseInternal
public import SpaceTimeOptimality.Optimality.Analytic.HasSlabLoadDerivative
import SpaceTimeOptimality.Optimality.Analytic.HeatLoadProjectionOscillationVolterraInternal

/-! H¹-seminorm stability of the actual physical time L² moment, uniformly
in the interval and the complete real Hilbert coefficient space. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem exists_constant_difference_sq_le
    (a b : ℝ) (hab : a < b)
    (u : Lp E 2 (volume.restrict (Ioc a b)))
    (g : Lp E 2 (volume.restrict (Ioo a b)))
    (hu : HasSlabLoadDerivativeInternal (u : ℝ → E) a b g) :
    ∃ c : E, ‖u - heatPolynomialModule_evalLp_Ioc_internal a b hab
        (PolynomialModule.single ℝ 0 c)‖ ^ 2 ≤ (b - a) ^ 2 * ‖g‖ ^ 2 := by
  obtain ⟨F, _, hF, hinc⟩ := hu
  let Q := PolynomialModule.single ℝ 0 (F a)
  let z := u - heatPolynomialModule_evalLp_Ioc_internal a b hab Q
  have hdom : volume.restrict (Ioo a b) ≤ volume.restrict (Ioc a b) :=
    Measure.restrict_mono_set volume Ioo_subset_Ioc_self
  have hzmem := (Lp.memLp z).mono_measure hdom
  let zOpen := hzmem.toLp z
  have hz : (zOpen : ℝ → E) =ᵐ[volume.restrict (Ioo a b)]
      fun t => ∫ s in a..t, (g s : E) := by
    filter_upwards [hzmem.coeFn_toLp,
      (Lp.coeFn_sub u (heatPolynomialModule_evalLp_Ioc_internal a b hab Q)).filter_mono
        (ae_mono hdom),
      (heatPolynomialModule_eval_memLp_Ioc_internal Q a b hab).coeFn_toLp.filter_mono
        (ae_mono hdom), hF,
      ae_restrict_mem₀ measurableSet_Ioo.nullMeasurableSet] with t ht hz hq hf hmem
    calc
      zOpen t = z t := ht
      _ = u t - heatPolynomialModule_evalLp_Ioc_internal a b hab Q t := hz
      _ = F t - F a := by
        have hq' : heatPolynomialModule_evalLp_Ioc_internal a b hab Q t =
            PolynomialModule.eval t Q := hq
        rw [← hf, hq']
        simp only [Q, PolynomialModule.eval_single, pow_zero, one_smul]
      _ = ∫ s in a..t, (g s : E) :=
        hinc a ⟨le_rfl, hab.le⟩ t ⟨hmem.1.le, hmem.2.le⟩
  have hnorm : ‖zOpen‖ = ‖z‖ := by
    change ‖hzmem.toLp z‖ = ‖z‖
    rw [Lp.norm_toLp]
    rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := a) (b := b))]
    exact (Lp.norm_def z).symm
  have hbound := heatLoadSlab_primitive_L2_sq_le_internal a b hab zOpen g hz
  rw [hnorm] at hbound
  exact ⟨F a, hbound⟩

/-- The true degree-k time moment is bounded in the H¹ seminorm by a
constant depending only on k, on every positive physical interval and for
arbitrary complete real Hilbert fibers. Degree zero is included. -/
theorem heatTimeMomentOn_derivative_L2_sq_le_internal
    (a b : ℝ) (hab : a < b) (k : ℕ)
    (u : Lp E 2 (volume.restrict (Ioc a b)))
    (P : PolynomialModule ℝ E)
    (hP : IsHeatTimeMomentOnInternal a b hab k u P)
    (g : Lp E 2 (volume.restrict (Ioo a b)))
    (hu : HasSlabLoadDerivativeInternal (u : ℝ → E) a b g) :
    ‖heatPolynomialModule_evalLp_Ioc_internal a b hab
        (heatPolynomialModuleDerivativeInternal P)‖ ^ 2 ≤
      heatTemporalInverseSquaredConstantInternal k * ‖g‖ ^ 2 := by
  obtain ⟨c, hc⟩ := exists_constant_difference_sq_le a b hab u g hu
  let Q := PolynomialModule.single ℝ 0 c
  have hQ (m : ℕ) (hm : k < m) : Q.coeff m = 0 := by
    have hm0 : 0 ≠ m := by omega
    exact Finsupp.single_eq_of_ne' hm0
  have hdiff (m : ℕ) (hm : k < m) : (P - Q).coeff m = 0 := by
    change P.coeff m - Q.coeff m = 0
    rw [hP.1 m hm, hQ m hm, sub_self]
  have hder (t : ℝ) :
      PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (P - Q)) =
        PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal P) := by
    have hleft := heatPolynomialModule_hasDerivAt_eval_internal (P - Q) t
    have hright := (heatPolynomialModule_hasDerivAt_eval_internal P t).sub_const c
    simp only [map_sub, Q, PolynomialModule.eval_single, pow_zero, one_smul] at hleft
    exact hleft.unique hright
  have hderLp : heatPolynomialModule_evalLp_Ioc_internal a b hab
      (heatPolynomialModuleDerivativeInternal (P - Q)) =
      heatPolynomialModule_evalLp_Ioc_internal a b hab
        (heatPolynomialModuleDerivativeInternal P) := by
    apply Lp.ext
    filter_upwards [(heatPolynomialModule_eval_memLp_Ioc_internal
        (heatPolynomialModuleDerivativeInternal (P - Q)) a b hab).coeFn_toLp,
      (heatPolynomialModule_eval_memLp_Ioc_internal
        (heatPolynomialModuleDerivativeInternal P) a b hab).coeFn_toLp] with t ht hs
    exact ht.trans ((hder t).trans hs.symm)
  have hinverse := heatPolynomialModule_derivative_L2_inverse_internal a b hab k (P - Q) hdiff
  rw [hderLp] at hinverse
  have hprojection := heatTimeMomentOn_polynomialDifference_le_internal hP Q hQ
  have hpositive := (heatTemporalInverseSquaredConstantInternal_pos k).le
  have hbound := hinverse.trans (mul_le_mul_of_nonneg_left (hprojection.trans hc) hpositive)
  apply le_of_mul_le_mul_left ?_ (sq_pos_of_pos (sub_pos.mpr hab))
  calc
    (b - a) ^ 2 * ‖heatPolynomialModule_evalLp_Ioc_internal a b hab
        (heatPolynomialModuleDerivativeInternal P)‖ ^ 2 ≤
        heatTemporalInverseSquaredConstantInternal k * ((b - a) ^ 2 * ‖g‖ ^ 2) := hbound
    _ = (b - a) ^ 2 * (heatTemporalInverseSquaredConstantInternal k * ‖g‖ ^ 2) := by ring

end SpaceTimeOptimality.Optimality
