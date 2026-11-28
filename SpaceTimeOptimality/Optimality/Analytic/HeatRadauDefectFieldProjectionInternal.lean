module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauLegendreHilbertCoefficientInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatHilbertSlabPolynomialProjectionInternal
import SpaceTimeOptimality.Optimality.Analytic.OneDimDirichletLocalizationRadauDefectInternal

/-! A polynomial's Radau defect compared with the projection residual of an
arbitrary field on the same physical slab. -/
public section
open MeasureTheory Set
namespace SpaceTimeOptimality.Optimality

private theorem norm_eq_of_ae_measure_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ ν : Measure ℝ} (h : μ = ν) (x : Lp E 2 μ) (y : Lp E 2 ν)
    (hxy : (x : ℝ → E) =ᵐ[μ] y) : ‖x‖ = ‖y‖ := by
  subst ν
  exact congrArg norm (Lp.ext hxy)

/-- The degree-(k−1) projection of the field can be subtracted before applying
the polynomial Radau bound. Its error and the trial-to-field distance thus pay
for the Radau correction, uniformly over all physical slabs. -/
theorem TimePartition.radauDefect_le_field_projection_residual_internal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {T : {t : ℝ // 0 < t}} (I : TimePartition T) (i : Fin I.slabCount) (j : ℕ)
    (W : PolynomialModule ℝ E) (hW : ∀ m, j+2 < m → W.coeff m = 0)
    (u : Lp E 2 (volume.restrict (Ioo (I.cut i.castSucc) (I.cut i.succ)))) :
    let w := (heatTemporalPolynomial_eval_memLp_internal W (I.cut i.castSucc) (I.cut i.succ)).toLp
      (fun t => PolynomialModule.eval t W)
    let low := heatHilbertSlabPolynomialProjection_internal (j+1) _ _
      (I.cut_strictMono i.castSucc_lt_succ) u
    ‖I.radauPolynomialDefectLpInternal i j W‖ ≤
      Real.sqrt (4*(j+2 : ℝ)/(2*(j+2 : ℝ)-1)) * (‖w-u‖ + ‖u-low‖) := by
  intro w low
  let a := I.cut i.castSucc
  let b := I.cut i.succ
  have hab : a < b := I.cut_strictMono i.castSucc_lt_succ
  obtain ⟨c,hc⟩ := (heatHilbertSlabPolynomialClosedSubmodule_internal (E := E) (j+1) a b hab).starProjection_apply_mem u
  let Q := heatTemporalPolynomial_ofCoeffs (j+1) c
  have hQ (m : ℕ) (hm : j+1 < m) : Q.coeff m = 0 := by
    simp only [Q,heatTemporalPolynomial_ofCoeffs_coeff,dite_eq_right (show ¬m<j+1+1 by omega)]
  have hsub (m : ℕ) (hm : j+2 < m) : (W-Q).coeff m = 0 := by
    change W.coeff m - Q.coeff m = 0
    rw [hW _ hm,hQ _ (by omega),sub_zero]
  have htop : W.coeff (j+2) = (W-Q).coeff (j+2) := by
    change _ = W.coeff (j+2) - Q.coeff (j+2)
    rw [hQ _ (by omega),sub_zero]
  rw [I.radauDefect_eq_of_topCoeff_internal i j W (W-Q) hW hsub htop]
  apply (I.radauPolynomialDefectLpInternal_norm_le_sharp i j (W-Q) hsub).trans
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  have hlow : low = heatHilbertSlabPolynomialEvalLp_internal (j+1) a b c := hc.symm
  have hμ : volume.restrict (I.slab i) = volume.restrict (Ioo a b) :=
    restrict_Ioo_eq_restrict_Ioc.symm
  have hnorm : ‖heatPolynomialModule_evalLp_Ioc_internal a b hab (W-Q)‖ = ‖w-low‖ := by
    apply norm_eq_of_ae_measure_eq hμ
    have hv := (heatPolynomialModule_eval_memLp_Ioc_internal (W-Q) a b hab).coeFn_toLp
    have hc' := (heatTemporalPolynomial_eval_memLp_internal Q a b).coeFn_toLp
    have hw' := (heatTemporalPolynomial_eval_memLp_internal W a b).coeFn_toLp
    have move := ae_mono hμ.le
    filter_upwards [hv,(Lp.coeFn_sub w low).filter_mono move,hc'.filter_mono move,
      hw'.filter_mono move] with t hv' hs hq hw
    change heatPolynomialModule_evalLp_Ioc_internal a b hab (W-Q) t = PolynomialModule.eval t (W-Q) at hv'
    change heatHilbertSlabPolynomialEvalLp_internal (j+1) a b c t = PolynomialModule.eval t Q at hq
    change w t = PolynomialModule.eval t W at hw
    change (w-low) t = w t - low t at hs
    have hh : low t = PolynomialModule.eval t Q :=
      (congrArg (fun z : Lp E 2 (volume.restrict (Ioo a b)) => z t) hlow).trans hq
    exact hv'.trans ((map_sub (PolynomialModule.eval t) W Q).trans
      ((congrArg₂ (·-·) hw hh).symm.trans hs.symm))
  exact hnorm.le.trans (norm_sub_le_norm_sub_add_norm_sub _ u _)

end SpaceTimeOptimality.Optimality
