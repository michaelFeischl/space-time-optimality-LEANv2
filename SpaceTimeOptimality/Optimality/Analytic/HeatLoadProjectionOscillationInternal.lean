module

public import SpaceTimeOptimality.Optimality.Analytic.HeatLoadProjectionOscillationVolterraInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimLoadDataOscillationInternal

/-! The actual load value's degree-`k` slab projection error is bounded by
the source oscillation of its actual weak/FTC derivative. -/

@[expose] public section

open MeasureTheory Set
open scoped Interval

namespace SpaceTimeOptimality.Optimality

/-- Restrict an almost-everywhere equality on the open slab to each physical
interval integral with its moving right endpoint. -/
private theorem heatLoadSlab_interval_integral_congr_internal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {F G : ℝ → E}
    (h : F =ᵐ[volume.restrict (Ioo a b)] G)
    (t : ℝ) (ht : t ∈ Icc a b) :
    (∫ s in a..t, F s) = ∫ s in a..t, G s := by
  apply intervalIntegral.integral_congr_ae_restrict
  have hsub : Ι a t ⊆ Icc a b :=
    uIoc_subset_uIcc.trans
      (uIcc_subset_Icc (show a ∈ Icc a b from ⟨le_rfl, ht.1.trans ht.2⟩) ht)
  have heq : volume.restrict (Icc a b) = volume.restrict (Ioo a b) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
  exact h.filter_mono (ae_mono (heq ▸ Measure.restrict_mono_set volume hsub))

/-- The physical degree-`k` data projection error is bounded by the squared
slab length times the degree-`k−2` error of the genuine derivative class. -/
theorem heatLoadProjection_sq_le_oscillation_internal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (k : {q : ℕ // 2 ≤ q}) (a b : ℝ) (hab : a < b)
    (f g : Lp E 2 (volume.restrict (Ioo a b)))
    (h : HasSlabLoadDerivativeInternal (fun t => f t) a b g) :
    ‖f - heatHilbertSlabPolynomialProjection_internal k.val a b hab f‖ ^ 2 ≤
      heatSlabDataOscillationInternal (k.val - 2) a b hab g := by
  let j : ℕ := k.val - 2
  let Sg := heatHilbertSlabPolynomialClosedSubmodule_internal (E := E) j a b hab
  let pg := heatHilbertSlabPolynomialProjection_internal j a b hab g
  have hpg : pg ∈ Sg := Sg.starProjection_apply_mem g
  change ∃ c : Fin (j + 1) → E, heatHilbertSlabPolynomialEvalLp_internal j a b c = pg at hpg
  obtain ⟨c, hc⟩ := hpg
  let P : PolynomialModule ℝ E := heatTemporalPolynomial_ofCoeffs j c
  have hP : ∀ m, j < m → P.coeff m = 0 := by
    intro m hm
    change (heatTemporalPolynomial_ofCoeffs j c).coeff m = 0
    rw [heatTemporalPolynomial_ofCoeffs_coeff]
    simp [show ¬ m < j + 1 by omega]
  have hjk : j + 1 ≤ k.val := by dsimp [j]; omega
  obtain ⟨F, hFcont, hFf, hFdef⟩ :=
    h.exists_competitor_defect_integral_internal hab P
  let C : PolynomialModule ℝ E := heatLoadPolynomialCompetitorInternal P a (F a)
  let cLp : Lp E 2 (volume.restrict (Ioo a b)) :=
    (heatTemporalPolynomial_eval_memLp_internal C a b).toLp
      (fun t => PolynomialModule.eval t C)
  let r : Lp E 2 (volume.restrict (Ioo a b)) := g - pg
  let u : Lp E 2 (volume.restrict (Ioo a b)) := f - cLp
  have hpgAE : ⇑pg =ᵐ[volume.restrict (Ioo a b)]
      fun t => PolynomialModule.eval t P := by
    rw [← hc]
    exact MemLp.coeFn_toLp _
  have hrAE : ⇑r =ᵐ[volume.restrict (Ioo a b)]
      fun t => (g t : E) - PolynomialModule.eval t P := by
    filter_upwards [Lp.coeFn_sub g pg, hpgAE] with t hsub hp
    exact hsub.trans (by simp only [Pi.sub_apply, hp])
  have huAE : ⇑u =ᵐ[volume.restrict (Ioo a b)]
      fun t => ∫ s in a..t, (r s : E) := by
    filter_upwards [Lp.coeFn_sub f cLp, hFf.symm,
      (MemLp.coeFn_toLp (heatTemporalPolynomial_eval_memLp_internal C a b)),
      ae_restrict_mem₀ measurableSet_Ioo.nullMeasurableSet] with t hu hf hcval ht
    have htcc : t ∈ Icc a b := ⟨ht.1.le, ht.2.le⟩
    change u t = f t - cLp t at hu
    rw [hu, hf, hcval]
    exact (hFdef t htcc).trans
      (heatLoadSlab_interval_integral_congr_internal hrAE t htcc).symm
  have hVolterra : ‖u‖ ^ 2 ≤ (b - a) ^ 2 * ‖r‖ ^ 2 :=
    heatLoadSlab_primitive_L2_sq_le_internal a b hab u r huAE
  let Sf := heatHilbertSlabPolynomialClosedSubmodule_internal (E := E) k.val a b hab
  have hCmem : cLp ∈ Sf :=
    heatLoadPolynomialCompetitor_eval_mem_closed_internal P j k.val hP hjk a b hab (F a)
  have hbest : ‖f - Sf.starProjection f‖ ≤ ‖f - cLp‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm, Sf.toSubmodule.dist_starProjection_eq_infDist]
    exact Metric.infDist_le_dist_of_mem hCmem
  have hbest2 := pow_le_pow_left₀ (norm_nonneg _) hbest 2
  change ‖f - heatHilbertSlabPolynomialProjection_internal k.val a b hab f‖ ^ 2 ≤
    ‖u‖ ^ 2 at hbest2
  rw [heatSlabDataOscillationInternal_eq]
  exact hbest2.trans hVolterra

end SpaceTimeOptimality.Optimality
