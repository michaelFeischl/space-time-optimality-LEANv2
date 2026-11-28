module

public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakTimeGraphMollifierFubiniInternal

/-!
# Finite-set integration on whole-line Bochner L²
-/

public section

open MeasureTheory TopologicalSpace Filter
open scoped ENNReal Convolution Topology

namespace SpaceTimeOptimality.Optimality

/-- On a finite measure space, the identity on measurable representatives
is a linear inclusion from Bochner `L²` to Bochner `L¹`. -/
noncomputable def heatBochnerL2toL1Linear_internal
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ : Measure X) [IsFiniteMeasure μ] :
    Lp E 2 μ →ₗ[ℝ] Lp E 1 μ where
  toFun u := ⟨u.1, Lp.antitone (by norm_num : (1 : ℝ≥0∞) ≤ 2) u.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem heatBochnerL2toL1Linear_norm_le_internal
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ : Measure X) [IsFiniteMeasure μ]
    (u : Lp E 2 μ) :
    ‖heatBochnerL2toL1Linear_internal μ u‖ ≤
      (μ Set.univ).toReal ^ (1 / 2 : ℝ) * ‖u‖ := by
  have he := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (p := (1 : ℝ≥0∞)) (q := (2 : ℝ≥0∞))
    (by norm_num) (Lp.aestronglyMeasurable u)
  have he' : eLpNorm u 1 μ ≤
      eLpNorm u 2 μ * μ Set.univ ^ (1 / 2 : ℝ) := by
    convert he using 1 <;> norm_num
  have ht : eLpNorm u 2 μ * μ Set.univ ^ (1 / 2 : ℝ) ≠ ∞ := by
    finiteness
  have hre := ENNReal.toReal_mono ht he'
  simpa [heatBochnerL2toL1Linear_internal, Lp.norm_def,
    ENNReal.toReal_mul, ENNReal.toReal_rpow, mul_comm] using hre

/-- The finite-measure `L² → L¹` inclusion with its Cauchy–Schwarz
operator bound. -/
noncomputable def heatBochnerL2toL1CLM_internal
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ : Measure X) [IsFiniteMeasure μ] :
    Lp E 2 μ →L[ℝ] Lp E 1 μ :=
  (heatBochnerL2toL1Linear_internal μ).mkContinuous
    ((μ Set.univ).toReal ^ (1 / 2 : ℝ))
    (heatBochnerL2toL1Linear_norm_le_internal μ)

/-- Integrate an `L²` class over an actual finite-measure time set,
as a continuous linear map. -/
noncomputable def heatBochnerL2_setIntegralCLM_internal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (s : Set ℝ) (hs : volume s < ∞) :
    Lp E 2 (volume : Measure ℝ) →L[ℝ] E := by
  letI : IsFiniteMeasure (volume.restrict s) := ⟨by
    simpa only [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      lt_top_iff_ne_top] using hs⟩
  exact (MeasureTheory.L1.integralCLM (α := ℝ) (E := E)
      (μ := volume.restrict s)).comp
    ((heatBochnerL2toL1CLM_internal (E := E) (volume.restrict s)).comp
      (LpToLpRestrictCLM ℝ E ℝ volume 2 s))

theorem heatBochnerL2_setIntegralCLM_apply_internal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (s : Set ℝ) (hs : volume s < ∞)
    (u : Lp E 2 (volume : Measure ℝ)) :
    heatBochnerL2_setIntegralCLM_internal s hs u =
      ∫ t in s, (u : ℝ → E) t ∂volume := by
  simp only [heatBochnerL2_setIntegralCLM_internal,
    ContinuousLinearMap.comp_apply, ← MeasureTheory.L1.integral_eq]
  rw [MeasureTheory.L1.integral_eq_integral]
  change (∫ t : ℝ,
      ((LpToLpRestrictCLM ℝ E ℝ volume 2 s) u : ℝ → E) t
        ∂(volume.restrict s)) =
    ∫ t : ℝ, (u : ℝ → E) t ∂(volume.restrict s)
  exact integral_congr_ae (LpToLpRestrictCLM_coeFn ℝ s u)

/-- The set-integral map applied to a translated `L²` class integrates
the correspondingly translated raw representative. -/
theorem heatBochnerL2_setIntegralCLM_translate_internal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (s : Set ℝ) (hs : volume s < ∞)
    (u : ℝ → E) (hu : MemLp u 2 volume) (h : ℝ) :
    heatBochnerL2_setIntegralCLM_internal s hs
      ((DomAddAct.mk (-h)) +ᵥ hu.toLp u) =
      ∫ t in s, u (t - h) ∂volume := by
  rw [heatBochnerL2_setIntegralCLM_apply_internal,
    DomAddAct.mk_vadd_toLp]
  apply integral_congr_ae
  have ha := ae_restrict_of_ae (s := s)
    ((hu.comp_measurePreserving (measurePreserving_vadd (-h) volume)).coeFn_toLp)
  filter_upwards [ha] with t ht
  simpa [Function.comp_def, sub_eq_add_neg, add_comm] using ht

/-- The normalized kernel times the translated `L²` orbit is Bochner
integrable as an `L²`-valued function. -/
theorem heatBochnerL2_mollifierOrbit_integrable_internal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (u : Lp E 2 (volume : Measure ℝ)) (m : ℕ) :
    Integrable (fun h : ℝ =>
      ((heatTimeUnitMollifierInternal m).normed volume h) •
        ((DomAddAct.mk (-h)) +ᵥ u)) volume := by
  letI : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have hρ : Integrable ((heatTimeUnitMollifierInternal m).normed volume) volume :=
    ((heatTimeUnitMollifierInternal m).contDiff_normed
      (n := (⊤ : ℕ∞))).continuous.integrable_of_hasCompactSupport
      (heatTimeUnitMollifierInternal m).hasCompactSupport_normed
  have hg : Continuous (fun h : ℝ => (DomAddAct.mk (-h)) +ᵥ u) :=
    ContinuousVAdd.continuous_vadd.comp
      ((DomAddAct.continuous_mk.comp continuous_neg).prodMk continuous_const)
  exact hρ.smul_bdd ‖u‖ hg.aestronglyMeasurable
    (Filter.Eventually.of_forall fun h => by simp)

/-- Finite-set integrals of the `L²` orbit average and the concrete
pointwise mollification agree. -/
theorem heatBochnerL2_mollifierOrbit_setIntegral_eq_internal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (u : ℝ → E) (hu : MemLp u 2 volume)
    (hcompact : HasCompactSupport u) (m : ℕ)
    (s : Set ℝ) (hs : volume s < ∞) :
    heatBochnerL2_setIntegralCLM_internal s hs
      ((((heatTimeUnitMollifierInternal m).normed volume)
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (fun h : ℝ => (DomAddAct.mk h) +ᵥ hu.toLp u)) 0) =
      ∫ t in s,
        (((heatTimeUnitMollifierInternal m).normed volume)
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) t
        ∂volume := by
  let ρ : ℝ → ℝ := (heatTimeUnitMollifierInternal m).normed volume
  let C : Lp E 2 (volume : Measure ℝ) →L[ℝ] E :=
    heatBochnerL2_setIntegralCLM_internal s hs
  have hOrbit := heatBochnerL2_mollifierOrbit_integrable_internal
    (hu.toLp u) m
  calc
    C ((ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (fun h : ℝ => (DomAddAct.mk h) +ᵥ hu.toLp u)) 0) =
      ∫ h : ℝ, C (ρ h • ((DomAddAct.mk (-h)) +ᵥ hu.toLp u)) ∂volume := by
        rw [convolution_lsmul]
        simpa only [zero_sub] using
          (C.integral_comp_comm hOrbit).symm
    _ = ∫ h : ℝ, ρ h • (∫ t in s, u (t - h) ∂volume) ∂volume := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun h => by
        change C (ρ h • ((DomAddAct.mk (-h)) +ᵥ hu.toLp u)) =
          ρ h • (∫ t in s, u (t - h) ∂volume)
        rw [map_smul, heatBochnerL2_setIntegralCLM_translate_internal]
    _ = ∫ t in s, (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) t ∂volume := by
      simp only [convolution_lsmul]
      simpa only [ρ, ContinuousLinearMap.lsmul_apply, integral_smul] using
        (heatTimeUnitMollifier_convolution_setIntegral_swap_internal
          u hu hcompact m s).symm

/-- The Bochner `L²` orbit average is exactly the `L²` class of the
concrete pointwise convolution with the same normalized kernel. -/
theorem heatBochnerL2_mollifierOrbit_eq_concrete_internal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (u : ℝ → E) (hu : MemLp u 2 volume)
    (hcompact : HasCompactSupport u) (m : ℕ) :
    (((heatTimeUnitMollifierInternal m).normed volume)
      ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (fun h : ℝ => (DomAddAct.mk h) +ᵥ hu.toLp u)) 0 =
      (heatTimeUnitMollifier_convolution_memLp_internal
        u hu hcompact m).toLp
        (((heatTimeUnitMollifierInternal m).normed volume)
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) := by
  let w : Lp E 2 (volume : Measure ℝ) :=
    (((heatTimeUnitMollifierInternal m).normed volume)
      ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (fun h : ℝ => (DomAddAct.mk h) +ᵥ hu.toLp u)) 0
  let v : ℝ → E :=
    ((heatTimeUnitMollifierInternal m).normed volume)
      ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u
  let hv : MemLp v 2 volume :=
    heatTimeUnitMollifier_convolution_memLp_internal u hu hcompact m
  apply Lp.ext
  apply Lp.ae_eq_of_forall_setIntegral_eq
    w (hv.toLp v) (by norm_num) (by norm_num)
  · intro s _hs hfin
    exact integrableOn_Lp_of_measure_ne_top w (by norm_num) hfin.ne
  · intro s _hs hfin
    exact integrableOn_Lp_of_measure_ne_top (hv.toLp v) (by norm_num) hfin.ne
  · intro s _hs hfin
    calc
      (∫ t in s, (w : ℝ → E) t ∂volume) =
          heatBochnerL2_setIntegralCLM_internal s hfin w :=
        (heatBochnerL2_setIntegralCLM_apply_internal s hfin w).symm
      _ = ∫ t in s, v t ∂volume :=
        heatBochnerL2_mollifierOrbit_setIntegral_eq_internal
          u hu hcompact m s hfin
      _ = ∫ t in s, (hv.toLp v : ℝ → E) t ∂volume :=
        integral_congr_ae (ae_restrict_of_ae hv.coeFn_toLp.symm)

/-- The concrete pointwise mollifications converge strongly in Bochner
`L²`, using the exact class equality above and the already proved strong
translation-orbit approximation. -/
theorem heatBochnerL2_concreteMollifier_tendsto_internal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (u : ℝ → E) (hu : MemLp u 2 volume)
    (hcompact : HasCompactSupport u) :
    Tendsto (fun m : ℕ =>
      (heatTimeUnitMollifier_convolution_memLp_internal
        u hu hcompact m).toLp
        (((heatTimeUnitMollifierInternal m).normed volume)
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u))
      Filter.atTop (𝓝 (hu.toLp u)) := by
  have h := heatBochnerL2_mollifiedTranslationOrbit_tendsto_internal
    (hu.toLp u)
  simpa only [heatBochnerL2_mollifierOrbit_eq_concrete_internal
    u hu hcompact] using h


end SpaceTimeOptimality.Optimality
