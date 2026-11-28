module

public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakTimeGraphSameMollifierInternal
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous

/-!
# Strong translation continuity for the whole-line heat graph carriers

The whole-line cutoff value and derivative are genuine Bochner `L²` fields.
Mathlib's continuous domain action gives norm continuity of their translations.
Identifying the Bochner average of this orbit with the concrete convolution
representative is a separate prerequisite for mollifier convergence.
-/

public section

open MeasureTheory Filter TopologicalSpace
open scoped ENNReal Topology Convolution

namespace SpaceTimeOptimality.Optimality

/-- Translation tends strongly to the identity in the whole-line Bochner
`L²` space. The explicit finite-exponent fact is required by Mathlib's
continuous domain action. -/
theorem heatBochnerL2_translation_tendsto_internal
    {E : Type*} [NormedAddCommGroup E]
    (u : Lp E 2 (volume : Measure ℝ)) :
    Tendsto (fun h : ℝ => (DomAddAct.mk h) +ᵥ u)
      (𝓝 0) (𝓝 u) := by
  letI : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have hc : Continuous (fun h : ℝ => (DomAddAct.mk h) +ᵥ u) :=
    ContinuousVAdd.continuous_vadd.comp
      (DomAddAct.continuous_mk.prodMk continuous_const)
  simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto

/-- The same time shifts act strongly continuously on both Bochner `L²`
fields, even when their value Banach spaces differ. -/
theorem heatBochnerL2_pair_translation_tendsto_internal
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (u : Lp E 2 (volume : Measure ℝ))
    (v : Lp F 2 (volume : Measure ℝ)) :
    Tendsto (fun h : ℝ =>
      ((DomAddAct.mk h) +ᵥ u, (DomAddAct.mk h) +ᵥ v))
      (𝓝 0) (𝓝 (u, v)) := by
  simpa only [nhds_prod_eq] using
    (heatBochnerL2_translation_tendsto_internal u).prodMk
      (heatBochnerL2_translation_tendsto_internal v)

/-- The common normalized bump converges in the norm of the Banach-valued
`L²` space when convolved with the *translation orbit* of an `L²` class.
This is a strong Bochner integral convergence statement. The separate
Fubini/evaluation bridge to the pointwise convolution representative is
needed before applying it to the explicit mollified fields. -/
theorem heatBochnerL2_mollifiedTranslationOrbit_tendsto_internal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (u : Lp E 2 (volume : Measure ℝ)) :
    Tendsto (fun m : ℕ =>
      (((heatTimeUnitMollifierInternal m).normed volume)
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (fun h : ℝ => (DomAddAct.mk h) +ᵥ u)) 0)
      atTop (𝓝 u) := by
  letI : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have hc : Continuous (fun h : ℝ => (DomAddAct.mk h) +ᵥ u) :=
    ContinuousVAdd.continuous_vadd.comp
      (DomAddAct.continuous_mk.prodMk continuous_const)
  simpa using
    (ContDiffBump.convolution_tendsto_right_of_continuous
      heatTimeUnitMollifierInternal_radius_tendsto hc (0 : ℝ))

/-- For every actual reflected cutoff graph pair, the value and weak
derivative classes have strong translation continuity at the same time
shift. This is the norm estimate used by the common mollifier. -/
theorem heatWeakTimeGraph_cutoff_pair_translation_tendsto_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (p : HeatWeakTimeDerivativePairsInternal n Ω tEnd) :
    let F : ℝ → SpatialH10 n Ω :=
      let f : ℝ → SpatialH10 n Ω :=
        (Set.Ioo (0 : ℝ) tEnd.val).indicator
          (show Lp (SpatialH10 n Ω) 2
            (volume.restrict (Set.Ioo 0 tEnd.val)) from p.val.1)
      fun t => f t + f (-t) + f (2 * tEnd.val - t)
    let D : ℝ → SpatialH10Dual n Ω :=
      heatTimeSignedReflectedDerivativeInternal tEnd.val
        (show Lp (SpatialH10Dual n Ω) 2
          (volume.restrict (Set.Ioo 0 tEnd.val)) from p.val.2)
    ∃ (χ : ℝ → ℝ) (H : ℝ → SpatialH10Dual n Ω)
      (hF : MemLp (fun t => (χ t) • F t) 2 volume)
      (hW : MemLp (fun t => (χ t) • D t + (deriv χ t) • H t) 2 volume),
      (∀ t ∈ Set.Icc (0 : ℝ) tEnd.val, χ t = 1) ∧
      Tendsto (fun h : ℝ =>
        ((DomAddAct.mk h) +ᵥ hF.toLp (fun t => (χ t) • F t),
         (DomAddAct.mk h) +ᵥ hW.toLp
           (fun t => (χ t) • D t + (deriv χ t) • H t)))
        (𝓝 0)
        (𝓝 (hF.toLp (fun t => (χ t) • F t),
            hW.toLp (fun t => (χ t) • D t + (deriv χ t) • H t))) ∧
      Tendsto (fun m : ℕ =>
        ((((heatTimeUnitMollifierInternal m).normed volume)
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
            (fun h : ℝ => (DomAddAct.mk h) +ᵥ
              hF.toLp (fun t => (χ t) • F t))) 0,
         (((heatTimeUnitMollifierInternal m).normed volume)
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
            (fun h : ℝ => (DomAddAct.mk h) +ᵥ
              hW.toLp (fun t => (χ t) • D t + (deriv χ t) • H t))) 0))
        atTop
        (𝓝 (hF.toLp (fun t => (χ t) • F t),
            hW.toLp (fun t => (χ t) • D t + (deriv χ t) • H t))) := by
  dsimp
  letI : NormedAddCommGroup (SpatialH10Dual n Ω) := by
    unfold SpatialH10Dual
    infer_instance
  letI : NormedSpace ℝ (SpatialH10Dual n Ω) := by
    unfold SpatialH10Dual
    infer_instance
  letI : CompleteSpace (SpatialH10Dual n Ω) := by
    unfold SpatialH10Dual
    infer_instance
  obtain ⟨χ, H, _hχsmooth, _hχcompact, _hχsupport, hχone,
    _hF, _hD, hχF, hW, _hHae, _hIBP⟩ :=
    heatWeakTimeGraph_cutoffWholeLineWeakDerivative_internal n Ω tEnd p
  exact ⟨χ, H, hχF, hW, hχone,
    heatBochnerL2_pair_translation_tendsto_internal
      (hχF.toLp _) (hW.toLp _), by
        simpa only [nhds_prod_eq] using
          (heatBochnerL2_mollifiedTranslationOrbit_tendsto_internal
            (hχF.toLp _)).prodMk
          (heatBochnerL2_mollifiedTranslationOrbit_tendsto_internal
            (hW.toLp _))⟩

end SpaceTimeOptimality.Optimality
