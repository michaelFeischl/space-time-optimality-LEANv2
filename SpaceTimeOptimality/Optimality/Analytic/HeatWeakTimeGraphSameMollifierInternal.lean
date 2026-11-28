module

public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakTimeGraphCutoffWholeLineInternal
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# One normalized time mollifier family for both cutoff graph components
-/

public section

open TopologicalSpace MeasureTheory Filter
open scoped Convolution Topology

namespace SpaceTimeOptimality.Optimality

/-- A fixed-shape smooth bump with support radius `1/(m+1)`. The same
normalized kernel will be used on the value and derivative fields. -/
noncomputable def heatTimeUnitMollifierInternal (m : ℕ) :
    ContDiffBump (0 : ℝ) :=
  let R : ℝ := 1 / (m + 1)
  { rIn := R / 2
    rOut := R
    rIn_pos := by
      dsimp [R]
      positivity
    rIn_lt_rOut := by
      have hR : 0 < R := by dsimp [R]; positivity
      linarith }

/-- The physical support radius of the shared mollifier tends to zero. -/
theorem heatTimeUnitMollifierInternal_radius_tendsto :
    Tendsto (fun m => (heatTimeUnitMollifierInternal m).rOut)
      atTop (𝓝 (0 : ℝ)) := by
  simpa only [heatTimeUnitMollifierInternal] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- The standard bounded shape ratio needed for Mathlib's Bochner
Lebesgue differentiation theorem holds for every kernel. -/
theorem heatTimeUnitMollifierInternal_shape (m : ℕ) :
    (heatTimeUnitMollifierInternal m).rOut ≤
      2 * (heatTimeUnitMollifierInternal m).rIn := by
  simp only [heatTimeUnitMollifierInternal]
  convert le_refl ((m + 1 : ℝ)⁻¹) using 1 <;> ring

/-- The identical normalized mollifier family converges almost everywhere
on two arbitrary Bochner locally integrable fields. The later `L²`-norm
convergence step is separate. -/
theorem heatTimeSameMollifier_ae_convergence_internal
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (u : ℝ → E) (hu : LocallyIntegrable u volume)
    (v : ℝ → F) (hv : LocallyIntegrable v volume) :
    (∀ᵐ t ∂volume,
      Tendsto (fun m =>
        (((heatTimeUnitMollifierInternal m).normed volume)
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) t)
        atTop (𝓝 (u t))) ∧
    (∀ᵐ t ∂volume,
      Tendsto (fun m =>
        (((heatTimeUnitMollifierInternal m).normed volume)
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v) t)
        atTop (𝓝 (v t))) := by
  have hshape : ∀ᶠ m : ℕ in atTop,
      (heatTimeUnitMollifierInternal m).rOut ≤
        2 * (heatTimeUnitMollifierInternal m).rIn :=
    Eventually.of_forall heatTimeUnitMollifierInternal_shape
  exact ⟨ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      heatTimeUnitMollifierInternal_radius_tendsto hshape hu,
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      heatTimeUnitMollifierInternal_radius_tendsto hshape hv⟩

/-- For every actual cutoff reflected graph pair, the same normalized
kernel family converges almost everywhere in both spatial carriers. This
does not yet assert convergence in the Bochner `L²` norm. -/
theorem heatWeakTimeGraph_sameMollifier_ae_internal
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
    ∃ (χ : ℝ → ℝ) (H : ℝ → SpatialH10Dual n Ω),
      (∀ t ∈ Set.Icc (0 : ℝ) tEnd.val, χ t = 1) ∧
      (∀ᵐ t ∂volume,
        Tendsto (fun m =>
          (((heatTimeUnitMollifierInternal m).normed volume)
            ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
              (fun s => (χ s) • F s)) t)
          atTop (𝓝 ((χ t) • F t))) ∧
      (∀ᵐ t ∂volume,
        Tendsto (fun m =>
          (((heatTimeUnitMollifierInternal m).normed volume)
            ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
              (fun s => (χ s) • D s + (deriv χ s) • H s)) t)
          atTop (𝓝 ((χ t) • D t + (deriv χ t) • H t))) := by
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
  have hpair := heatTimeSameMollifier_ae_convergence_internal
    (fun t => (χ t) •
      ((Set.Ioo (0 : ℝ) tEnd.val).indicator
          (show Lp (SpatialH10 n Ω) 2
            (volume.restrict (Set.Ioo 0 tEnd.val)) from p.val.1) t +
        (Set.Ioo (0 : ℝ) tEnd.val).indicator
          (show Lp (SpatialH10 n Ω) 2
            (volume.restrict (Set.Ioo 0 tEnd.val)) from p.val.1) (-t) +
        (Set.Ioo (0 : ℝ) tEnd.val).indicator
          (show Lp (SpatialH10 n Ω) 2
            (volume.restrict (Set.Ioo 0 tEnd.val)) from p.val.1)
          (2 * tEnd.val - t)))
    (hχF.locallyIntegrable (by norm_num))
    (fun t => (χ t) •
        heatTimeSignedReflectedDerivativeInternal tEnd.val
          (show Lp (SpatialH10Dual n Ω) 2
            (volume.restrict (Set.Ioo 0 tEnd.val)) from p.val.2) t +
      (deriv χ t) • H t)
    (hW.locallyIntegrable (by norm_num))
  exact ⟨χ, H, hχone, hpair.1, hpair.2⟩

/-- Each member of the shared normalized mollifier family produces a
genuinely smooth Banach-valued convolution from a whole-line `L²` field. -/
theorem heatTimeUnitMollifier_convolution_contDiff_internal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (u : ℝ → E) (hu : MemLp u 2 volume) (m : ℕ) :
    ContDiff ℝ (↑(⊤ : ℕ∞))
      (((heatTimeUnitMollifierInternal m).normed volume)
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) := by
  exact (heatTimeUnitMollifierInternal m).hasCompactSupport_normed.contDiff_convolution_left
    (n := (⊤ : ℕ∞)) (ContinuousLinearMap.lsmul ℝ ℝ)
    (heatTimeUnitMollifierInternal m).contDiff_normed
    (hu.locallyIntegrable (by norm_num))

/-- Its classical time derivative is convolution with the derivative of
the same scalar kernel. Identifying this with convolution of the weak graph
derivative is the remaining distributional commutation theorem. -/
theorem heatTimeUnitMollifier_convolution_hasDerivAt_internal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (u : ℝ → E) (hu : MemLp u 2 volume) (m : ℕ) (t : ℝ) :
    HasDerivAt
      (((heatTimeUnitMollifierInternal m).normed volume)
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u)
      (((deriv ((heatTimeUnitMollifierInternal m).normed volume))
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) t) t := by
  exact (heatTimeUnitMollifierInternal m).hasCompactSupport_normed.hasDerivAt_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ)
    (heatTimeUnitMollifierInternal m).contDiff_normed
    (hu.locallyIntegrable (by norm_num)) t

end SpaceTimeOptimality.Optimality
