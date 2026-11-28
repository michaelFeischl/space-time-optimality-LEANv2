module

public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakTimeGraphTraceZeroBoundInternal
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Restricting the reflected mollifier pair to the source time interval

The approximation uses one common sequence of smooth pivot-compatible pairs.
Both restricted `L²` limits are the actual value and derivative classes of
the input weak-time pair. This does not identify a selected H trace.
-/

public section

open TopologicalSpace MeasureTheory Filter Set
open scoped ENNReal Topology Convolution

namespace SpaceTimeOptimality.Optimality

private theorem restrictedLp_tendsto_of_ae_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (v : ℝ → E) (hv : MemLp v 2 volume)
    (f : Lp E 2 (volume.restrict (Ioo 0 T)))
    (hveq : v =ᵐ[volume.restrict (Ioo 0 T)] f)
    (vm : ℕ → ℝ → E) (hvm : ∀ m, MemLp (vm m) 2 volume)
    (hconv : Tendsto (fun m => (hvm m).toLp (vm m)) atTop
      (𝓝 (hv.toLp v))) :
    Tendsto (fun m =>
      (LpToLpRestrictCLM ℝ E ℝ volume 2 (Ioo 0 T))
        ((hvm m).toLp (vm m))) atTop (𝓝 f) := by
  let R := LpToLpRestrictCLM ℝ E ℝ volume 2 (Ioo 0 T)
  have hR : R (hv.toLp v) = f := by
    apply Lp.ext
    filter_upwards [LpToLpRestrictCLM_coeFn ℝ (Ioo 0 T) (hv.toLp v),
      ae_restrict_of_ae (MemLp.coeFn_toLp hv), hveq] with t hrestrict hval htarget
    exact hrestrict.trans (hval.trans htarget)
  have h := (R.continuous.tendsto (hv.toLp v)).comp hconv
  simpa only [R, hR, Function.comp_def] using h

/-- The one reflected-cutoff mollifier pair converges strongly to the input
pair after restriction to the original time interval. The smooth values and
their pivot derivatives remain paired pointwise. -/
theorem heatWeakTimeGraph_restricted_mollifierPair_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (p : HeatWeakTimeDerivativePairsInternal n Ω tEnd) :
    ∃ (u : ℕ → ℝ → SpatialH10 n Ω)
      (w : ℕ → ℝ → SpatialH10Dual n Ω)
      (hU : ∀ m, MemLp (u m) 2 volume)
      (hW : ∀ m, MemLp (w m) 2 volume),
      (∀ m, ContDiff ℝ 1 (u m)) ∧
      (∀ m s,
        spatialGelfandPivotCLMInternal n Ω
          ((spatialH10ValueContinuousInternal n Ω) (deriv (u m) s)) = w m s) ∧
      Tendsto (fun m =>
        (LpToLpRestrictCLM ℝ (SpatialH10 n Ω) ℝ volume 2
          (Ioo 0 tEnd.val)) ((hU m).toLp (u m))) atTop
        (𝓝 (show Lp (SpatialH10 n Ω) 2
          (volume.restrict (Ioo 0 tEnd.val)) from p.val.1)) ∧
      Tendsto (fun m =>
        (LpToLpRestrictCLM ℝ (SpatialH10Dual n Ω) ℝ volume 2
          (Ioo 0 tEnd.val)) ((hW m).toLp (w m))) atTop
        (𝓝 (show Lp (SpatialH10Dual n Ω) 2
          (volume.restrict (Ioo 0 tEnd.val)) from p.val.2)) := by
  letI : NormedAddCommGroup (SpatialH10Dual n Ω) := by
    unfold SpatialH10Dual
    infer_instance
  letI : NormedSpace ℝ (SpatialH10Dual n Ω) := by
    unfold SpatialH10Dual
    infer_instance
  letI : CompleteSpace (SpatialH10Dual n Ω) := by
    unfold SpatialH10Dual
    infer_instance
  let f : ℝ → SpatialH10 n Ω :=
    (Ioo (0 : ℝ) tEnd.val).indicator
      (show Lp (SpatialH10 n Ω) 2
        (volume.restrict (Ioo 0 tEnd.val)) from p.val.1)
  let F : ℝ → SpatialH10 n Ω :=
    fun t => f t + f (-t) + f (2 * tEnd.val - t)
  let d : ℝ → SpatialH10Dual n Ω :=
    (show Lp (SpatialH10Dual n Ω) 2
      (volume.restrict (Ioo 0 tEnd.val)) from p.val.2)
  let D : ℝ → SpatialH10Dual n Ω :=
    heatTimeSignedReflectedDerivativeInternal tEnd.val d
  obtain ⟨χ, H, hF, hW, hFm, hWm, hχone, _hHae, _hweak,
    hpair, hgraph⟩ := heatWeakTimeGraph_mollifierStrongPair_internal n Ω tEnd p
  let V : ℝ → SpatialH10 n Ω := fun t => (χ t) • F t
  let W : ℝ → SpatialH10Dual n Ω :=
    fun t => (χ t) • D t + (deriv χ t) • H t
  let u : ℕ → ℝ → SpatialH10 n Ω := fun m =>
    ((heatTimeUnitMollifierInternal m).normed volume)
      ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] V
  let w : ℕ → ℝ → SpatialH10Dual n Ω := fun m =>
    ((heatTimeUnitMollifierInternal m).normed volume)
      ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] W
  have hVeq : V =ᵐ[volume.restrict (Ioo 0 tEnd.val)]
      (show Lp (SpatialH10 n Ω) 2
        (volume.restrict (Ioo 0 tEnd.val)) from p.val.1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hcc : t ∈ Icc (0 : ℝ) tEnd.val := ⟨ht.1.le, ht.2.le⟩
    have hFpoint := heatEndpointReflectedValue_eq_original_internal
      tEnd.val
      (show Lp (SpatialH10 n Ω) 2
        (volume.restrict (Ioo 0 tEnd.val)) from p.val.1) t ht
    simpa only [V, F, f, hχone t hcc, one_smul] using hFpoint
  have hWeq : W =ᵐ[volume.restrict (Ioo 0 tEnd.val)]
      (show Lp (SpatialH10Dual n Ω) 2
        (volume.restrict (Ioo 0 tEnd.val)) from p.val.2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simpa only [W, D, d] using
      heatCutoffReflectedDerivative_eq_original_interior_internal
        tEnd.val tEnd.property χ hχone d H t ht
  have hu (m : ℕ) : ContDiff ℝ 1 (u m) :=
    (heatTimeUnitMollifier_convolution_contDiff_internal V hF m).of_le (by simp)
  have hderiv (m : ℕ) (s : ℝ) :
      spatialGelfandPivotCLMInternal n Ω
        ((spatialH10ValueContinuousInternal n Ω) (deriv (u m) s)) = w m s := by
    exact heatMollifier_pivot_deriv_eq_internal V hF W
      ((spatialGelfandPivotCLMInternal n Ω).comp
        (spatialH10ValueContinuousInternal n Ω)) hgraph m s
  have hVu : Tendsto (fun m =>
      (LpToLpRestrictCLM ℝ (SpatialH10 n Ω) ℝ volume 2
        (Ioo 0 tEnd.val)) ((hFm m).toLp (u m))) atTop
      (𝓝 (show Lp (SpatialH10 n Ω) 2
        (volume.restrict (Ioo 0 tEnd.val)) from p.val.1)) :=
    restrictedLp_tendsto_of_ae_eq tEnd.val V hF _ hVeq u hFm hpair.fst_nhds
  have hWw : Tendsto (fun m =>
      (LpToLpRestrictCLM ℝ (SpatialH10Dual n Ω) ℝ volume 2
        (Ioo 0 tEnd.val)) ((hWm m).toLp (w m))) atTop
      (𝓝 (show Lp (SpatialH10Dual n Ω) 2
        (volume.restrict (Ioo 0 tEnd.val)) from p.val.2)) :=
    restrictedLp_tendsto_of_ae_eq tEnd.val W hW _ hWeq w hWm hpair.snd_nhds
  exact ⟨u, w, hFm, hWm, hu, hderiv, hVu, hWw⟩

end SpaceTimeOptimality.Optimality
