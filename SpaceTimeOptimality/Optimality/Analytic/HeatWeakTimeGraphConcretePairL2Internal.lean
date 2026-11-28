module

public import SpaceTimeOptimality.Optimality.Analytic.HeatBochnerL2SetIntegralInternal

/-!
# Strong same-mollifier L² convergence on the actual heat graph pair
-/

public section

open TopologicalSpace MeasureTheory Filter
open scoped ENNReal Topology Convolution

namespace SpaceTimeOptimality.Optimality

/-- One common normalized time mollifier converges strongly in both the
actual cutoff reflected value and weak-derivative Bochner `L²` carriers.
The existential proofs expose the genuine `Lp` classes of the concrete
pointwise convolutions. -/
theorem heatWeakTimeGraph_concretePairL2_tendsto_internal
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
      (hW : MemLp (fun t => (χ t) • D t + (deriv χ t) • H t) 2 volume)
      (hFm : ∀ m : ℕ, MemLp
        (((heatTimeUnitMollifierInternal m).normed volume)
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
            (fun t => (χ t) • F t)) 2 volume)
      (hWm : ∀ m : ℕ, MemLp
        (((heatTimeUnitMollifierInternal m).normed volume)
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
            (fun t => (χ t) • D t + (deriv χ t) • H t)) 2 volume),
      (∀ t ∈ Set.Icc (0 : ℝ) tEnd.val, χ t = 1) ∧
      Tendsto (fun m : ℕ =>
        ((hFm m).toLp
            (((heatTimeUnitMollifierInternal m).normed volume)
              ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
                (fun t => (χ t) • F t)),
         (hWm m).toLp
            (((heatTimeUnitMollifierInternal m).normed volume)
              ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
                (fun t => (χ t) • D t + (deriv χ t) • H t))))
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
  obtain ⟨χ, H, _hχsmooth, hχcompact, _hχsupport, hχone,
    _hF, _hD, hχF, hW, _hHae, _hIBP⟩ :=
    heatWeakTimeGraph_cutoffWholeLineWeakDerivative_internal n Ω tEnd p
  have hχFcompact : HasCompactSupport (fun t => (χ t) •
      ((Set.Ioo (0 : ℝ) tEnd.val).indicator
          (show Lp (SpatialH10 n Ω) 2
            (volume.restrict (Set.Ioo 0 tEnd.val)) from p.val.1) t +
        (Set.Ioo (0 : ℝ) tEnd.val).indicator
          (show Lp (SpatialH10 n Ω) 2
            (volume.restrict (Set.Ioo 0 tEnd.val)) from p.val.1) (-t) +
        (Set.Ioo (0 : ℝ) tEnd.val).indicator
          (show Lp (SpatialH10 n Ω) 2
            (volume.restrict (Set.Ioo 0 tEnd.val)) from p.val.1)
          (2 * tEnd.val - t))) := hχcompact.smul_right
  have hWcompact : HasCompactSupport (fun t =>
      (χ t) • heatTimeSignedReflectedDerivativeInternal tEnd.val
        (show Lp (SpatialH10Dual n Ω) 2
          (volume.restrict (Set.Ioo 0 tEnd.val)) from p.val.2) t +
      (deriv χ t) • H t) :=
    hχcompact.smul_right.add hχcompact.deriv.smul_right
  let hFm := fun m => heatTimeUnitMollifier_convolution_memLp_internal
    _ hχF hχFcompact m
  let hWm := fun m => heatTimeUnitMollifier_convolution_memLp_internal
    _ hW hWcompact m
  have hpair :=
    (heatBochnerL2_concreteMollifier_tendsto_internal
      _ hχF hχFcompact).prodMk
    (heatBochnerL2_concreteMollifier_tendsto_internal
      _ hW hWcompact)
  refine ⟨χ, H, hχF, hW, hFm, hWm, hχone, ?_⟩
  simpa only [nhds_prod_eq] using hpair

end SpaceTimeOptimality.Optimality
