module

public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakTimeGraphMollifierDerivativeInternal

/-!
# One witness for strong graph mollification and classical pivot derivative
-/

public section

open TopologicalSpace MeasureTheory Filter Set
open scoped ENNReal Topology Convolution

namespace SpaceTimeOptimality.Optimality

/-- The single exact reflected-cutoff witness retains its pivot AE relation
and compact-test weak derivative equation while the same concrete mollifier
converges strongly in both graph carriers. Its smooth V-valued convolution
has the genuine classical pivot derivative given by the mollified W field. -/
theorem heatWeakTimeGraph_mollifierStrongPair_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (p : HeatWeakTimeDerivativePairsInternal n Ω tEnd) :
    let F : ℝ → SpatialH10 n Ω :=
      let f : ℝ → SpatialH10 n Ω :=
        (Ioo (0 : ℝ) tEnd.val).indicator
          (show Lp (SpatialH10 n Ω) 2
            (volume.restrict (Ioo 0 tEnd.val)) from p.val.1)
      fun t => f t + f (-t) + f (2 * tEnd.val - t)
    let D : ℝ → SpatialH10Dual n Ω :=
      heatTimeSignedReflectedDerivativeInternal tEnd.val
        (show Lp (SpatialH10Dual n Ω) 2
          (volume.restrict (Ioo 0 tEnd.val)) from p.val.2)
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
      (∀ t ∈ Icc (0 : ℝ) tEnd.val, χ t = 1) ∧
      H =ᵐ[volume.restrict (Ioo (-tEnd.val) (2 * tEnd.val))]
        (fun t => spatialGelfandPivotCLMInternal n Ω
          (spatialH10ValueContinuousInternal n Ω (F t))) ∧
      (∀ φ : TestFunction
        (⟨(Set.univ : Set ℝ), isOpen_univ⟩ : Opens ℝ) ℝ ⊤,
        (∫ t : ℝ, (φ t) • ((χ t) • D t + (deriv χ t) • H t) ∂volume) =
          -(∫ t : ℝ, (deriv φ t) • ((χ t) • H t) ∂volume)) ∧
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
            hW.toLp (fun t => (χ t) • D t + (deriv χ t) • H t))) ∧
      (∀ (m : ℕ) (s : ℝ),
        HasDerivAt
          (fun x =>
            (spatialGelfandPivotCLMInternal n Ω).comp
                (spatialH10ValueContinuousInternal n Ω)
              ((((heatTimeUnitMollifierInternal m).normed volume)
                ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
                  (fun t => (χ t) • F t)) x))
          ((((heatTimeUnitMollifierInternal m).normed volume)
            ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
              (fun t => (χ t) • D t + (deriv χ t) • H t)) s) s) := by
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
  let f : ℝ → SpatialH10 n Ω :=
    (Ioo (0 : ℝ) tEnd.val).indicator
      (show Lp (SpatialH10 n Ω) 2
        (volume.restrict (Ioo 0 tEnd.val)) from p.val.1)
  let F : ℝ → SpatialH10 n Ω :=
    fun t => f t + f (-t) + f (2 * tEnd.val - t)
  let D : ℝ → SpatialH10Dual n Ω :=
    heatTimeSignedReflectedDerivativeInternal tEnd.val
      (show Lp (SpatialH10Dual n Ω) 2
        (volume.restrict (Ioo 0 tEnd.val)) from p.val.2)
  let P : SpatialH10 n Ω →L[ℝ] SpatialH10Dual n Ω :=
    (spatialGelfandPivotCLMInternal n Ω).comp
      (spatialH10ValueContinuousInternal n Ω)
  obtain ⟨χ, H, _hχsmooth, hχcompact, hχsupport, hχone,
    _hF, _hD, hχF, hW, hHae, hweak⟩ :=
    heatWeakTimeGraph_cutoffWholeLineWeakDerivative_internal n Ω tEnd p
  have hχFcompact : HasCompactSupport (fun t => (χ t) • F t) :=
    hχcompact.smul_right
  have hWcompact : HasCompactSupport
      (fun t => (χ t) • D t + (deriv χ t) • H t) :=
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
  have hHlocal : ∀ᵐ t ∂volume,
      t ∈ Ioo (-tEnd.val) (2 * tEnd.val) → H t = P (F t) := by
    have h := (ae_restrict_iff' measurableSet_Ioo).mp hHae
    simpa only [P, F, f, ContinuousLinearMap.comp_apply] using h
  have hχH : (fun t => (χ t) • H t) =ᵐ[volume]
      P ∘ (fun t => (χ t) • F t) := by
    filter_upwards [hHlocal] with t ht
    by_cases hJ : t ∈ Ioo (-tEnd.val) (2 * tEnd.val)
    · simpa only [Function.comp_apply, map_smul] using
        congrArg (fun z => (χ t) • z) (ht hJ)
    · have hz := (heatTimeReflectedCutoff_zero_outside_internal
        tEnd.val χ hχsupport t hJ).1
      simp [hz]
  refine ⟨χ, H, hχF, hW, hFm, hWm, hχone, hHae, hweak, ?_, ?_⟩
  · simpa only [nhds_prod_eq] using hpair
  · intro m s
    exact heatTimeUnitMollifier_pivotDerivative_internal
      (fun t => (χ t) • F t) hχF
      (fun t => (χ t) • H t)
      (fun t => (χ t) • D t + (deriv χ t) • H t)
      P hχH hweak m s

end SpaceTimeOptimality.Optimality
