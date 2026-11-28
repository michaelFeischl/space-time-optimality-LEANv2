module

public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakTimeGraphMollifierL2Internal

/-!
# Concrete pointwise mollifications in the whole-line heat graph
-/

public section

open MeasureTheory Filter TopologicalSpace
open scoped ENNReal Topology Convolution

namespace SpaceTimeOptimality.Optimality

/-- For a whole-line compactly supported `L²` field, every concrete
normalized bump convolution is itself an `L²` function. This proves
membership for the pointwise representative, independent of the still
missing Fubini bridge to the Bochner translation-orbit average. -/
theorem heatTimeUnitMollifier_convolution_memLp_internal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (u : ℝ → E) (hu : MemLp u 2 volume)
    (hcompact : HasCompactSupport u) (m : ℕ) :
    MemLp
      (((heatTimeUnitMollifierInternal m).normed volume)
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u)
      2 volume := by
  let φ := heatTimeUnitMollifierInternal m
  have hφc : Continuous (φ.normed volume) :=
    (φ.contDiff_normed (n := (⊤ : ℕ∞))).continuous
  have hφs : HasCompactSupport (φ.normed volume) := φ.hasCompactSupport_normed
  have hconv : Continuous
      ((φ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) :=
    hφs.continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hφc
      (hu.locallyIntegrable (by norm_num))
  have hs : HasCompactSupport
      ((φ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) :=
    hφs.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hcompact
  simpa only [φ] using (hconv.memLp_of_hasCompactSupport hs :
    MemLp ((φ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u)
      2 volume)

/-- Both concrete normalized convolutions of the actual whole-line cutoff
graph pair belong to the correct Bochner `L²` spaces, for every common
kernel index. -/
theorem heatWeakTimeGraph_concreteMollifiers_memLp_internal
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
      ∀ m : ℕ,
        MemLp
          (((heatTimeUnitMollifierInternal m).normed volume)
            ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
              (fun t => (χ t) • F t)) 2 volume ∧
        MemLp
          (((heatTimeUnitMollifierInternal m).normed volume)
            ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
              (fun t => (χ t) • D t + (deriv χ t) • H t))
          2 volume := by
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
  exact ⟨χ, H, hχone, fun m =>
    ⟨heatTimeUnitMollifier_convolution_memLp_internal _ hχF hχFcompact m,
     heatTimeUnitMollifier_convolution_memLp_internal _ hW hWcompact m⟩⟩

end SpaceTimeOptimality.Optimality
