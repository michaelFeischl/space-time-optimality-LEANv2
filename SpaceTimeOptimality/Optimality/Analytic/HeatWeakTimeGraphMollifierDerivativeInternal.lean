module

public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakTimeGraphConcretePairL2Internal
public import Mathlib.Topology.Algebra.Group.ContinuousDiv

/-!
# Translated kernels for the weak derivative of the heat graph mollifier
-/

public section

open TopologicalSpace MeasureTheory Set
open scoped Convolution

namespace SpaceTimeOptimality.Optimality

/-- The scalar kernel appearing in the convolution at time `s` is a
whole-line compact test function. -/
noncomputable def heatTimeUnitMollifier_translateTest_internal
    (m : ℕ) (s : ℝ) :
    TestFunction (⟨(Set.univ : Set ℝ), isOpen_univ⟩ : Opens ℝ) ℝ ⊤ := by
  let ρ : ℝ → ℝ := (heatTimeUnitMollifierInternal m).normed volume
  have hρ : ContDiff ℝ (↑(⊤ : ℕ∞)) ρ :=
    (heatTimeUnitMollifierInternal m).contDiff_normed
  have hc : HasCompactSupport ρ :=
    (heatTimeUnitMollifierInternal m).hasCompactSupport_normed
  refine ⟨fun t => ρ (s - t), ?_, ?_, Set.subset_univ _⟩
  · exact hρ.comp ((contDiff_const.sub contDiff_id))
  · exact hc.comp_homeomorph (Homeomorph.subLeft s)

@[simp] theorem heatTimeUnitMollifier_translateTest_apply_internal
    (m : ℕ) (s t : ℝ) :
    heatTimeUnitMollifier_translateTest_internal m s t =
      (heatTimeUnitMollifierInternal m).normed volume (s - t) := by
  change (heatTimeUnitMollifier_translateTest_internal m s).toFun t = _
  rfl

theorem heatTimeUnitMollifier_translateTest_deriv_internal
    (m : ℕ) (s t : ℝ) :
    deriv (heatTimeUnitMollifier_translateTest_internal m s) t =
      -deriv ((heatTimeUnitMollifierInternal m).normed volume) (s - t) := by
  have hfun : (heatTimeUnitMollifier_translateTest_internal m s : ℝ → ℝ) =
      fun x => (heatTimeUnitMollifierInternal m).normed volume (s - x) := by
    funext x
    exact heatTimeUnitMollifier_translateTest_apply_internal m s x
  rw [hfun]
  exact deriv_comp_const_sub (f := (heatTimeUnitMollifierInternal m).normed volume) s t

/-- Compact-test integration by parts applied to the translated kernel.
This is the scalar distributional commutation identity before identifying
the pivot of the value convolution. -/
theorem heatTimeUnitMollifier_weakDerivative_integral_internal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U W : ℝ → E)
    (hweak : ∀ φ : TestFunction
      (⟨(Set.univ : Set ℝ), isOpen_univ⟩ : Opens ℝ) ℝ ⊤,
      (∫ t : ℝ, (φ t) • W t ∂volume) =
        -(∫ t : ℝ, (deriv φ t) • U t ∂volume))
    (m : ℕ) (s : ℝ) :
    (∫ t : ℝ,
      ((heatTimeUnitMollifierInternal m).normed volume (s - t)) • W t ∂volume) =
    ∫ t : ℝ,
      (deriv ((heatTimeUnitMollifierInternal m).normed volume) (s - t)) • U t
        ∂volume := by
  have h := hweak (heatTimeUnitMollifier_translateTest_internal m s)
  simpa only [heatTimeUnitMollifier_translateTest_apply_internal,
    heatTimeUnitMollifier_translateTest_deriv_internal,
    neg_smul, integral_neg, neg_neg] using h

/-- Convolution form of the exact translated compact-test identity. -/
theorem heatTimeUnitMollifier_weakDerivative_convolution_internal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U W : ℝ → E)
    (hweak : ∀ φ : TestFunction
      (⟨(Set.univ : Set ℝ), isOpen_univ⟩ : Opens ℝ) ℝ ⊤,
      (∫ t : ℝ, (φ t) • W t ∂volume) =
        -(∫ t : ℝ, (deriv φ t) • U t ∂volume))
    (m : ℕ) (s : ℝ) :
    (((heatTimeUnitMollifierInternal m).normed volume)
      ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] W) s =
    ((deriv ((heatTimeUnitMollifierInternal m).normed volume))
      ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] U) s := by
  rw [convolution_lsmul_swap, convolution_lsmul_swap]
  exact heatTimeUnitMollifier_weakDerivative_integral_internal U W hweak m s

/-- A continuous linear spatial map commutes with scalar-kernel convolution
of a locally integrable whole-line field. -/
theorem heatScalarConvolution_compCLM_internal
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (k : ℝ → ℝ) (hk : HasCompactSupport k) (hkcont : Continuous k)
    (u : ℝ → E) (hu : LocallyIntegrable u volume)
    (L : E →L[ℝ] F) (s : ℝ) :
    L ((k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) s) =
      (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (L ∘ u)) s := by
  have hi : Integrable
      (fun t => k t • u (s - t)) volume :=
    (hk.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hkcont hu s)
  rw [convolution_def, convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply]
  rw [← L.integral_comp_comm hi]
  congr 1
  funext t
  simp only [ContinuousLinearMap.map_smul, Function.comp_apply,
    ContinuousLinearMap.lsmul_apply]

/-- A weak derivative identity for a pivoted value field becomes the
classical derivative identity after convolution with the common smooth
kernel. The a.e. pivot equality is stated explicitly here so the theorem
can be applied to either graph carrier. -/
theorem heatTimeUnitMollifier_pivotDerivative_internal
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (V : ℝ → E) (hV : MemLp V 2 volume)
    (U W : ℝ → F) (L : E →L[ℝ] F)
    (hU : U =ᵐ[volume] L ∘ V)
    (hweak : ∀ φ : TestFunction
      (⟨(Set.univ : Set ℝ), isOpen_univ⟩ : Opens ℝ) ℝ ⊤,
      (∫ t : ℝ, (φ t) • W t ∂volume) =
        -(∫ t : ℝ, (deriv φ t) • U t ∂volume))
    (m : ℕ) (s : ℝ) :
    HasDerivAt
      (fun x => L ((((heatTimeUnitMollifierInternal m).normed volume)
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] V) x))
      ((((heatTimeUnitMollifierInternal m).normed volume)
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] W) s) s := by
  let ρ : ℝ → ℝ := (heatTimeUnitMollifierInternal m).normed volume
  have hρsmooth : ContDiff ℝ (↑(⊤ : ℕ∞)) ρ :=
    (heatTimeUnitMollifierInternal m).contDiff_normed
  have hρcompact : HasCompactSupport ρ :=
    (heatTimeUnitMollifierInternal m).hasCompactSupport_normed
  have hderivcompact : HasCompactSupport (deriv ρ) := hρcompact.deriv
  have hderivcont : Continuous (deriv ρ) :=
    hρsmooth.continuous_deriv (by simp)
  have hconvAE :
      ((deriv ρ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] U) s =
      ((deriv ρ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (L ∘ V)) s := by
    rw [convolution_lsmul_swap, convolution_lsmul_swap]
    apply integral_congr_ae
    filter_upwards [hU] with t ht
    rw [ht]
  have hconvCLM :
      ((deriv ρ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (L ∘ V)) s =
        L (((deriv ρ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] V) s) :=
    (heatScalarConvolution_compCLM_internal (deriv ρ) hderivcompact
      hderivcont V (hV.locallyIntegrable (by norm_num)) L s).symm
  have hconvW :
      (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] W) s =
        L (((deriv ρ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] V) s) := by
    rw [heatTimeUnitMollifier_weakDerivative_convolution_internal U W hweak m s,
      hconvAE, hconvCLM]
  have hd :=
    (L.hasFDerivAt).comp_hasDerivAt s
      (heatTimeUnitMollifier_convolution_hasDerivAt_internal V hV m s)
  rw [hconvW]
  simpa only [ρ, Function.comp_def] using hd

/-- The actual cutoff reflected heat graph satisfies the same-kernel
distributional convolution identity for every mollifier index and time. -/
theorem heatWeakTimeGraph_mollifierWeakConvolution_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (p : HeatWeakTimeDerivativePairsInternal n Ω tEnd) :
    let D : ℝ → SpatialH10Dual n Ω :=
      heatTimeSignedReflectedDerivativeInternal tEnd.val
        (show Lp (SpatialH10Dual n Ω) 2
          (volume.restrict (Ioo 0 tEnd.val)) from p.val.2)
    ∃ (χ : ℝ → ℝ) (H : ℝ → SpatialH10Dual n Ω),
      (∀ t ∈ Icc (0 : ℝ) tEnd.val, χ t = 1) ∧
      ∀ (m : ℕ) (s : ℝ),
        (((heatTimeUnitMollifierInternal m).normed volume)
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
            (fun t => (χ t) • D t + (deriv χ t) • H t)) s =
        ((deriv ((heatTimeUnitMollifierInternal m).normed volume))
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
            (fun t => (χ t) • H t)) s := by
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
    _hF, _hD, _hχF, _hW, _hHae, hweak⟩ :=
    heatWeakTimeGraph_cutoffWholeLineWeakDerivative_internal n Ω tEnd p
  refine ⟨χ, H, hχone, ?_⟩
  intro m s
  exact heatTimeUnitMollifier_weakDerivative_convolution_internal
    (fun t => (χ t) • H t)
    (fun t => (χ t) •
      heatTimeSignedReflectedDerivativeInternal tEnd.val
        (show Lp (SpatialH10Dual n Ω) 2
          (volume.restrict (Ioo 0 tEnd.val)) from p.val.2) t +
      (deriv χ t) • H t) hweak m s

/-- For the exact reflected heat graph, the pivot of the smooth V-valued
convolution has the classical derivative equal to the convolution of the
actual cutoff weak derivative. -/
theorem heatWeakTimeGraph_mollifierPivotDerivative_internal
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
    ∃ (χ : ℝ → ℝ) (H : ℝ → SpatialH10Dual n Ω),
      (∀ t ∈ Icc (0 : ℝ) tEnd.val, χ t = 1) ∧
      ∀ (m : ℕ) (s : ℝ),
        HasDerivAt
          (fun x =>
            (spatialGelfandPivotCLMInternal n Ω).comp
                (spatialH10ValueContinuousInternal n Ω)
              ((((heatTimeUnitMollifierInternal m).normed volume)
                ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
                  (fun t => (χ t) • F t)) x))
          ((((heatTimeUnitMollifierInternal m).normed volume)
            ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
              (fun t => (χ t) • D t + (deriv χ t) • H t)) s) s := by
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
  obtain ⟨χ, H, _hχsmooth, _hχcompact, hχsupport, hχone,
    _hF, _hD, hχF, _hW, hHae, hweak⟩ :=
    heatWeakTimeGraph_cutoffWholeLineWeakDerivative_internal n Ω tEnd p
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
  refine ⟨χ, H, hχone, ?_⟩
  intro m s
  exact heatTimeUnitMollifier_pivotDerivative_internal
    (fun t => (χ t) • F t) hχF
    (fun t => (χ t) • H t)
    (fun t => (χ t) • D t + (deriv χ t) • H t)
    P hχH hweak m s

end SpaceTimeOptimality.Optimality
