module

public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakTimeGraphCutoffInternal
public import Mathlib.Analysis.Calculus.Deriv.Support

/-!
# Whole-line support conversion for the reflected heat cutoff
-/

public section

open TopologicalSpace MeasureTheory Set Function

namespace SpaceTimeOptimality.Optimality

/-- Both the cutoff and its derivative vanish outside the enlarged local
weak-derivative interval. -/
theorem heatTimeReflectedCutoff_zero_outside_internal
    (T : ℝ) (χ : ℝ → ℝ)
    (hχ : tsupport χ ⊆ Ioo (-T) (2 * T))
    (t : ℝ) (ht : t ∉ Ioo (-T) (2 * T)) :
    χ t = 0 ∧ deriv χ t = 0 := by
  have hs : t ∉ tsupport χ := fun h => ht (hχ h)
  constructor
  · have hnot : t ∉ support χ := fun h => hs (subset_tsupport χ h)
    simpa only [mem_support, not_not] using hnot
  · exact deriv_of_notMem_tsupport hs

/-- The cutoff times any vector field has the same whole-line and local
restricted integrals, even after multiplication by an arbitrary scalar test. -/
theorem heatTimeReflectedCutoff_integral_eq_restrict_internal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (χ q : ℝ → ℝ) (F : ℝ → E)
    (hχ : tsupport χ ⊆ Ioo (-T) (2 * T)) :
    (∫ t : ℝ, q t • ((χ t) • F t) ∂volume) =
      ∫ t : ℝ, q t • ((χ t) • F t)
        ∂(volume.restrict (Ioo (-T) (2 * T))) := by
  let J := Ioo (-T) (2 * T)
  have hpoint : (fun t => q t • ((χ t) • F t)) =
      J.indicator (fun t => q t • ((χ t) • F t)) := by
    funext t
    by_cases ht : t ∈ J
    · simp [Set.indicator_of_mem ht]
    · have hz := (heatTimeReflectedCutoff_zero_outside_internal T χ hχ t ht).1
      simp [Set.indicator_of_notMem ht, hz]
  conv_lhs => rw [hpoint, integral_indicator measurableSet_Ioo]

/-- The derivative cutoff term has the same whole-line and local restricted
integrals; this is the boundary-free conversion for `χ' H`. -/
theorem heatTimeReflectedCutoff_deriv_integral_eq_restrict_internal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (χ q : ℝ → ℝ) (H : ℝ → E)
    (hχ : tsupport χ ⊆ Ioo (-T) (2 * T)) :
    (∫ t : ℝ, q t • ((deriv χ t) • H t) ∂volume) =
      ∫ t : ℝ, q t • ((deriv χ t) • H t)
        ∂(volume.restrict (Ioo (-T) (2 * T))) := by
  let J := Ioo (-T) (2 * T)
  have hpoint : (fun t => q t • ((deriv χ t) • H t)) =
      J.indicator (fun t => q t • ((deriv χ t) • H t)) := by
    funext t
    by_cases ht : t ∈ J
    · simp [Set.indicator_of_mem ht]
    · have hz := (heatTimeReflectedCutoff_zero_outside_internal T χ hχ t ht).2
      simp [Set.indicator_of_notMem ht, hz]
  conv_lhs => rw [hpoint, integral_indicator measurableSet_Ioo]

/-- A function that vanishes off the reflected open interval has identical
whole-line and restricted integrals. -/
theorem heatIntegral_eq_reflectedRestrict_of_zero_outside_internal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (F : ℝ → E)
    (hF : ∀ t ∉ Ioo (-T) (2 * T), F t = 0) :
    (∫ t : ℝ, F t ∂volume) =
      ∫ t : ℝ, F t ∂(volume.restrict (Ioo (-T) (2 * T))) := by
  let J := Ioo (-T) (2 * T)
  have hpoint : F = J.indicator F := by
    funext t
    by_cases ht : t ∈ J
    · simp [Set.indicator_of_mem ht]
    · simp [Set.indicator_of_notMem ht, hF t ht]
  conv_lhs => rw [hpoint, integral_indicator measurableSet_Ioo]

/-- The named signed reflected derivative has the actual local `L²` class,
using its proved three branch equations rather than unfolding its body. -/
theorem heatTimeSignedReflectedDerivativeInternal_memLp_local
    {E : Type*} [NormedAddCommGroup E]
    (T : ℝ) (hT : 0 < T)
    (g : Lp E 2 (volume.restrict (Ioo 0 T))) :
    MemLp (heatTimeSignedReflectedDerivativeInternal T g) 2
      (volume.restrict (Ioo (-T) (2 * T))) := by
  let f : ℝ → E := (Ioo (0 : ℝ) T).indicator g
  let R : ℝ → E := fun t => f t - f (-t) - f (2 * T - t)
  have hR : MemLp R 2 (volume.restrict (Ioo (-T) (2 * T))) :=
    (heatIntervalL2_signedEndpointReflections_memLp_internal T g).mono_measure
      Measure.restrict_le_self
  have hDR : heatTimeSignedReflectedDerivativeInternal T g =ᵐ[
      volume.restrict (Ioo (-T) (2 * T))] R := by
    apply (ae_restrict_iff' measurableSet_Ioo).2
    filter_upwards [(volume : Measure ℝ).ae_ne 0,
      (volume : Measure ℝ).ae_ne T] with t hn0 hnT ht
    by_cases ht0 : t < 0
    · have htl : t ∈ Ioo (-T) 0 := ⟨ht.1, ht0⟩
      have hnot_t : t ∉ Ioo (0 : ℝ) T := by
        intro h
        linarith [ht0, h.1]
      have hmem_l : -t ∈ Ioo (0 : ℝ) T :=
        ⟨by linarith [ht0], by linarith [ht.1]⟩
      have hnot_r : 2 * T - t ∉ Ioo (0 : ℝ) T := by
        intro h
        linarith [ht0, h.2, hT]
      rw [heatTimeSignedReflectedDerivativeInternal_eq_left T hT g t htl]
      simp only [R, f, Set.indicator_of_notMem hnot_t,
        Set.indicator_of_mem hmem_l, Set.indicator_of_notMem hnot_r]
      abel
    · by_cases htT : t < T
      · have hpos : 0 < t := lt_of_le_of_ne (le_of_not_gt ht0) (Ne.symm hn0)
        have htm : t ∈ Ioo (0 : ℝ) T := ⟨hpos, htT⟩
        have hnot_l : -t ∉ Ioo (0 : ℝ) T := by
          intro h
          linarith [hpos, h.1]
        have hnot_r : 2 * T - t ∉ Ioo (0 : ℝ) T := by
          intro h
          linarith [htT, h.2]
        rw [heatTimeSignedReflectedDerivativeInternal_eq_middle T hT g t htm]
        simp only [R, f, Set.indicator_of_mem htm,
          Set.indicator_of_notMem hnot_l, Set.indicator_of_notMem hnot_r]
        abel
      · have hTlt : T < t := lt_of_le_of_ne (le_of_not_gt htT) (Ne.symm hnT)
        have htr : t ∈ Ioo T (2 * T) := ⟨hTlt, ht.2⟩
        have hnot_t : t ∉ Ioo (0 : ℝ) T := by
          intro h
          linarith [hTlt, h.2]
        have hnot_l : -t ∉ Ioo (0 : ℝ) T := by
          intro h
          linarith [hTlt, h.1, hT]
        have hmem_r : 2 * T - t ∈ Ioo (0 : ℝ) T :=
          ⟨by linarith [ht.2], by linarith [hTlt]⟩
        rw [heatTimeSignedReflectedDerivativeInternal_eq_right T hT g t htr]
        simp only [R, f, Set.indicator_of_notMem hnot_t,
          Set.indicator_of_notMem hnot_l, Set.indicator_of_mem hmem_r]
        abel
  exact hR.ae_eq hDR.symm

/-- The whole-line cutoff product rule for an already established local
compact-test weak derivative. The separate graph theorem must derive these
generic integrability inputs from its actual reflected L² pair. -/
theorem heatCutoffWeakIBP_whole_internal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (T : ℝ) (H D : ℝ → E)
    (hH : Integrable H (volume.restrict (Ioo (-T) (2 * T))))
    (hD : Integrable D (volume.restrict (Ioo (-T) (2 * T))))
    (hweak : ∀ ψ : TestFunction
      (⟨Ioo (-T) (2 * T), isOpen_Ioo⟩ : Opens ℝ) ℝ ⊤,
      (∫ t : ℝ, (ψ t) • D t
        ∂(volume.restrict (Ioo (-T) (2 * T)))) =
        -(∫ t : ℝ, (deriv ψ t) • H t
          ∂(volume.restrict (Ioo (-T) (2 * T)))))
    (χ : ℝ → ℝ) (hχsmooth : ContDiff ℝ (↑(⊤ : ℕ∞)) χ)
    (hχcompact : HasCompactSupport χ)
    (hχsupport : tsupport χ ⊆ Ioo (-T) (2 * T))
    (φ : TestFunction (⟨(Set.univ : Set ℝ), isOpen_univ⟩ : Opens ℝ) ℝ ⊤) :
    (∫ t : ℝ,
      (φ t) • ((χ t) • D t + (deriv χ t) • H t) ∂volume) =
      -(∫ t : ℝ, (deriv φ t) • ((χ t) • H t) ∂volume) := by
  let μ : Measure ℝ := volume.restrict (Ioo (-T) (2 * T))
  let ψ : TestFunction (⟨Ioo (-T) (2 * T), isOpen_Ioo⟩ : Opens ℝ) ℝ ⊤ :=
    ⟨fun t => χ t * φ t, hχsmooth.mul φ.contDiff,
      hχcompact.mul_right,
      tsupport_mul_subset_left.trans hχsupport⟩
  have hχc : Continuous χ := hχsmooth.continuous
  have hχ'c : Continuous (deriv χ) := hχsmooth.continuous_deriv (by simp)
  have hφ'c : Continuous (deriv φ) := φ.contDiff.continuous_deriv (by simp)
  have hA : Integrable (fun t => (φ t) • ((χ t) • D t)) μ := by
    simpa only [smul_smul, Pi.mul_apply, mul_comm (φ _)] using
      hD.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
        (φ.continuous.mul hχc) φ.hasCompactSupport.mul_right
  have hB : Integrable (fun t => (φ t) • ((deriv χ t) • H t)) μ := by
    simpa only [smul_smul, Pi.mul_apply] using
      hH.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
        (φ.continuous.mul hχ'c) φ.hasCompactSupport.mul_right
  have hC : Integrable (fun t => (deriv φ t) • ((χ t) • H t)) μ := by
    simpa only [smul_smul, Pi.mul_apply] using
      hH.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
        (hφ'c.mul hχc) φ.hasCompactSupport.deriv.mul_right
  have hψeq :
      (∫ t : ℝ, (φ t) • ((χ t) • D t) ∂μ) =
        -((∫ t : ℝ, (φ t) • ((deriv χ t) • H t) ∂μ) +
          (∫ t : ℝ, (deriv φ t) • ((χ t) • H t) ∂μ)) := by
    have hw := hweak ψ
    have hleft :
        (∫ t : ℝ, (ψ t) • D t ∂μ) =
          ∫ t : ℝ, (φ t) • ((χ t) • D t) ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun t => by
        change (χ t * φ t) • D t = φ t • (χ t • D t)
        rw [smul_smul, mul_comm]
    have hright :
        (∫ t : ℝ, (deriv ψ t) • H t ∂μ) =
          (∫ t : ℝ, (φ t) • ((deriv χ t) • H t) ∂μ) +
            (∫ t : ℝ, (deriv φ t) • ((χ t) • H t) ∂μ) := by
      have hpoint (t : ℝ) :
          (deriv ψ t) • H t =
            (φ t) • ((deriv χ t) • H t) +
              (deriv φ t) • ((χ t) • H t) := by
        have hderiv : deriv ψ t = deriv χ t * φ t + χ t * deriv φ t := by
          change deriv (fun s => χ s * φ s) t = _
          exact deriv_fun_mul (hχsmooth.differentiable (by simp) t)
            (φ.contDiff.differentiable (by simp) t)
        rw [hderiv, add_smul, smul_smul, smul_smul]
        congr 1
        · rw [mul_comm (deriv χ t) (φ t)]
        · rw [mul_comm (χ t) (deriv φ t)]
      calc
        (∫ t : ℝ, (deriv ψ t) • H t ∂μ) =
            ∫ t : ℝ,
              ((φ t) • ((deriv χ t) • H t) +
                (deriv φ t) • ((χ t) • H t)) ∂μ :=
          integral_congr_ae (Filter.Eventually.of_forall hpoint)
        _ = _ := integral_add hB hC
    rw [hleft, hright] at hw
    exact hw
  have hlocal :
      (∫ t : ℝ,
        (φ t) • ((χ t) • D t + (deriv χ t) • H t) ∂μ) =
        -(∫ t : ℝ, (deriv φ t) • ((χ t) • H t) ∂μ) := by
    simp only [smul_add]
    rw [integral_add hA hB]
    rw [hψeq]
    abel
  rw [heatIntegral_eq_reflectedRestrict_of_zero_outside_internal T
      (fun t => (φ t) • ((χ t) • D t + (deriv χ t) • H t))]
  · rw [heatIntegral_eq_reflectedRestrict_of_zero_outside_internal T
      (fun t => (deriv φ t) • ((χ t) • H t))]
    · exact hlocal
    · intro t ht
      have hz := heatTimeReflectedCutoff_zero_outside_internal T χ hχsupport t ht
      simp [hz.1]
  · intro t ht
    have hz := heatTimeReflectedCutoff_zero_outside_internal T χ hχsupport t ht
    simp [hz.1, hz.2]

/-- Every exact reflected graph pair admits one smooth cutoff that equals one
on the original interval and satisfies the whole-line compact-test weak
derivative identity with the genuine product term `χ' H`. -/
theorem heatWeakTimeGraph_cutoffWholeLineWeakDerivative_internal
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
      ContDiff ℝ (↑(⊤ : ℕ∞)) χ ∧
      HasCompactSupport χ ∧
      tsupport χ ⊆ Ioo (-tEnd.val) (2 * tEnd.val) ∧
      (∀ t ∈ Icc (0 : ℝ) tEnd.val, χ t = 1) ∧
      MemLp F 2 volume ∧
      MemLp D 2 (volume.restrict (Ioo (-tEnd.val) (2 * tEnd.val))) ∧
      MemLp (fun t => (χ t) • F t) 2 volume ∧
      MemLp (fun t => (χ t) • D t + (deriv χ t) • H t) 2 volume ∧
      H =ᵐ[volume.restrict (Ioo (-tEnd.val) (2 * tEnd.val))]
        (fun t => spatialGelfandPivotCLMInternal n Ω
          (spatialH10ValueContinuousInternal n Ω (F t))) ∧
      (∀ φ : TestFunction
        (⟨(Set.univ : Set ℝ), isOpen_univ⟩ : Opens ℝ) ℝ ⊤,
        (∫ t : ℝ,
          (φ t) • ((χ t) • D t + (deriv χ t) • H t) ∂volume) =
          -(∫ t : ℝ, (deriv φ t) • ((χ t) • H t) ∂volume)) := by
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
  have hFmem : MemLp F 2 volume := by
    simpa only [F, f] using
      heatWeakTimeGraphValue_endpointReflections_memLp_internal n Ω tEnd p
  have hDmem : MemLp D 2
      (volume.restrict (Ioo (-tEnd.val) (2 * tEnd.val))) := by
    simpa only [D] using heatTimeSignedReflectedDerivativeInternal_memLp_local
      tEnd.val tEnd.property
      (show Lp (SpatialH10Dual n Ω) 2
        (volume.restrict (Ioo 0 tEnd.val)) from p.val.2)
  obtain ⟨H, hHae, hweak⟩ :=
    heatWeakTimeGraph_reflectedLocalWeakDerivative_internal n Ω tEnd p
  have hHae' : H =ᵐ[volume.restrict (Ioo (-tEnd.val) (2 * tEnd.val))]
      (fun t => spatialGelfandPivotCLMInternal n Ω
        (spatialH10ValueContinuousInternal n Ω (F t))) := by
    simpa only [F, f] using hHae
  have hPivotMem : MemLp
      (fun t => spatialGelfandPivotCLMInternal n Ω
        (spatialH10ValueContinuousInternal n Ω (F t))) 2 volume :=
    (hFmem.continuousLinearMap_comp
      (spatialH10ValueContinuousInternal n Ω)).continuousLinearMap_comp
      (spatialGelfandPivotCLMInternal n Ω)
  have hHmem : MemLp H 2
      (volume.restrict (Ioo (-tEnd.val) (2 * tEnd.val))) :=
    (hPivotMem.mono_measure Measure.restrict_le_self).ae_eq hHae'.symm
  have hHInt : Integrable H
      (volume.restrict (Ioo (-tEnd.val) (2 * tEnd.val))) :=
    hHmem.integrable (by norm_num)
  have hDInt : Integrable D
      (volume.restrict (Ioo (-tEnd.val) (2 * tEnd.val))) :=
    hDmem.integrable (by norm_num)
  obtain ⟨χ, hχsmooth, hχcompact, hχsupport, hχone⟩ :=
    heatTimeReflectedSmoothCutoff_exists_internal tEnd.val tEnd.property
  have hχmem : MemLp χ (⊤ : ENNReal) volume :=
    hχsmooth.continuous.memLp_of_hasCompactSupport hχcompact
  have hχ'mem : MemLp (deriv χ) (⊤ : ENNReal) volume :=
    (hχsmooth.continuous_deriv (by simp)).memLp_of_hasCompactSupport
      hχcompact.deriv
  have hχFmem : MemLp (fun t => (χ t) • F t) 2 volume :=
    hχmem.smul hFmem
  have hχDmem : MemLp (fun t => (χ t) • D t) 2
      (volume.restrict (Ioo (-tEnd.val) (2 * tEnd.val))) :=
    (hχmem.mono_measure Measure.restrict_le_self).smul hDmem
  have hχ'Hmem : MemLp (fun t => (deriv χ t) • H t) 2
      (volume.restrict (Ioo (-tEnd.val) (2 * tEnd.val))) :=
    (hχ'mem.mono_measure Measure.restrict_le_self).smul hHmem
  have hχDplusmem : MemLp
      (fun t => (χ t) • D t + (deriv χ t) • H t) 2 volume := by
    have hlocal : MemLp
        (fun t => (χ t) • D t + (deriv χ t) • H t) 2
        (volume.restrict (Ioo (-tEnd.val) (2 * tEnd.val))) :=
      hχDmem.add hχ'Hmem
    have hind :=
      (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).2 hlocal
    have hpoint :
        (Ioo (-tEnd.val) (2 * tEnd.val)).indicator
          (fun t => (χ t) • D t + (deriv χ t) • H t) =
        (fun t => (χ t) • D t + (deriv χ t) • H t) := by
      funext t
      by_cases ht : t ∈ Ioo (-tEnd.val) (2 * tEnd.val)
      · simp [Set.indicator_of_mem ht]
      · have hz := heatTimeReflectedCutoff_zero_outside_internal
          tEnd.val χ hχsupport t ht
        simp [Set.indicator_of_notMem ht, hz.1, hz.2]
    simpa only [hpoint] using hind
  refine ⟨χ, H, hχsmooth, hχcompact, hχsupport, hχone,
    hFmem, hDmem, hχFmem, hχDplusmem, hHae', ?_⟩
  intro φ
  apply heatCutoffWeakIBP_whole_internal tEnd.val H D hHInt hDInt
    _ χ hχsmooth hχcompact hχsupport φ
  intro ψ
  simpa only [D] using hweak ψ

end SpaceTimeOptimality.Optimality
