module

public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakTimeDerivativeInternal
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- Scalar evaluation of dual-valued test integrals determines each full Bochner integral. -/
theorem heatDualVectorIntegral_eq_of_scalar_tests_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (f g : Lp (SpatialH10Dual n Ω) 2
      (volume.restrict (Set.Ioo 0 tEnd.val)))
    (h : ∀ φ : TestFunction
      (⟨Set.Ioo 0 tEnd.val, isOpen_Ioo⟩ : Opens ℝ) ℝ ⊤,
      ∀ v : SpatialH10 n Ω,
        (∫ t : ℝ, (φ t) *
          (show SpatialH10 n Ω →L[ℝ] ℝ from f t) v
          ∂(volume.restrict (Set.Ioo 0 tEnd.val))) =
        (∫ t : ℝ, (φ t) *
          (show SpatialH10 n Ω →L[ℝ] ℝ from g t) v
          ∂(volume.restrict (Set.Ioo 0 tEnd.val))))
    (φ : TestFunction
      (⟨Set.Ioo 0 tEnd.val, isOpen_Ioo⟩ : Opens ℝ) ℝ ⊤) :
    (∫ t : ℝ, (φ t) • f t
      ∂(volume.restrict (Set.Ioo 0 tEnd.val))) =
    (∫ t : ℝ, (φ t) • g t
      ∂(volume.restrict (Set.Ioo 0 tEnd.val))) := by
  letI : NormedAddCommGroup (SpatialH10Dual n Ω) := by
    unfold SpatialH10Dual
    infer_instance
  letI : NormedSpace ℝ (SpatialH10Dual n Ω) := by
    unfold SpatialH10Dual
    infer_instance
  let μ : Measure ℝ := volume.restrict (Set.Ioo 0 tEnd.val)
  have hfLocal : LocallyIntegrable (f : ℝ → SpatialH10Dual n Ω) μ :=
    (Lp.memLp f).locallyIntegrable (by norm_num)
  have hgLocal : LocallyIntegrable (g : ℝ → SpatialH10Dual n Ω) μ :=
    (Lp.memLp g).locallyIntegrable (by norm_num)
  have hfInt : Integrable (fun t : ℝ => (φ t) • f t) μ :=
    hfLocal.integrable_smul_left_of_hasCompactSupport φ.continuous φ.hasCompactSupport
  have hgInt : Integrable (fun t : ℝ => (φ t) • g t) μ :=
    hgLocal.integrable_smul_left_of_hasCompactSupport φ.continuous φ.hasCompactSupport
  apply ContinuousLinearMap.ext
  intro v
  have hfEval := ContinuousLinearMap.integral_apply hfInt v
  have hgEval := ContinuousLinearMap.integral_apply hgInt v
  have hfPoint (t : ℝ) :
      (show SpatialH10 n Ω →L[ℝ] ℝ from (φ t) • f t) v =
        (φ t) * (show SpatialH10 n Ω →L[ℝ] ℝ from f t) v := by
    change ((φ t) • (show SpatialH10 n Ω →L[ℝ] ℝ from f t)) v = _
    rfl
  have hgPoint (t : ℝ) :
      (show SpatialH10 n Ω →L[ℝ] ℝ from (φ t) • g t) v =
        (φ t) * (show SpatialH10 n Ω →L[ℝ] ℝ from g t) v := by
    change ((φ t) • (show SpatialH10 n Ω →L[ℝ] ℝ from g t)) v = _
    rfl
  calc
    (show SpatialH10 n Ω →L[ℝ] ℝ from
      ∫ t : ℝ, (φ t) • f t ∂μ) v =
        ∫ t : ℝ, ((show SpatialH10 n Ω →L[ℝ] ℝ from (φ t) • f t) v) ∂μ := hfEval
    _ = ∫ t : ℝ,
          ((show SpatialH10 n Ω →L[ℝ] ℝ from (φ t) • g t) v) ∂μ := by
      simpa only [μ, hfPoint, hgPoint] using h φ v
    _ = (show SpatialH10 n Ω →L[ℝ] ℝ from
      ∫ t : ℝ, (φ t) • g t ∂μ) v := hgEval.symm

/-- Vector-valued compactly supported tests separate the actual restricted-time dual L² classes. -/
theorem heatDualLp_eq_of_vector_test_integrals_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (f g : Lp (SpatialH10Dual n Ω) 2
      (volume.restrict (Set.Ioo 0 tEnd.val)))
    (h : ∀ φ : TestFunction
      (⟨Set.Ioo 0 tEnd.val, isOpen_Ioo⟩ : Opens ℝ) ℝ ⊤,
      (∫ t : ℝ, (φ t) • f t
        ∂(volume.restrict (Set.Ioo 0 tEnd.val))) =
      (∫ t : ℝ, (φ t) • g t
        ∂(volume.restrict (Set.Ioo 0 tEnd.val)))) : f = g := by
  letI : CompleteSpace (SpatialH10Dual n Ω) := by
    unfold SpatialH10Dual
    infer_instance
  let μ : Measure ℝ := volume.restrict (Set.Ioo 0 tEnd.val)
  have hfLocal : LocallyIntegrable (f : ℝ → SpatialH10Dual n Ω) μ :=
    (Lp.memLp f).locallyIntegrable (by norm_num)
  have hgLocal : LocallyIntegrable (g : ℝ → SpatialH10Dual n Ω) μ :=
    (Lp.memLp g).locallyIntegrable (by norm_num)
  have hzero : ∀ᵐ t ∂μ, t ∈ Set.Ioo 0 tEnd.val → f t - g t = 0 := by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hfLocal.sub hgLocal).locallyIntegrableOn _)
    intro q hqdiff hqcompact hqsupp
    let φ : TestFunction
      (⟨Set.Ioo 0 tEnd.val, isOpen_Ioo⟩ : Opens ℝ) ℝ ⊤ :=
      ⟨q, hqdiff, hqcompact, hqsupp⟩
    have hfi : Integrable (fun t : ℝ => (φ t) • f t) μ :=
      hfLocal.integrable_smul_left_of_hasCompactSupport φ.continuous φ.hasCompactSupport
    have hgi : Integrable (fun t : ℝ => (φ t) • g t) μ :=
      hgLocal.integrable_smul_left_of_hasCompactSupport φ.continuous φ.hasCompactSupport
    calc
      (∫ t : ℝ, q t • (f t - g t) ∂μ) =
          ∫ t : ℝ, ((φ t) • f t) - ((φ t) • g t) ∂μ := by
        congr 1
        funext t
        exact smul_sub (φ t) (f t) (g t)
      _ = (∫ t : ℝ, (φ t) • f t ∂μ) -
          (∫ t : ℝ, (φ t) • g t ∂μ) := integral_sub hfi hgi
      _ = 0 := sub_eq_zero.mpr (h φ)
  have hmem : ∀ᵐ t ∂μ, t ∈ Set.Ioo 0 tEnd.val :=
    self_mem_ae_restrict measurableSet_Ioo
  apply Lp.ext
  filter_upwards [hzero, hmem] with t ht hm
  exact sub_eq_zero.mp (ht hm)

/-- Pairing with a supported scalar test times a spatial value is exactly the scalarized Bochner integral. -/
theorem heatPairing_testVector_eq_integral_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (du : HeatTimeL2VDual n Ω tEnd)
    (φ : TestFunction
      (⟨Set.Ioo 0 tEnd.val, isOpen_Ioo⟩ : Opens ℝ) ℝ ⊤)
    (v : SpatialH10 n Ω) :
    heatTimeDualPairingInternal n Ω tEnd du
      (heatTimeTestVectorInternal n Ω tEnd φ φ.continuous φ.hasCompactSupport v) =
      ∫ t : ℝ, (φ t) *
        (show SpatialH10 n Ω →L[ℝ] ℝ from
          (show Lp (SpatialH10Dual n Ω) 2
            (volume.restrict (Set.Ioo 0 tEnd.val)) from du) t) v
        ∂(volume.restrict (Set.Ioo 0 tEnd.val)) := by
  rw [heatTimeDualPairingInternal_eq_integral]
  apply integral_congr_ae
  filter_upwards [heatTimeTestVectorInternal_ae n Ω tEnd φ
    φ.continuous φ.hasCompactSupport v] with t ht
  rw [heatTimeDualPairingIntegrandInternal_apply]
  rw [ht]
  let L : SpatialH10 n Ω →L[ℝ] ℝ :=
    (show SpatialH10 n Ω →L[ℝ] ℝ from
      (show Lp (SpatialH10Dual n Ω) 2
        (volume.restrict (Set.Ioo 0 tEnd.val)) from du) t)
  change L ((φ t) • v) = (φ t) * L v
  rw [map_smul]
  rfl

/-- The weak time derivative in the `L²(V*)` carrier is unique on the full source domain. -/
theorem hasHeatWeakTimeDerivativeInternal_unique
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (u : HeatTimeL2V n Ω tEnd)
    (du₁ du₂ : HeatTimeL2VDual n Ω tEnd)
    (h₁ : HasHeatWeakTimeDerivativeInternal n Ω tEnd u du₁)
    (h₂ : HasHeatWeakTimeDerivativeInternal n Ω tEnd u du₂) :
    du₁ = du₂ := by
  let f : Lp (SpatialH10Dual n Ω) 2
      (volume.restrict (Set.Ioo 0 tEnd.val)) := du₁
  let g : Lp (SpatialH10Dual n Ω) 2
      (volume.restrict (Set.Ioo 0 tEnd.val)) := du₂
  have hscalar : ∀ φ : TestFunction
      (⟨Set.Ioo 0 tEnd.val, isOpen_Ioo⟩ : Opens ℝ) ℝ ⊤,
      ∀ v : SpatialH10 n Ω,
        (∫ t : ℝ, (φ t) *
          (show SpatialH10 n Ω →L[ℝ] ℝ from f t) v
          ∂(volume.restrict (Set.Ioo 0 tEnd.val))) =
        (∫ t : ℝ, (φ t) *
          (show SpatialH10 n Ω →L[ℝ] ℝ from g t) v
          ∂(volume.restrict (Set.Ioo 0 tEnd.val))) := by
    intro φ v
    calc
      (∫ t : ℝ, (φ t) *
          (show SpatialH10 n Ω →L[ℝ] ℝ from f t) v
          ∂(volume.restrict (Set.Ioo 0 tEnd.val))) =
        heatTimeDualPairingInternal n Ω tEnd du₁
          (heatTimeTestVectorInternal n Ω tEnd φ φ.continuous φ.hasCompactSupport v) :=
        (heatPairing_testVector_eq_integral_internal n Ω tEnd du₁ φ v).symm
      _ = heatTimeDualPairingInternal n Ω tEnd du₂
          (heatTimeTestVectorInternal n Ω tEnd φ φ.continuous φ.hasCompactSupport v) :=
        hasHeatWeakTimeDerivativeInternal_pairing_eq n Ω tEnd u du₁ du₂ h₁ h₂ φ v
      _ = (∫ t : ℝ, (φ t) *
          (show SpatialH10 n Ω →L[ℝ] ℝ from g t) v
          ∂(volume.restrict (Set.Ioo 0 tEnd.val))) :=
        heatPairing_testVector_eq_integral_internal n Ω tEnd du₂ φ v
  have hvector (φ : TestFunction
      (⟨Set.Ioo 0 tEnd.val, isOpen_Ioo⟩ : Opens ℝ) ℝ ⊤) :=
    heatDualVectorIntegral_eq_of_scalar_tests_internal n Ω tEnd f g hscalar φ
  have hfg := heatDualLp_eq_of_vector_test_integrals_internal n Ω tEnd f g hvector
  exact hfg

end SpaceTimeOptimality.Optimality
