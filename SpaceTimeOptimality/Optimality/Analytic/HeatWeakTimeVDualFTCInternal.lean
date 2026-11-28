module

public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakTimeDerivativeInternal
import SpaceTimeOptimality.Optimality.Analytic.HeatWeakDerivativeUniquenessBridge
import SpaceTimeOptimality.Optimality.Analytic.HeatBochnerPrimitiveIBPInternal
import SpaceTimeOptimality.Optimality.Analytic.HeatZeroWeakDerivativeConstantInternal
import Mathlib.MeasureTheory.Integral.DominatedConvergence

public section

open TopologicalSpace MeasureTheory Set
open scoped Interval

namespace SpaceTimeOptimality.Optimality

private theorem heatPairing_smoothTestVector_eq_integral_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (du : HeatTimeL2VDual n Ω tEnd)
    (q : ℝ → ℝ) (hq : Continuous q) (hc : HasCompactSupport q)
    (v : SpatialH10 n Ω) :
    heatTimeDualPairingInternal n Ω tEnd du
      (heatTimeTestVectorInternal n Ω tEnd q hq hc v) =
      ∫ t : ℝ, q t *
        (show SpatialH10 n Ω →L[ℝ] ℝ from
          (show Lp (SpatialH10Dual n Ω) 2
            (volume.restrict (Ioo 0 tEnd.val)) from du) t) v
        ∂(volume.restrict (Ioo 0 tEnd.val)) := by
  rw [heatTimeDualPairingInternal_eq_integral]
  apply integral_congr_ae
  filter_upwards [heatTimeTestVectorInternal_ae n Ω tEnd q hq hc v] with t ht
  rw [heatTimeDualPairingIntegrandInternal_apply, ht]
  let L : SpatialH10 n Ω →L[ℝ] ℝ :=
    (show SpatialH10 n Ω →L[ℝ] ℝ from
      (show Lp (SpatialH10Dual n Ω) 2
        (volume.restrict (Ioo 0 tEnd.val)) from du) t)
  change L ((q t) • v) = (q t) * L v
  rw [map_smul]
  rfl

private theorem heatWeakTimeDerivative_vectorIBP_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (u : HeatTimeL2V n Ω tEnd) (du : HeatTimeL2VDual n Ω tEnd)
    (hweak : HasHeatWeakTimeDerivativeInternal n Ω tEnd u du)
    (φ : TestFunction (⟨Ioo 0 tEnd.val, isOpen_Ioo⟩ : Opens ℝ) ℝ ⊤) :
    (∫ t : ℝ, (φ t) •
      ((show Lp (SpatialH10Dual n Ω) 2
        (volume.restrict (Ioo 0 tEnd.val)) from du) t)
      ∂(volume.restrict (Ioo 0 tEnd.val))) =
    -(∫ t : ℝ, (deriv φ t) •
      ((show Lp (SpatialH10Dual n Ω) 2
        (volume.restrict (Ioo 0 tEnd.val)) from
          heatTimePivotLpInternal n Ω tEnd u) t)
      ∂(volume.restrict (Ioo 0 tEnd.val))) := by
  letI : NormedAddCommGroup (SpatialH10Dual n Ω) := by
    unfold SpatialH10Dual
    infer_instance
  letI : NormedSpace ℝ (SpatialH10Dual n Ω) := by
    unfold SpatialH10Dual
    infer_instance
  let μ : Measure ℝ := volume.restrict (Ioo 0 tEnd.val)
  let d : Lp (SpatialH10Dual n Ω) 2 μ := du
  let p : Lp (SpatialH10Dual n Ω) 2 μ := heatTimePivotLpInternal n Ω tEnd u
  have hdLocal : LocallyIntegrable (d : ℝ → SpatialH10Dual n Ω) μ :=
    (Lp.memLp d).locallyIntegrable (by norm_num)
  have hpLocal : LocallyIntegrable (p : ℝ → SpatialH10Dual n Ω) μ :=
    (Lp.memLp p).locallyIntegrable (by norm_num)
  have hdInt : Integrable (fun t : ℝ => (φ t) • d t) μ :=
    hdLocal.integrable_smul_left_of_hasCompactSupport φ.continuous φ.hasCompactSupport
  have hpInt : Integrable (fun t : ℝ => (deriv φ t) • p t) μ :=
    hpLocal.integrable_smul_left_of_hasCompactSupport
      (φ.contDiff.continuous_deriv (by simp)) φ.hasCompactSupport.deriv
  apply ContinuousLinearMap.ext
  intro v
  have hs :=
    ((hasHeatWeakTimeDerivativeInternal_iff_integrals n Ω tEnd u du).mp hweak) φ v
  rw [← heatTimeDualPairingInternal_eq_integral] at hs
  rw [← heatTimeDualPairingInternal_eq_integral] at hs
  rw [heatPairing_smoothTestVector_eq_integral_internal n Ω tEnd du φ
      φ.continuous φ.hasCompactSupport v] at hs
  rw [heatPairing_smoothTestVector_eq_integral_internal n Ω tEnd
      (heatTimePivotLpInternal n Ω tEnd u) (deriv φ)
      (φ.contDiff.continuous_deriv (by simp)) φ.hasCompactSupport.deriv v] at hs
  change (show SpatialH10 n Ω →L[ℝ] ℝ from
    ∫ t : ℝ, (φ t) • d t ∂μ) v =
    (show SpatialH10 n Ω →L[ℝ] ℝ from
      -(∫ t : ℝ, (deriv φ t) • p t ∂μ)) v
  have hleft :
      (show SpatialH10 n Ω →L[ℝ] ℝ from
        ∫ t : ℝ, (φ t) • d t ∂μ) v =
      ∫ t : ℝ, (φ t) * (show SpatialH10 n Ω →L[ℝ] ℝ from d t) v ∂μ := by
    rw [ContinuousLinearMap.integral_apply hdInt v]
    congr 1
  have hright :
      (show SpatialH10 n Ω →L[ℝ] ℝ from
        ∫ t : ℝ, (deriv φ t) • p t ∂μ) v =
      ∫ t : ℝ, (deriv φ t) * (show SpatialH10 n Ω →L[ℝ] ℝ from p t) v ∂μ := by
    rw [ContinuousLinearMap.integral_apply hpInt v]
    congr 1
  change (show SpatialH10 n Ω →L[ℝ] ℝ from
    ∫ t : ℝ, (φ t) • d t ∂μ) v =
    -((show SpatialH10 n Ω →L[ℝ] ℝ from
      ∫ t : ℝ, (deriv φ t) • p t ∂μ) v)
  rw [hleft, hright]
  exact hs

/-- Every exact weak-time value/derivative pair has a continuous V*-valued
representative on the closed time interval, with increments given by its actual
Bochner derivative class. -/
theorem heatWeakTimeVDualFTCInternal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (u : HeatTimeL2V n Ω tEnd) (du : HeatTimeL2VDual n Ω tEnd)
    (hweak : HasHeatWeakTimeDerivativeInternal n Ω tEnd u du) :
    ∃ G : ℝ → SpatialH10Dual n Ω,
      ContinuousOn G (Icc 0 tEnd.val) ∧
      (G =ᵐ[volume.restrict (Ioo 0 tEnd.val)]
        (show Lp (SpatialH10Dual n Ω) 2
          (volume.restrict (Ioo 0 tEnd.val)) from
            heatTimePivotLpInternal n Ω tEnd u)) ∧
      ∀ s ∈ Icc (0 : ℝ) tEnd.val, ∀ t ∈ Icc (0 : ℝ) tEnd.val,
        G t - G s = ∫ x in s..t,
          ((show Lp (SpatialH10Dual n Ω) 2
            (volume.restrict (Ioo 0 tEnd.val)) from du) x) := by
  letI : NormedAddCommGroup (SpatialH10Dual n Ω) := by
    unfold SpatialH10Dual
    infer_instance
  letI : NormedSpace ℝ (SpatialH10Dual n Ω) := by
    unfold SpatialH10Dual
    infer_instance
  letI : CompleteSpace (SpatialH10Dual n Ω) := by
    unfold SpatialH10Dual
    infer_instance
  let μ : Measure ℝ := volume.restrict (Ioo 0 tEnd.val)
  let d : Lp (SpatialH10Dual n Ω) 2 μ := du
  let p : Lp (SpatialH10Dual n Ω) 2 μ := heatTimePivotLpInternal n Ω tEnd u
  let F : ℝ → SpatialH10Dual n Ω := fun t => ∫ s in (0 : ℝ)..t, d s
  have hdInt : Integrable (d : ℝ → SpatialH10Dual n Ω) μ :=
    (Lp.memLp d).integrable (by norm_num)
  have hpInt : Integrable (p : ℝ → SpatialH10Dual n Ω) μ :=
    (Lp.memLp p).integrable (by norm_num)
  have hi : IntervalIntegrable (d : ℝ → SpatialH10Dual n Ω)
      volume 0 tEnd.val := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le tEnd.property.le).2
    exact hdInt
  have hFc : ContinuousOn F (Icc 0 tEnd.val) := by
    simpa only [F, uIcc_of_le tEnd.property.le] using
      intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  have hFInt : Integrable F μ :=
    (hFc.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hwInt : Integrable (fun t => p t - F t) μ := hpInt.sub hFInt
  have hzero (φ : TestFunction
      (⟨Ioo 0 tEnd.val, isOpen_Ioo⟩ : Opens ℝ) ℝ ⊤) :
      (∫ t : ℝ, (deriv φ t) • (p t - F t) ∂μ) = 0 := by
    have hc : Continuous (deriv φ) := φ.contDiff.continuous_deriv (by simp)
    have hs : HasCompactSupport (deriv φ) := φ.hasCompactSupport.deriv
    have hpi : Integrable (fun t : ℝ => (deriv φ t) • p t) μ :=
      hpInt.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hc hs
    have hfi : Integrable (fun t : ℝ => (deriv φ t) • F t) μ :=
      hFInt.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hc hs
    have hweakVec := heatWeakTimeDerivative_vectorIBP_internal
      n Ω tEnd u du hweak φ
    have hprim := heatBochnerPrimitiveIBPInternal 0 tEnd.val tEnd.property d φ
    have hweakV :
        (∫ t : ℝ, (φ t) • d t ∂μ) =
        -(∫ t : ℝ, (deriv φ t) • p t ∂μ) := by
      simpa only [μ, d, p] using hweakVec
    have hprimV :
        (∫ t : ℝ, (deriv φ t) • F t ∂μ) =
        -(∫ t : ℝ, (φ t) • d t ∂μ) := by
      simpa only [μ, d, F] using hprim
    have heq :
        (∫ t : ℝ, (deriv φ t) • p t ∂μ) =
        (∫ t : ℝ, (deriv φ t) • F t ∂μ) := by
      calc
        (∫ t : ℝ, (deriv φ t) • p t ∂μ) =
            -(∫ t : ℝ, (φ t) • d t ∂μ) := by rw [hweakV]; simp
        _ = (∫ t : ℝ, (deriv φ t) • F t ∂μ) := hprimV.symm
    simp_rw [smul_sub]
    rw [integral_sub hpi hfi, heq, sub_self]
  obtain ⟨c, hc⟩ := heatZeroWeakDerivativeConstantInternal
    0 tEnd.val tEnd.property (fun t => p t - F t) hwInt hzero
  let G : ℝ → SpatialH10Dual n Ω := fun t => c + F t
  refine ⟨G, ?_, ?_, ?_⟩
  · exact continuousOn_const.add hFc
  · filter_upwards [hc] with t ht
    dsimp [G] at *
    exact (sub_eq_iff_eq_add.mp ht).symm
  · intro s hs t ht
    have his : IntervalIntegrable (d : ℝ → SpatialH10Dual n Ω) volume 0 s :=
      hi.mono_set (by simpa only [uIcc_of_le hs.1, uIcc_of_le tEnd.property.le] using
        (Icc_subset_Icc le_rfl hs.2))
    have hit : IntervalIntegrable (d : ℝ → SpatialH10Dual n Ω) volume 0 t :=
      hi.mono_set (by simpa only [uIcc_of_le ht.1, uIcc_of_le tEnd.property.le] using
        (Icc_subset_Icc le_rfl ht.2))
    simpa only [G, F, add_sub_add_left_eq_sub] using
      intervalIntegral.integral_interval_sub_left hit his

end SpaceTimeOptimality.Optimality
