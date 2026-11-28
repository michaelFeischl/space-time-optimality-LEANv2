module

public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakTimeDerivativeInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakTimeReflectedIncrementInternal

public section

open TopologicalSpace MeasureTheory Set
open scoped Interval

namespace SpaceTimeOptimality.Optimality

private theorem heatFTCReverse_pairing_eq_integral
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

/-- The FTC representative of the canonical pivot yields the original weak test relation. -/
theorem heatWeakTimeFTCReverseInternal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (u : HeatTimeL2V n Ω tEnd) (du : HeatTimeL2VDual n Ω tEnd)
    (hFTC : ∃ G : ℝ → SpatialH10Dual n Ω,
      ContinuousOn G (Icc 0 tEnd.val) ∧
      (G =ᵐ[volume.restrict (Ioo 0 tEnd.val)]
        (show Lp (SpatialH10Dual n Ω) 2
          (volume.restrict (Ioo 0 tEnd.val)) from
            heatTimePivotLpInternal n Ω tEnd u)) ∧
      ∀ s ∈ Icc (0 : ℝ) tEnd.val, ∀ t ∈ Icc (0 : ℝ) tEnd.val,
        G t - G s = ∫ x in s..t,
          ((show Lp (SpatialH10Dual n Ω) 2
            (volume.restrict (Ioo 0 tEnd.val)) from du) x)) :
    HasHeatWeakTimeDerivativeInternal n Ω tEnd u du := by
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
  obtain ⟨G, _, hGAE, hinc⟩ := hFTC
  have hinc0 : ∀ t ∈ Icc (0 : ℝ) tEnd.val,
      G t - G 0 = ∫ x in (0 : ℝ)..t, (d x : SpatialH10Dual n Ω) := by
    intro t ht
    exact hinc 0 ⟨le_refl 0, tEnd.property.le⟩ t ht
  apply (hasHeatWeakTimeDerivativeInternal_iff_integrals n Ω tEnd u du).2
  intro φ v
  have hIBP := heatReflectedPrimitive_compactTestIBP_internal
    0 tEnd.val tEnd.property d G hinc0 φ
  have hvector :
      (∫ t : ℝ, (φ t) • (d t : SpatialH10Dual n Ω) ∂μ) =
      -(∫ t : ℝ, (deriv φ t) • (p t : SpatialH10Dual n Ω) ∂μ) := by
    calc
      _ = -(∫ t : ℝ, (deriv φ t) • G t ∂μ) := hIBP
      _ = -(∫ t : ℝ, (deriv φ t) • (p t : SpatialH10Dual n Ω) ∂μ) := by
        congr 1
        apply integral_congr_ae
        filter_upwards [hGAE] with t ht
        rw [ht]
  have hdInt : Integrable (fun t : ℝ => (φ t) • (d t : SpatialH10Dual n Ω)) μ :=
    (Lp.memLp d).locallyIntegrable (by norm_num) |>.integrable_smul_left_of_hasCompactSupport
      φ.continuous φ.hasCompactSupport
  have hpInt : Integrable (fun t : ℝ => (deriv φ t) • (p t : SpatialH10Dual n Ω)) μ :=
    (Lp.memLp p).locallyIntegrable (by norm_num) |>.integrable_smul_left_of_hasCompactSupport
      (φ.contDiff.continuous_deriv (by simp)) φ.hasCompactSupport.deriv
  have hleft :
      (show SpatialH10 n Ω →L[ℝ] ℝ from
        ∫ t : ℝ, (φ t) • (d t : SpatialH10Dual n Ω) ∂μ) v =
      ∫ t : ℝ, (φ t) * (show SpatialH10 n Ω →L[ℝ] ℝ from d t) v ∂μ := by
    rw [ContinuousLinearMap.integral_apply hdInt v]
    congr 1
  have hright :
      (show SpatialH10 n Ω →L[ℝ] ℝ from
        ∫ t : ℝ, (deriv φ t) • (p t : SpatialH10Dual n Ω) ∂μ) v =
      ∫ t : ℝ, (deriv φ t) * (show SpatialH10 n Ω →L[ℝ] ℝ from p t) v ∂μ := by
    rw [ContinuousLinearMap.integral_apply hpInt v]
    congr 1
  have hscalar :
      (∫ t : ℝ, (φ t) * (show SpatialH10 n Ω →L[ℝ] ℝ from d t) v ∂μ) =
      -(∫ t : ℝ, (deriv φ t) * (show SpatialH10 n Ω →L[ℝ] ℝ from p t) v ∂μ) := by
    have heval := congrArg
      (fun L : SpatialH10Dual n Ω =>
        (show SpatialH10 n Ω →L[ℝ] ℝ from L) v) hvector
    change (show SpatialH10 n Ω →L[ℝ] ℝ from
      ∫ t : ℝ, (φ t) • (d t : SpatialH10Dual n Ω) ∂μ) v =
      (show SpatialH10 n Ω →L[ℝ] ℝ from
        -(∫ t : ℝ, (deriv φ t) • (p t : SpatialH10Dual n Ω) ∂μ)) v at heval
    have hneg :
        (show SpatialH10 n Ω →L[ℝ] ℝ from
          -(∫ t : ℝ, (deriv φ t) • (p t : SpatialH10Dual n Ω) ∂μ)) v =
        -((show SpatialH10 n Ω →L[ℝ] ℝ from
          ∫ t : ℝ, (deriv φ t) • (p t : SpatialH10Dual n Ω) ∂μ) v) := by
      rfl
    rw [hleft, hneg, hright] at heval
    exact heval
  rw [← heatTimeDualPairingInternal_eq_integral]
  rw [← heatTimeDualPairingInternal_eq_integral]
  rw [heatFTCReverse_pairing_eq_integral n Ω tEnd du φ
    φ.continuous φ.hasCompactSupport v]
  rw [heatFTCReverse_pairing_eq_integral n Ω tEnd
    (heatTimePivotLpInternal n Ω tEnd u) (deriv φ)
    (φ.contDiff.continuous_deriv (by simp)) φ.hasCompactSupport.deriv v]
  exact hscalar

end SpaceTimeOptimality.Optimality
