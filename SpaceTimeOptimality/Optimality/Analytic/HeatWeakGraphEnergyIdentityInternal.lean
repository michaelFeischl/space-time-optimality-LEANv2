module

public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakTimeGraphSelectedTraceBoundInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatAmbientGraphBilinearInternal

/-! The heat energy identity between the two endpoints of the genuine
continuous H representative, for every member of the weak time graph. -/

public section

open TopologicalSpace MeasureTheory Filter Set
open scoped Topology Interval

namespace SpaceTimeOptimality.Optimality

variable (n : {d : ℕ // 0<d}) (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))] (T : {t : ℝ // 0<t})

local notation "V" => SpatialH10 n Ω
local notation "D" => SpatialH10Dual n Ω
local notation "μT" => volume.restrict (Ioo (0:ℝ) T.val)

private theorem restricted_class {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℝ → E) (hu : MemLp u 2 volume) (S : Set ℝ) :
    (hu.restrict S).toLp u = (LpToLpRestrictCLM ℝ E ℝ volume 2 S) (hu.toLp u) := by
  apply Lp.ext
  filter_upwards [MemLp.coeFn_toLp (hu.restrict S),LpToLpRestrictCLM_coeFn ℝ S (hu.toLp u),
    ae_restrict_of_ae (MemLp.coeFn_toLp hu)] with t h₁ h₂ h₃
  exact h₁.trans (h₂.trans h₃).symm

private theorem smooth_energy (u : ℝ → V) (w : ℝ → D) (hu : ContDiff ℝ 1 u)
    (hU : MemLp u 2 μT) (hW : MemLp w 2 μT)
    (hd : ∀ t, spatialGelfandPivotCLMInternal n Ω ((spatialH10ValueContinuousInternal n Ω) (deriv u t))=w t) :
    2*heatTimeDualPairingInternal n Ω T (hW.toLp w) (hU.toLp u) =
      ‖spatialH10ValueContinuousInternal n Ω (u T.val)‖^2-‖spatialH10ValueContinuousInternal n Ω (u 0)‖^2 := by
  have h := heatSmoothValue_energy_integral_dual n Ω u hu T.val
  rw [intervalIntegral.integral_of_le T.property.le,integral_Ioc_eq_integral_Ioo] at h
  refine (congrArg (2*·) (heatTimeDualPairingInternal_eq_integral n Ω T (hW.toLp w) (hU.toLp u))).trans ?_
  rw [← integral_const_mul]
  refine (integral_congr_ae ?_).trans h
  filter_upwards [MemLp.coeFn_toLp hU,MemLp.coeFn_toLp hW] with t hu' hw'
  refine congrArg (2*·) ((heatTimeDualPairingIntegrandInternal_apply n Ω T (hW.toLp w) (hU.toLp u) t).trans ?_)
  rw [hu',hw',hd]

/-- The integrated pairing of the actual weak derivative with the actual
value is half the increase in squared H norm of the selected time trace. -/
theorem heatWeakGraph_energy_identity_internal (g : HeatWeakTimeGraphInternal n Ω T) :
    let G := (heatWeakTimeGraph_HTrace_existsUnique_internal n Ω T g).choose
    2*heatTimeDualPairingInternal n Ω T (heatWeakTimeGraphDerivativeInternal n Ω T g) g.val =
      ‖G ⟨T.val,T.property.le,le_rfl⟩‖^2-‖G ⟨0,le_rfl,T.property.le⟩‖^2 := by
  intro G
  let v : Lp V 2 μT := g.val
  let d : Lp D 2 μT := heatWeakTimeGraphDerivativeInternal n Ω T g
  let P : HeatWeakTimeDerivativePairsInternal n Ω T :=
    ⟨(v,d),(heatWeakTimeGraphInternal_hasDerivative_iff n Ω T g d).2 rfl⟩
  obtain ⟨u,w,hU,hW,hu,hd,hv,hw⟩ := heatWeakTimeGraph_restricted_mollifierPair_internal n Ω T P
  let U (m : ℕ) := ((hU m).restrict (Ioo 0 T.val)).toLp (u m)
  let W (m : ℕ) := ((hW m).restrict (Ioo 0 T.val)).toLp (w m)
  have hV : Tendsto U atTop (𝓝 v) := hv.congr' (Eventually.of_forall (fun m => (restricted_class (u m) (hU m) _).symm))
  have hD : Tendsto W atTop (𝓝 d) := hw.congr' (Eventually.of_forall (fun m => (restricted_class (w m) (hW m) _).symm))
  obtain ⟨H,hH⟩ := heatSmoothGraph_continuousMap_limit_restrictedL2_internal n Ω T.val T.property
    u w hu (fun m => (hU m).restrict _) (fun m => (hW m).restrict _) hd hV.cauchySeq hD.cauchySeq
  have hae := heatSmoothGraph_continuousMap_ae_identification_of_Lp_internal n Ω T.val T.property u
    (fun m => (hU m).restrict _) v H (fun m => (hu m).continuous) hH hV
  have hsel : H=G := by
    apply (heatWeakTimeGraph_HTrace_existsUnique_internal n Ω T g).choose_spec.2
    filter_upwards [hae,heatWeakTimeGraphValueHInternal_ae n Ω T g] with t ht ha ti
    exact (ht ti).trans ha.symm
  have endpoint (t : Icc (0:ℝ) T.val) :
      Tendsto (fun m => ‖spatialH10ValueContinuousInternal n Ω (u m t.val)‖^2) atTop (𝓝 (‖G t‖^2)) := by
    have h := ((continuous_eval_const t).tendsto H).comp hH
    exact (tendsto_norm.comp (hsel ▸ h)).pow 2
  let R := heatTimeRieszInverseInternal n Ω T
  have hleft : Tendsto (fun m => 2*inner ℝ (R (W m)) (U m)) atTop (𝓝 (2*inner ℝ (R d) v)) :=
    tendsto_const_nhds.mul (((R.continuous.tendsto d).comp hD).inner hV)
  have hright := (endpoint ⟨T.val,T.property.le,le_rfl⟩).sub (endpoint ⟨0,le_rfl,T.property.le⟩)
  have eqn (m : ℕ) : 2*inner ℝ (R (W m)) (U m) =
      ‖spatialH10ValueContinuousInternal n Ω (u m T.val)‖^2-‖spatialH10ValueContinuousInternal n Ω (u m 0)‖^2 :=
    (congrArg (2*·) (heatTimeRieszInverse_pair_internal n Ω T (W m) (U m))).trans
      (smooth_energy n Ω T (u m) (w m) (hu m) ((hU m).restrict _) ((hW m).restrict _) (hd m))
  exact (congrArg (2*·) (heatTimeRieszInverse_pair_internal n Ω T d v)).symm.trans
    (tendsto_nhds_unique (hleft.congr' (Eventually.of_forall eqn)) hright)

end SpaceTimeOptimality.Optimality
