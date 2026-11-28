module

public import SpaceTimeOptimality.Optimality.Analytic.HeatAmbientGraphCoordinatesInternal
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10NormInstances
public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakTimeGraphClosedInternal

/-! The heat bilinear form on the common graph coordinates and physical
L²(0,T;V) tests. The H trace is part of the solution energy. The source
pairs this base form with zero initial test component. -/

@[expose] public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable (n : {d : ℕ // 0<d}) (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
  [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
  (T : {t : ℝ // 0<t})

local notation "μ" => volume.restrict (Ioo (0:ℝ) T.val)
local notation "V" => SpatialH10 n Ω
local notation "D" => Lp (SpatialH10Dual n Ω) 2 μ
local notation "F" => Lp V 2 μ

/-- Apply the inverse spatial energy Riesz isometry to a true dual-valued
time function. Its spatial gradient pairing recovers the dual evaluation. -/
noncomputable def heatTimeRieszInverseInternal : D →L[ℝ] F :=
  let R : SpatialH10Dual n Ω →L[ℝ] V := (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap
  R.compLpL 2 μ

theorem heatTimeRieszInverse_pair_internal (d : D) (v : F) :
    inner ℝ (heatTimeRieszInverseInternal n Ω T d) v = heatTimeDualPairingInternal n Ω T d v := by
  let R : SpatialH10Dual n Ω →L[ℝ] V := (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap
  rw [L2.inner_def,heatTimeDualPairingInternal_eq_integral n Ω T d v]
  apply integral_congr_ae
  filter_upwards [R.coeFn_compLpL d] with t ht
  change inner ℝ (R.compLpL 2 μ d t) (v t) = _
  rw [ht,heatTimeDualPairingIntegrandInternal_apply n Ω T d v t]
  exact InnerProductSpace.toDual_symm_apply

theorem heatTimeRieszInverse_norm_le_internal (d : D) :
    ‖heatTimeRieszInverseInternal n Ω T d‖ ≤ ‖d‖ := by
  let R : SpatialH10Dual n Ω →L[ℝ] V := (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have h1 : ‖R‖ ≤ 1 := R.opNorm_le_bound zero_le_one (fun x => by
    simp only [one_mul]; exact ((InnerProductSpace.toDual ℝ V).symm.norm_map x).le)
  have hR : ‖R.compLpL 2 μ‖ ≤ ‖R‖ := R.norm_compLpL_le
  exact ((R.compLpL 2 μ).le_opNorm d).trans ((mul_le_mul_of_nonneg_right (hR.trans h1) (norm_nonneg d)).trans_eq (one_mul _))

/-- b(z,(0,v)) represented on the whole Hilbert product, including
off-graph triples. Its restriction to graph triples has the physical integral
characterization below. -/
noncomputable def heatAmbientGraphBilinearInternal :
    HeatAmbientGraphCoordinatesInternal n Ω T →L[ℝ] (F →L[ℝ] ℝ) :=
  let f := WithLp.fstL 2 ℝ (WithLp 2 (D × F)) (SpatialL2 n Ω)
  let d := (WithLp.fstL 2 ℝ D F).comp f
  let u := (WithLp.sndL 2 ℝ D F).comp f
  let I : F →L[ℝ] (F →L[ℝ] ℝ) := innerSL ℝ
  I.comp ((heatTimeRieszInverseInternal n Ω T).comp d + u)

theorem heatAmbientGraphBilinear_apply_internal
    (x : HeatAmbientGraphCoordinatesInternal n Ω T) (v : F) :
    heatAmbientGraphBilinearInternal n Ω T x v =
      heatTimeDualPairingInternal n Ω T x.fst.fst v +
      ∫ t, inner ℝ ((x.fst.snd t).gradient n Ω) ((v t).gradient n Ω) ∂μ := by
  change inner ℝ (heatTimeRieszInverseInternal n Ω T x.fst.fst+x.fst.snd) v = _
  rw [inner_add_left,heatTimeRieszInverse_pair_internal,L2.inner_def]
  congr 1

/-- The base parabolic form on the common graph product satisfies a uniform
continuity bound for every spatial domain and every mesh. -/
theorem heatAmbientGraphBilinear_norm_le_internal (x : HeatAmbientGraphCoordinatesInternal n Ω T) :
    ‖heatAmbientGraphBilinearInternal n Ω T x‖ ≤ 2*‖x‖ := by
  change ‖innerSL ℝ (heatTimeRieszInverseInternal n Ω T x.fst.fst+x.fst.snd)‖ ≤ _
  rw [innerSL_apply_norm]
  have h₀ := WithLp.norm_fst_le (p:=2) (α:=WithLp 2 (D × F)) (β:=SpatialL2 n Ω) x
  have hd := (heatTimeRieszInverse_norm_le_internal n Ω T x.fst.fst).trans
    ((WithLp.norm_fst_le (p:=2) (α:=D) (β:=F) x.fst).trans h₀)
  have hu := (WithLp.norm_snd_le (p:=2) (α:=D) (β:=F) x.fst).trans h₀
  exact (norm_add_le ..).trans (by linarith only [hd,hu])

end SpaceTimeOptimality.Optimality
