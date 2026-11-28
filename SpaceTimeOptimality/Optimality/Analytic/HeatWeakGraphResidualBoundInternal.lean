module

public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakGraphEnergyIdentityInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakGraphCoordinateLinearInternal

/-! The exact heat operator norm identity on actual weak graph elements
and the unit-constant residual estimate for same-initial-trace errors. -/

public section

open TopologicalSpace MeasureTheory Set Filter

namespace SpaceTimeOptimality.Optimality

variable (n : {d : ℕ // 0<d}) (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))] (T : {t : ℝ // 0<t})

local notation "V" => SpatialH10 n Ω
local notation "D" => SpatialH10Dual n Ω
local notation "μT" => volume.restrict (Ioo (0:ℝ) T.val)

theorem heatTimeRieszInverse_norm_eq_internal (d : Lp D 2 μT) :
    ‖heatTimeRieszInverseInternal n Ω T d‖=‖d‖ := by
  let R : D →L[ℝ] V := (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap
  apply le_antisymm (heatTimeRieszInverse_norm_le_internal n Ω T d)
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [R.coeFn_compLpL d] with t ht
  change ‖d t‖ ≤ ‖R.compLpL 2 μT d t‖
  rw [ht]
  exact ((InnerProductSpace.toDual ℝ V).symm.norm_map (d t)).symm.le

/-- The source energy of a true weak graph, including its initial trace,
is exactly related to its heat residual and its two H-valued endpoints. -/
theorem heatWeakGraph_residual_norm_identity_internal (g : HeatWeakTimeGraphInternal n Ω T) :
    let Z := heatWeakGraphCoordinateLinearInternal n Ω T g
    let G := (heatWeakTimeGraph_HTrace_existsUnique_internal n Ω T g).choose
    ‖heatAmbientGraphBilinearInternal n Ω T Z‖^2+2*‖Z.snd‖^2 =
      ‖Z‖^2+‖G ⟨T.val,T.property.le,le_rfl⟩‖^2 := by
  intro Z G
  let R := heatTimeRieszInverseInternal n Ω T
  have hnorm : ‖heatAmbientGraphBilinearInternal n Ω T Z‖=‖R Z.fst.fst+Z.fst.snd‖ :=
    innerSL_apply_norm ℝ (R Z.fst.fst+Z.fst.snd)
  have hpair : 2*inner ℝ (R Z.fst.fst) Z.fst.snd=‖G ⟨T.val,T.property.le,le_rfl⟩‖^2-‖Z.snd‖^2 :=
    (congrArg (2*·) (heatTimeRieszInverse_pair_internal n Ω T Z.fst.fst Z.fst.snd)).trans
      (heatWeakGraph_energy_identity_internal n Ω T g)
  have hz := WithLp.prod_norm_sq_eq_of_L2 Z
  have h₂ := WithLp.prod_norm_sq_eq_of_L2 Z.fst
  rw [hnorm,norm_add_sq_real,heatTimeRieszInverse_norm_eq_internal n Ω T Z.fst.fst,hpair,hz,h₂]
  ring

/-- The physical heat residual dominates the full source norm of a zero
initial-trace error. -/
theorem heatWeakGraph_norm_le_residual_internal (g : HeatWeakTimeGraphInternal n Ω T)
    (h0 : (heatWeakGraphCoordinateLinearInternal n Ω T g).snd=0) :
    let Z := heatWeakGraphCoordinateLinearInternal n Ω T g
    ‖Z‖≤‖heatAmbientGraphBilinearInternal n Ω T Z‖ := by
  intro Z
  have h := heatWeakGraph_residual_norm_identity_internal n Ω T g
  change ‖heatAmbientGraphBilinearInternal n Ω T Z‖^2+2*‖Z.snd‖^2=‖Z‖^2+_ at h
  change Z.snd=0 at h0
  rw [h0,norm_zero,zero_pow (by decide : (2:ℕ)≠0),mul_zero,add_zero] at h
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq h.symm)

/-- Two genuine FTC fields with the same initial H trace satisfy the
error/residual inequality in the common physical graph coordinates. -/
theorem heatAmbientGraph_norm_sub_le_residual_internal (x y : HeatAmbientXFTCIntersection n Ω T)
    (h₀ : (heatAmbientGraphPointInternal n Ω T x).snd=(heatAmbientGraphPointInternal n Ω T y).snd) :
    let Z := heatAmbientGraphPointInternal n Ω T x-heatAmbientGraphPointInternal n Ω T y
    ‖Z‖≤‖heatAmbientGraphBilinearInternal n Ω T Z‖ := by
  intro Z
  let g := heatAmbientAsWeakGraphInternal n Ω T x-heatAmbientAsWeakGraphInternal n Ω T y
  have hZ : heatWeakGraphCoordinateLinearInternal n Ω T g=Z := by
    change (heatWeakGraphCoordinateLinearInternal n Ω T) (_-_) = _
    rw [map_sub,heatWeakGraphCoordinateLinear_asWeak_internal,heatWeakGraphCoordinateLinear_asWeak_internal]
  have hzero : (heatWeakGraphCoordinateLinearInternal n Ω T g).snd=0 := by
    rw [hZ]
    exact sub_eq_zero.mpr h₀
  exact hZ ▸ heatWeakGraph_norm_le_residual_internal n Ω T g hzero

end SpaceTimeOptimality.Optimality
