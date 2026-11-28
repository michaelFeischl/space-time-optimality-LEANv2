module

public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakGraphVolterraClosedRangeInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakGraphVolterraTrialInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakGraphVolterraEnergyInternal
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! The physical homogeneous heat operator is onto. Orthogonality to
the range can be tested against the zero-left primitive of the proposed
annihilator itself. -/

public section

open TopologicalSpace MeasureTheory Set Filter
open scoped Interval

namespace SpaceTimeOptimality.Optimality

variable (n : {d : ℕ // 0<d}) (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))] (T : {t : ℝ // 0<t})

local notation "V" => SpatialH10 n Ω
local notation "D" => SpatialH10Dual n Ω
local notation "μT" => volume.restrict (Ioo (0:ℝ) T.val)
local notation "F" => Lp V 2 μT

private theorem self_pivot (y : F) :
    heatTimeDualPairingInternal n Ω T (heatTimePivotLpInternal n Ω T y) y =
      ‖(spatialH10ValueContinuousInternal n Ω).compLp y‖^2 := by
  let K := spatialH10ValueContinuousInternal n Ω
  let d := heatTimePivotLpInternal n Ω T y
  refine (heatTimeDualPairingInternal_eq_integral n Ω T d y).trans ?_
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [heatTimePivotLpInternal_coeFn_ae_internal n Ω T y,K.coeFn_compLp y] with t ht hk
  refine (heatTimeDualPairingIntegrandInternal_apply n Ω T d y t).trans ?_
  change (show V →L[ℝ] ℝ from (show Lp D 2 μT from d) t) (y t)=inner ℝ (K.compLp y t) (K.compLp y t)
  rw [hk,ht]
  exact (spatialGelfandPivotCLMInternal_apply_apply n Ω (K (y t)) (y t)).trans
    (congrArg (inner ℝ (K (y t))) (spatialH10ValueContinuousInternal_apply n Ω (y t)).symm)

/-- Surjectivity of the genuine zero-initial heat operator in Riesz
coordinates. Each solution is an actual pair in the distributional graph. -/
theorem heatWeakHomogeneousPairOperator_surjective_internal :
    Function.Surjective (heatWeakHomogeneousPairOperatorInternal n Ω T) := by
  let A := heatWeakHomogeneousPairOperatorInternal n Ω T
  let S := LinearMap.range A.toLinearMap
  let : CompleteSpace S := (heatWeakHomogeneousPairOperator_closed_range_internal n Ω T).completeSpace_coe
  suffices hS : S=⊤ by
    intro f
    have hm : f∈S := hS ▸ Submodule.mem_top
    exact hm
  apply S.orthogonal_eq_bot_iff.mp
  apply le_antisymm _ bot_le
  intro y hy
  obtain ⟨g,h0,hd,hg⟩ := heatWeakGraph_volterra_trial_internal n Ω T y
  let d := heatTimePivotLpInternal n Ω T y
  let x : heatWeakTimeDerivativePairsSubmoduleInternal n Ω T :=
    ⟨(g.val,d),(heatWeakTimeGraphInternal_hasDerivative_iff n Ω T g d).mpr hd.symm⟩
  let u : (heatWeakPairInitialTraceCLMInternal n Ω T).ker := ⟨x,h0⟩
  have hz := (S.mem_orthogonal y).mp hy (A u) ⟨u,rfl⟩
  let v : F := g.val
  change inner ℝ (heatTimeRieszInverseInternal n Ω T d+v) y=0 at hz
  rw [inner_add_left,heatTimeRieszInverse_pair_internal n Ω T d y,self_pivot n Ω T y] at hz
  have hv : 0 ≤ inner ℝ v y := by
    rw [real_inner_comm y v,L2.inner_def]
    have hi := heatVolterra_inner_energy_internal 0 T.val T.property y
    have he : (∫ t, inner ℝ (y t) (v t) ∂μT) =
        ∫ t, inner ℝ (y t) (∫ s in (0:ℝ)..t, (y s : V)) ∂μT :=
      integral_congr_ae (hg.mono (fun t ht => congrArg (inner ℝ (y t)) ht))
    rw [he]
    linarith only [hi,sq_nonneg ‖∫ s in (0:ℝ)..T.val, (y s : V)‖]
  let K := spatialH10ValueContinuousInternal n Ω
  change ‖K.compLp y‖^2+inner ℝ v y=0 at hz
  have hsq : ‖K.compLp y‖^2=0 := le_antisymm (by linarith only [hz,hv]) (sq_nonneg _)
  have hky : K.compLp y=0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  change y=(0:F)
  apply Lp.ext
  filter_upwards [K.coeFn_compLp y,Lp.coeFn_zero (E:=V) (p:=2) (μ:=μT),
    Lp.coeFn_zero (E:=SpatialL2 n Ω) (p:=2) (μ:=μT)] with t hk h₁ h₂
  apply spatialH10ValueContinuousInternal_injective n Ω
  rw [h₁,Pi.zero_apply,map_zero,← hk,hky,h₂,Pi.zero_apply]

end SpaceTimeOptimality.Optimality
