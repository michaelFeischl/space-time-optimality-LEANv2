module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBTrialStageGraphEnergyInternal
import SpaceTimeOptimality.Optimality.Analytic.HeatTimeSlabMeasureInternal

/-! Subtraction of actual global trial fields in physical graph coordinates,
and the resulting bound for the sum of their slab difference energies. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0 < n})
local notation "V₂" => SpatialH10 n₂ Ω
local notation "μT" => volume.restrict (Ioo (0 : ℝ) T.val)

/-- Subtraction of arbitrary actual trial stages agrees with subtraction of
all graph coordinates, including the dual derivative and the initial H trace. -/
theorem PlaneNVBSpaceTimeMeshV2.trialStageAmbient_graphPoint_sub_internal
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (P R : Q.trialStageInternal p k) :
    heatAmbientGraphPointInternal n₂ Ω T (Q.trialStageAmbientInternal p k (P - R)).2 =
      heatAmbientGraphPointInternal n₂ Ω T (Q.trialStageAmbientInternal p k P).2 -
        heatAmbientGraphPointInternal n₂ Ω T (Q.trialStageAmbientInternal p k R).2 := by
  let x := (Q.trialStageAmbientInternal p k P).2
  let y := (Q.trialStageAmbientInternal p k R).2
  let z := (Q.trialStageAmbientInternal p k (P - R)).2
  have hvalue : z.val.1 = x.val.1 - y.val.1 := by
    apply Lp.ext
    have hlocal (i : Fin Q.time.slabCount) :
        (show Lp V₂ 2 μT from z.val.1) =ᵐ[volume.restrict (Q.time.slab i)]
          (show Lp V₂ 2 μT from x.val.1 - y.val.1) := by
      have hμ : volume.restrict (Q.time.slab i) ≤ μT := by
        rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal T Q.time i]
        exact heatTimeSlabMeasure_le_global_internal T Q.time i
      filter_upwards [Q.trialStageAmbient_value_slab_internal p k (P - R) i,
        Q.trialStageAmbient_value_slab_internal p k P i,
        Q.trialStageAmbient_value_slab_internal p k R i,
        (Lp.coeFn_sub x.val.1 y.val.1).filter_mono (ae_mono hμ)] with t hz hp hr hsub
      calc
        (show Lp V₂ 2 μT from z.val.1) t = PolynomialModule.eval t ((P - R).val i) := hz
        _ = PolynomialModule.eval t (P.val i) - PolynomialModule.eval t (R.val i) :=
          map_sub (PolynomialModule.eval t) (P.val i) (R.val i)
        _ = (show Lp V₂ 2 μT from x.val.1) t -
            (show Lp V₂ 2 μT from y.val.1) t := congrArg₂ (· - ·) hp.symm hr.symm
        _ = (show Lp V₂ 2 μT from x.val.1 - y.val.1) t := hsub.symm
    have hglobal : (show Lp V₂ 2 μT from z.val.1) =ᵐ[volume.restrict (Ioc 0 T.val)]
        (show Lp V₂ 2 μT from x.val.1 - y.val.1) := by
      rw [← Q.time.iUnion_slab_eq_Ioc]
      exact (ae_eq_restrict_iUnion_iff (μ := volume) Q.time.slab _ _).mpr hlocal
    rwa [← restrict_Ioo_eq_restrict_Ioc] at hglobal
  exact heatAmbientGraphPoint_sub_internal n₂ Ω T x y z hvalue

/-- The physical slab difference energies are bounded by the squared actual
global graph-coordinate difference. Arbitrary initial traces are allowed. -/
theorem PlaneNVBSpaceTimeMeshV2.trialStage_difference_slabEnergy_le_graphNorm_sq_internal
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (P R : Q.trialStageInternal p k) :
    let J := (spatialGelfandPivotCLMInternal n₂ Ω).comp
      (spatialH10ValueContinuousInternal n₂ Ω)
    (∑ i, oneDimDirichletPolynomialEnergyInternal
      (Q.time.cut i.castSucc) (Q.time.cut i.succ) J ((P - R).val i)) ≤
      ‖heatAmbientGraphPointInternal n₂ Ω T (Q.trialStageAmbientInternal p k P).2 -
        heatAmbientGraphPointInternal n₂ Ω T (Q.trialStageAmbientInternal p k R).2‖ ^ 2 := by
  intro J
  have h := Q.trialStageAmbient_graphNorm_sq_internal p k (P - R)
  dsimp only at h
  rw [Q.trialStageAmbient_graphPoint_sub_internal p k P R] at h
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq h.symm

end SpaceTimeOptimality.Optimality
