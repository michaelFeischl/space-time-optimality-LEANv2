module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimOrdinaryRadauResidualInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimHomogeneousGraphTrialInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauInitialTraceZeroIffVZeroInternal

/-! Reduction of the manuscript's augmented Radau inf-sup inequality to
the homogeneous conforming alternate test pair, with an explicit constant.
The augmented bound on a mesh is a named proposition supplied to the
implication. This module introduces no project axiom. -/

@[expose] public section

open Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {m : ℕ // 0<m}} {T : {t : ℝ // 0<t}}
  (Q : OneDimSpaceTimeMesh domain roots T) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
  [Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]

local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {d : ℕ // 0<d})
local notation "Ω" => domain.openDomain
local notation "Trial" => OneDimRadauTrialGlobalLpIntersection domain roots T Q p k
local notation "TestR" => OneDimRadauTestRHS domain roots T Q p k

/-- Operator norm in the manuscript's test product. The first spatial test
uses the pivot norm. The normalization uses the sum of squares in Y. -/
noncomputable def oneDimAugmentedRadauTestSupInternal (u : Trial) : ℝ :=
  let i : Fin Q.time.slabCount := ⟨0,Q.time.slabCount_pos⟩
  let S := oneDimConformingFESpaceSubmodule domain roots p (Q.spatial i)
  let tr := oneDimRadauTrialInitialHTrace domain roots T Q p k u
  sSup (insert 0 {r : ℝ | ∃ (s : S) (v : TestR),
    ‖s.val.value.val‖^2+‖v.val‖^2≤1 ∧
      r=|inner ℝ tr s.val.value.val + oneDimOrdinaryRadauResidualInternal Q p k u v|})

/-- Pointwise, unnormalized form of the augmented estimate of the Radau companion paper. A common gamma across a family retains the source dependencies. -/
def OneDimAugmentedRadauInfSupInternal (γ : ℝ) : Prop :=
  ∀ u : Trial,
    let x := heatAmbientGraphPointInternal n₁ Ω T (oneDimRadauTrialAmbientX_internal domain roots T Q p k u)
    let v := oneDimRadauTrialContinuousRepresentative domain roots T Q p k u
    let i : Fin Q.time.slabCount := ⟨0,Q.time.slabCount_pos⟩
    γ*‖x‖ ≤ oneDimAugmentedRadauTestSupInternal Q p k u +
      Real.sqrt (Q.time.slabLength i)*‖v ⟨0,le_rfl,T.property.le⟩‖

/-- Removing the initial test and the first-slab weighted spatial gradient preserves the
original constant on zero-trace trials. Moving the ordinary test onto the
alternate space costs only its proved degree-dependent operator bound. -/
theorem oneDimHomogeneousRadau_infSup_of_augmented_internal
    (γ : ℝ) (hγ : OneDimAugmentedRadauInfSupInternal Q p k γ)
    (x : oneDimHomogeneousGraphTrialInternal Q p k) :
    (γ / heatRadauAdjointOperatorBoundInternal (k.val-2))*‖x‖ ≤
      ‖(heatAmbientGraphBilinearInternal n₁ Ω T x.val).comp (Q.radauAdjointTestSpaceInternal p k).subtypeL‖ := by
  let C := heatRadauAdjointOperatorBoundInternal (k.val-2)
  have hC : 0<C := heatRadauAdjointOperatorBoundInternal_pos _
  let M := (heatAmbientGraphBilinearInternal n₁ Ω T x.val).comp (Q.radauAdjointTestSpaceInternal p k).subtypeL
  obtain ⟨u,hz,hx⟩ := (oneDimHomogeneousGraphTrial_mem_iff_internal Q p k x.val).mp x.property
  have hv := (oneDimRadauTrialInitialHTrace_eq_zero_iff_V_zero_internal domain roots T Q p k u).mp hz
  have h := hγ u
  dsimp only at h
  rw [hx,hv,norm_zero,mul_zero,add_zero] at h
  have hbound : oneDimAugmentedRadauTestSupInternal Q p k u ≤ ‖M‖*C := by
    apply csSup_le (Set.insert_nonempty ..)
    intro r hr
    rcases hr with h0 | ⟨s,v,hsv,rfl⟩
    · exact h0 ▸ mul_nonneg M.opNorm_nonneg hC.le
    · rw [hz,inner_zero_left,zero_add,oneDimOrdinaryRadauResidual_eq_alternate_internal,hx]
      have hv1 : ‖v.val‖ ≤ 1 := by nlinarith [sq_nonneg ‖s.val.value.val‖,norm_nonneg v.val]
      let z := oneDimRadauAdjointTestEquivInternal Q p k v
      have hzn : ‖z‖ ≤ C := (oneDimRadauAdjointTestEquiv_norm_le_internal Q p k v).trans
        ((mul_le_mul_of_nonneg_left hv1 hC.le).trans_eq (mul_one _))
      exact (M.le_opNorm z).trans (mul_le_mul_of_nonneg_left hzn M.opNorm_nonneg)
  change (γ/C)*‖x‖ ≤ ‖M‖
  rw [div_mul_eq_mul_div,div_le_iff₀ hC]
  exact h.trans hbound

end SpaceTimeOptimality.Optimality
