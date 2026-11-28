module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBTrialStageAmbientInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatSpatialGradientCLM

/-! The canonical full-trial field and its spatial gradient use the same
polynomial family on each actual time slab. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0 < n})

/-- On every actual slab, applying the physical continuous weak-gradient map
to the canonical full-trial value gives the gradient of that same polynomial. -/
theorem PlaneNVBSpaceTimeMeshV2.trialStageAmbient_gradient_slab_internal
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (P : Q.trialStageInternal p k) (i : Fin Q.time.slabCount) :
    let u : Lp (SpatialH10 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)) :=
      (Q.trialStageAmbientInternal p k P).2.val.1
    ∀ᵐ t ∂volume.restrict (Q.time.slab i),
      ((heatSpatialGradientCLM_internal n₂ Ω).compLp u) t =
        SpatialH10.gradient n₂ Ω (PolynomialModule.eval t (P.val i)) := by
  intro u
  have hμ := Q.time.radauAdjoint_slab_measure_le_global_internal i
  filter_upwards [((heatSpatialGradientCLM_internal n₂ Ω).coeFn_compLp u).filter_mono
    (ae_mono hμ), Q.trialStageAmbient_value_slab_internal p k P i] with t hgrad hvalue
  rw [hgrad, hvalue]
  exact spatialH10GradientLinear_apply n₂ Ω _

end SpaceTimeOptimality.Optimality
