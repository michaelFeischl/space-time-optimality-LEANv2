module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBFullTrialRefinementInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBCitedErrorEstimatesInternal

/-! The actual nested endpoint solution difference is controlled by the
starting measured estimator, using the cited quasi-best and reliability bounds. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
  [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0 < n})
local notation "V₂" => SpatialH10 n₂ Ω
local notation "μT" => volume.restrict (Ioo (0 : ℝ) T.val)
local notation "SpaceTime" => PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T

/-- The full actual coarse solution is the fine quasi-best comparator.
No trial-membership, error equation or fine-trace premise is added. -/
theorem planeNVBNestedGraphEndpoint_le_estimator_internal
    (P : SpaceTime) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
    (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c})
    (R K : {c : ℝ // 0<c}) (Q U : P.ComparisonMeshInternal k Cg Cr)
    (reach : Relation.ReflTransGen (PlaneNVBSpaceTimeMeshV2.RefinementStepInternal k) Q.val U.val)
    (x : V₂) (hx : x∈planeNVBConformingFESpace p (P.spatial ⟨0,P.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 n₂ Ω) 2 μT) (hf : HeatModelLoadHasInitialH1 n₂ Ω T P.time f) :
    let hxQ := PlaneNVBSpaceTimeMeshV2.first_fe_of_reachable_internal k Q.property.1 p hx
    let hxU := PlaneNVBSpaceTimeMeshV2.first_fe_of_reachable_internal k U.property.1 p hx
    PlaneNVBCitedReliabilityAtInternal P p k Cg Cr R Q x hxQ f hf →
    PlaneNVBCitedQuasiBestAtInternal P p k Cg Cr K U x hxU f →
    let zQ := planeNVBSelectedGraphPointInternal Q.val.time Q.val.spatial (k.val-2) p x hxQ f
    let zU := planeNVBSelectedGraphPointInternal U.val.time U.val.spatial (k.val-2) p x hxU f
    let η := Q.val.measuredEstimatorInternal P.time (k.val-2)
      (planeNVBComparison_timeRefinement_internal P k Cg Cr Q) p x hxQ f hf
    ‖zU-zQ‖^2 ≤ 2*R.val^2*(1+K.val)^2*η^2 := by
  intro hxQ hxU hrel hbest zQ zU η
  let u := heatAmbientGraphPointInternal n₂ Ω T (heatActualSolutionInternal n₂ Ω T x f)
  obtain ⟨_,v,_,hv,_,ht⟩ := Q.val.selectedAmbient_fineTrial_internal U.val p k reach x hxQ f
  have hb := hbest v ht
  have best : ‖u-zU‖ ≤ K.val*‖u-zQ‖ :=
    hb.trans_eq (congrArg (fun z => K.val*‖u-z‖) hv)
  have diff : ‖zU-zQ‖ ≤ (1+K.val)*‖u-zQ‖ := by
    have triangle : ‖zU-zQ‖ ≤ ‖zU-u‖+‖u-zQ‖ := by
      simpa only [dist_eq_norm] using dist_triangle zU u zQ
    rw [norm_sub_rev zU u] at triangle
    exact triangle.trans ((add_le_add best (le_refl _)).trans_eq (by ring))
  have rel := planeNVBCitedReliability_pooled_sq_internal P p k Cg Cr R Q x hxQ f hf hrel
  calc
    _ ≤ ((1+K.val)*‖u-zQ‖)^2 := pow_le_pow_left₀ (norm_nonneg _) diff 2
    _ = (1+K.val)^2*‖u-zQ‖^2 := mul_pow ..
    _ ≤ (1+K.val)^2*(2*R.val^2*η^2) := mul_le_mul_of_nonneg_left rel (sq_nonneg _)
    _ = _ := by ring

end SpaceTimeOptimality.Optimality
