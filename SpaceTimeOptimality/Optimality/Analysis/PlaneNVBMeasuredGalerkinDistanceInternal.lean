module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBCitedErrorEstimatesInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBFirstSlabLiftingInternal

/-! The physical graph distance between any two planar comparison solves is
controlled by their measured estimators through their same exact heat solution. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
  [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0 < n})
local notation "V₂" => SpatialH10 n₂ Ω
local notation "μT" => volume.restrict (Ioo (0 : ℝ) T.val)

/-- Reliability compares arbitrary admissible physical solves from the same
initial data, even when neither mesh refines the other. -/
theorem planeNVBMeasuredGalerkinDistance_internal
    (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
    (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c}) (R : {c : ℝ // 0<c})
    (F Q : P.ComparisonMeshInternal k Cg Cr)
    (x : V₂) (hx : x∈planeNVBConformingFESpace p (P.spatial ⟨0,P.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 n₂ Ω) 2 μT) (hf : HeatModelLoadHasInitialH1 n₂ Ω T P.time f) :
    let hxF := PlaneNVBSpaceTimeMeshV2.first_fe_of_reachable_internal k F.property.1 p hx
    let hxQ := PlaneNVBSpaceTimeMeshV2.first_fe_of_reachable_internal k Q.property.1 p hx
    PlaneNVBCitedReliabilityAtInternal P p k Cg Cr R F x hxF f hf →
    PlaneNVBCitedReliabilityAtInternal P p k Cg Cr R Q x hxQ f hf →
    let zF := planeNVBSelectedGraphPointInternal F.val.time F.val.spatial (k.val-2) p x hxF f
    let zQ := planeNVBSelectedGraphPointInternal Q.val.time Q.val.spatial (k.val-2) p x hxQ f
    let ηF := F.val.measuredEstimatorInternal P.time (k.val-2)
      (planeNVBComparison_timeRefinement_internal P k Cg Cr F) p x hxF f hf
    let ηQ := Q.val.measuredEstimatorInternal P.time (k.val-2)
      (planeNVBComparison_timeRefinement_internal P k Cg Cr Q) p x hxQ f hf
    ‖zF-zQ‖ ≤ Real.sqrt 2*R.val*(ηF+ηQ) := by
  intro hxF hxQ hF hQ zF zQ ηF ηQ
  let u := heatAmbientGraphPointInternal n₂ Ω T (heatActualSolutionInternal n₂ Ω T x f)
  have fine := planeNVBCitedReliability_pooled_internal P p k Cg Cr R F x hxF f hf hF
  have comp := planeNVBCitedReliability_pooled_internal P p k Cg Cr R Q x hxQ f hf hQ
  calc
    _ ≤ ‖zF-u‖+‖u-zQ‖ := by simpa only [dist_eq_norm] using dist_triangle zF u zQ
    _ = ‖u-zF‖+‖u-zQ‖ := by rw [norm_sub_rev zF u]
    _ ≤ Real.sqrt 2*R.val*ηF+Real.sqrt 2*R.val*ηQ := add_le_add fine comp
    _ = _ := by ring

end SpaceTimeOptimality.Optimality
