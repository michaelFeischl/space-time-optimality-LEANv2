module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBTrialStageAmbientInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBMeasuredEstimatorInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSelectedGraphPointInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatActualSolutionResidualInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSpaceTimeRefinementInternal

/-! Unasserted use-site propositions for the manuscript-cited planar
quasi-best and reliability estimates, with the true two-part estimator. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0<n})
local notation "V₂" => SpatialH10 n₂ Ω
local notation "H₂" => SpatialL2 n₂ Ω
local notation "μT" => volume.restrict (Ioo (0:ℝ) T.val)

theorem planeNVBComparison_timeRefinement_internal
    (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (k : {q : ℕ // 2≤q}) (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c})
    (Q : P.ComparisonMeshInternal k Cg Cr) :
    P.time.IsEqualMSectionRefinement ⟨(k.val-2)+2,by omega⟩ Q.val.time := by
  simpa only [Nat.sub_add_cancel k.property] using
    (PlaneNVBSpaceTimeMeshV2.reachable_parent_internal Q.property.1).1

/-- The source collective temporal indicator, before pooling with the
spatial indicator, on the exact generated and finally admissible mesh. -/
noncomputable def planeNVBCitedTemporalEstimatorInternal
    (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
    (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c})
    (Q : P.ComparisonMeshInternal k Cg Cr)
    (x : V₂) (hx : x∈planeNVBConformingFESpace p
      (Q.val.spatial ⟨0,Q.val.time.slabCount_pos⟩))
    (f : Lp H₂ 2 μT) (hf : HeatModelLoadHasInitialH1 n₂ Ω T P.time f) : ℝ :=
  let hI := planeNVBComparison_timeRefinement_internal P k Cg Cr Q
  Real.sqrt (∑ i : Fin Q.val.time.slabCount,
    (Q.val.measuredLocalSqInternal P.time (k.val-2) hI p x hx f hf (.inl i)).val)

/-- The source collective physical spatial indicator on the same actual
selected solution as the temporal indicator. -/
noncomputable def planeNVBCitedSpatialEstimatorInternal
    (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
    (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c})
    (Q : P.ComparisonMeshInternal k Cg Cr)
    (x : V₂) (hx : x∈planeNVBConformingFESpace p
      (Q.val.spatial ⟨0,Q.val.time.slabCount_pos⟩))
    (f : Lp H₂ 2 μT) (_hf : HeatModelLoadHasInitialH1 n₂ Ω T P.time f) : ℝ :=
  Real.sqrt (∑ i : Fin Q.val.time.slabCount,
    ∑ n : Fin (Q.val.spatial i).val.leafNodes.length,
      (planeNVBSpatialIndicatorSqInternal Q.val.time Q.val.spatial (k.val-2) p x hx f i n).val)

/-- The exact all-comparator form of cited quasi-best approximation at one
generated admissible planar mesh. The comparator has the same actual H trace
as the selected physical solution. This Prop asserts no theorem by itself. -/
def PlaneNVBCitedQuasiBestAtInternal
    (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
    (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c})
    (Cbest : {c : ℝ // 0<c}) (Q : P.ComparisonMeshInternal k Cg Cr)
    (x : V₂) (hx : x∈planeNVBConformingFESpace p
      (Q.val.spatial ⟨0,Q.val.time.slabCount_pos⟩))
    (f : Lp H₂ 2 μT) : Prop :=
  ∀ v : Q.val.trialStageInternal p k,
    (heatAmbientGraphPointInternal n₂ Ω T (Q.val.trialStageAmbientInternal p k v).2).snd=x.value.val →
    ‖heatAmbientGraphPointInternal n₂ Ω T (heatActualSolutionInternal n₂ Ω T x f)-
      planeNVBSelectedGraphPointInternal Q.val.time Q.val.spatial (k.val-2) p x hx f‖ ≤
      Cbest.val*‖heatAmbientGraphPointInternal n₂ Ω T (heatActualSolutionInternal n₂ Ω T x f)-
        heatAmbientGraphPointInternal n₂ Ω T (Q.val.trialStageAmbientInternal p k v).2‖

/-- The manuscript reliability RHS is the sum of the collective temporal
and spatial indicators, before any pooled-estimator inequality. -/
def PlaneNVBCitedReliabilityAtInternal
    (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
    (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c})
    (Crel : {c : ℝ // 0<c}) (Q : P.ComparisonMeshInternal k Cg Cr)
    (x : V₂) (hx : x∈planeNVBConformingFESpace p
      (Q.val.spatial ⟨0,Q.val.time.slabCount_pos⟩))
    (f : Lp H₂ 2 μT) (hf : HeatModelLoadHasInitialH1 n₂ Ω T P.time f) : Prop :=
  ‖heatAmbientGraphPointInternal n₂ Ω T (heatActualSolutionInternal n₂ Ω T x f)-
    planeNVBSelectedGraphPointInternal Q.val.time Q.val.spatial (k.val-2) p x hx f‖ ≤
    Crel.val*(planeNVBCitedTemporalEstimatorInternal P p k Cg Cr Q x hx f hf+
      planeNVBCitedSpatialEstimatorInternal P p k Cg Cr Q x hx f hf)

/-- The source sum of two collective indicators controls the actually
measured pooled estimator with the sharp elementary √2 factor. -/
theorem planeNVBCitedReliability_pooled_sq_internal
    (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
    (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c})
    (Crel : {c : ℝ // 0<c}) (Q : P.ComparisonMeshInternal k Cg Cr)
    (x : V₂) (hx : x∈planeNVBConformingFESpace p
      (Q.val.spatial ⟨0,Q.val.time.slabCount_pos⟩))
    (f : Lp H₂ 2 μT) (hf : HeatModelLoadHasInitialH1 n₂ Ω T P.time f)
    (h : PlaneNVBCitedReliabilityAtInternal P p k Cg Cr Crel Q x hx f hf) :
    ‖heatAmbientGraphPointInternal n₂ Ω T (heatActualSolutionInternal n₂ Ω T x f)-
      planeNVBSelectedGraphPointInternal Q.val.time Q.val.spatial (k.val-2) p x hx f‖^2 ≤
      2*Crel.val^2*(Q.val.measuredEstimatorInternal P.time (k.val-2)
        (planeNVBComparison_timeRefinement_internal P k Cg Cr Q) p x hx f hf)^2 := by
  let hI := planeNVBComparison_timeRefinement_internal P k Cg Cr Q
  let t := ∑ i : Fin Q.val.time.slabCount,
    (Q.val.measuredLocalSqInternal P.time (k.val-2) hI p x hx f hf (.inl i)).val
  let s := ∑ i : Fin Q.val.time.slabCount,
    ∑ n : Fin (Q.val.spatial i).val.leafNodes.length,
      (planeNVBSpatialIndicatorSqInternal Q.val.time Q.val.spatial (k.val-2) p x hx f i n).val
  have ht : 0≤t := Finset.sum_nonneg (fun i _ => (Q.val.measuredLocalSqInternal P.time (k.val-2) hI p x hx f hf (.inl i)).property)
  have hs : 0≤s := Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun n _ =>
    (planeNVBSpatialIndicatorSqInternal Q.val.time Q.val.spatial (k.val-2) p x hx f i n).property))
  have ha : (Real.sqrt t+Real.sqrt s)^2≤2*(t+s) := by
    nlinarith only [sq_nonneg (Real.sqrt t-Real.sqrt s),Real.sq_sqrt ht,Real.sq_sqrt hs]
  have he := Q.val.measuredEstimator_sq_internal P.time (k.val-2) hI p x hx f hf
  rw [he]
  calc
    _ ≤ (Crel.val*(Real.sqrt t+Real.sqrt s))^2 :=
      pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = Crel.val^2*(Real.sqrt t+Real.sqrt s)^2 := mul_pow ..
    _ ≤ Crel.val^2*(2*(t+s)) := mul_le_mul_of_nonneg_left ha (sq_nonneg _)
    _ = _ := by ring

/-- The same source reliability bound in the algorithm's pooled estimator
with the explicit elementary √2 factor. -/
theorem planeNVBCitedReliability_pooled_internal
    (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
    (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c})
    (Crel : {c : ℝ // 0<c}) (Q : P.ComparisonMeshInternal k Cg Cr)
    (x : V₂) (hx : x∈planeNVBConformingFESpace p
      (Q.val.spatial ⟨0,Q.val.time.slabCount_pos⟩))
    (f : Lp H₂ 2 μT) (hf : HeatModelLoadHasInitialH1 n₂ Ω T P.time f)
    (h : PlaneNVBCitedReliabilityAtInternal P p k Cg Cr Crel Q x hx f hf) :
    ‖heatAmbientGraphPointInternal n₂ Ω T (heatActualSolutionInternal n₂ Ω T x f)-
      planeNVBSelectedGraphPointInternal Q.val.time Q.val.spatial (k.val-2) p x hx f‖ ≤
      Real.sqrt 2*Crel.val*(Q.val.measuredEstimatorInternal P.time (k.val-2)
        (planeNVBComparison_timeRefinement_internal P k Cg Cr Q) p x hx f hf) := by
  let η := Q.val.measuredEstimatorInternal P.time (k.val-2)
    (planeNVBComparison_timeRefinement_internal P k Cg Cr Q) p x hx f hf
  have hs := planeNVBCitedReliability_pooled_sq_internal P p k Cg Cr Crel Q x hx f hf h
  have hη : 0≤η := Q.val.measuredEstimator_nonneg_internal P.time (k.val-2)
    (planeNVBComparison_timeRefinement_internal P k Cg Cr Q) p x hx f hf
  have hR : 0≤Real.sqrt 2*Crel.val*η :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) Crel.property.le) hη
  have heq : (Real.sqrt 2*Crel.val*η)^2=2*Crel.val^2*η^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  rw [←heq] at hs
  nlinarith only [hs,norm_nonneg (heatAmbientGraphPointInternal n₂ Ω T
    (heatActualSolutionInternal n₂ Ω T x f)-
      planeNVBSelectedGraphPointInternal Q.val.time Q.val.spatial (k.val-2) p x hx f),hR]

end SpaceTimeOptimality.Optimality
