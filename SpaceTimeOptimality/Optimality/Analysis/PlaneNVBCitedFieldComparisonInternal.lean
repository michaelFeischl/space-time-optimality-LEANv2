module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBCitedUniformErrorEstimatesInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBProjectedTimeTrialMembershipInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBTemporalGraphPerturbationInternal

public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

private theorem canonicalAmbient_eq_selected
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1 ≤ q}) (j : ℕ)
    (x : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω)
    (hx : x ∈ planeNVBConformingFESpace p (Q.spatial ⟨0,Q.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val))) :
    let k : {q : ℕ // 2 ≤ q} := ⟨j + 2, Nat.le_add_left 2 j⟩
    let B := (planeNVB_projectedTime_existsUnique_internal Q.time Q.spatial j p x hx f).choose
    let trial : Q.trialStageInternal p k :=
      ⟨B, Q.selectedPolynomial_mem_trialStage_internal p j x hx f⟩
    (Q.trialStageAmbientInternal p k trial).2 =
      planeNVBSelectedAmbientXInternal Q.time Q.spatial j p x hx f := by
  intro k B trial
  let hB := (planeNVB_projectedTime_existsUnique_internal Q.time Q.spatial j p x hx f).choose_spec.1
  let cont := heatPhysicalProjectedTime_continuousRepresentative_internal
    ⟨2, Nat.zero_lt_succ 1⟩ Ω Q.time j _ _ x f B hB
  let ambient := heatPhysicalProjectedTime_ambient_existsUnique_internal
    ⟨2, Nat.zero_lt_succ 1⟩ Ω Q.time j _ _ x f B hB
  have he := (Q.trialStage_ambient_existsUnique_internal p k trial).choose_spec.2
    (cont.choose, planeNVBSelectedAmbientXInternal Q.time Q.spatial j p x hx f)
    ⟨cont.choose_spec.1, ambient.choose_spec.1⟩
  exact (congrArg Prod.snd he).symm

/-- The same canonical selected fields on two actual comparison meshes satisfy
an L²(V) difference bound from the cited uniform reliability input. -/
theorem planeNVBCitedFieldComparison_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (reliable : PlaneNVBCitedUniformReliabilityInternal (a := a) p k) :
    ∃ R : {c : ℝ // 0 < c}, ∀ (Cstb : {c : ℝ // 0 < c})
      {T : {t : ℝ // 0 < t}}
      (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
      (Cg : {c : ℝ // 1 ≤ c}) (Cr : {c : ℝ // 0 < c})
      (F Q : P.ComparisonMeshInternal k Cg Cr),
      F.val.UsesMassProjectorStabilityInternal p Cstb →
      Q.val.UsesMassProjectorStabilityInternal p Cstb →
      ∀ (x : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω)
        (hxF : x ∈ planeNVBConformingFESpace p (F.val.spatial ⟨0,F.val.time.slabCount_pos⟩))
        (hxQ : x ∈ planeNVBConformingFESpace p (Q.val.spatial ⟨0,Q.val.time.slabCount_pos⟩))
        (f : Lp (SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
          (volume.restrict (Ioo 0 T.val)))
        (hf : HeatModelLoadHasInitialH1 ⟨2, Nat.zero_lt_succ 1⟩ Ω T P.time f),
      let j := k.val - 2
      let k' : {q : ℕ // 2 ≤ q} := ⟨j + 2, Nat.le_add_left 2 j⟩
      let PF := (planeNVB_projectedTime_existsUnique_internal F.val.time F.val.spatial j p x hxF f).choose
      let PQ := (planeNVB_projectedTime_existsUnique_internal Q.val.time Q.val.spatial j p x hxQ f).choose
      let vF : F.val.trialStageInternal p k' :=
        ⟨PF, F.val.selectedPolynomial_mem_trialStage_internal p j x hxF f⟩
      let vQ : Q.val.trialStageInternal p k' :=
        ⟨PQ, Q.val.selectedPolynomial_mem_trialStage_internal p j x hxQ f⟩
      let uF := (F.val.trialStageAmbientInternal p k' vF).2.val.1
      let uQ := (Q.val.trialStageAmbientInternal p k' vQ).2.val.1
      ‖uF - uQ‖^2 ≤ 4 * R.val^2 *
        ((F.val.measuredEstimatorInternal P.time j
          (planeNVBComparison_timeRefinement_internal P k Cg Cr F) p x hxF f hf)^2 +
         (Q.val.measuredEstimatorInternal P.time j
          (planeNVBComparison_timeRefinement_internal P k Cg Cr Q) p x hxQ f hf)^2) := by
  obtain ⟨R,hR⟩ := reliable
  refine ⟨R,?_⟩
  intro Cstb T P Cg Cr F Q hsitesF hsitesQ x hxF hxQ f hf j k' PF PQ vF vQ uF uQ
  let u := heatAmbientGraphPointInternal ⟨2, Nat.zero_lt_succ 1⟩ Ω T
    (heatActualSolutionInternal ⟨2, Nat.zero_lt_succ 1⟩ Ω T x f)
  let zF := planeNVBSelectedGraphPointInternal F.val.time F.val.spatial j p x hxF f
  let zQ := planeNVBSelectedGraphPointInternal Q.val.time Q.val.spatial j p x hxQ f
  let ηF := F.val.measuredEstimatorInternal P.time j
    (planeNVBComparison_timeRefinement_internal P k Cg Cr F) p x hxF f hf
  let ηQ := Q.val.measuredEstimatorInternal P.time j
    (planeNVBComparison_timeRefinement_internal P k Cg Cr Q) p x hxQ f hf
  have hF : ‖u-zF‖^2 ≤ 2*R.val^2*ηF^2 :=
    planeNVBCitedReliability_pooled_sq_internal P p k Cg Cr R F x hxF f hf
      (hR Cstb P Cg Cr F hsitesF x hxF f hf)
  have hQ : ‖u-zQ‖^2 ≤ 2*R.val^2*ηQ^2 :=
    planeNVBCitedReliability_pooled_sq_internal P p k Cg Cr R Q x hxQ f hf
      (hR Cstb P Cg Cr Q hsitesQ x hxQ f hf)
  have hvalueF : uF = (planeNVBSelectedAmbientXInternal F.val.time F.val.spatial j p x hxF f).val.1 :=
    congrArg (fun X => X.val.1) (canonicalAmbient_eq_selected F.val p j x hxF f)
  have hvalueQ : uQ = (planeNVBSelectedAmbientXInternal Q.val.time Q.val.spatial j p x hxQ f).val.1 :=
    congrArg (fun X => X.val.1) (canonicalAmbient_eq_selected Q.val p j x hxQ f)
  have hcoord : ‖uF-uQ‖^2 ≤ ‖zF-zQ‖^2 := by
    rw [hvalueF,hvalueQ]
    exact planeNVBSelectedGraph_valueDiff_sq_le_internal Q.val.time F.val.time
      Q.val.spatial F.val.spatial j p x hxQ hxF f
  have htri : ‖zF-zQ‖ ≤ ‖u-zF‖+‖u-zQ‖ := by
    calc
      _ = ‖(u-zQ)-(u-zF)‖ := by congr 1; abel
      _ ≤ ‖u-zQ‖+‖u-zF‖ := norm_sub_le _ _
      _ = _ := add_comm _ _
  have hsquare : ‖zF-zQ‖^2 ≤ 2*(‖u-zF‖^2+‖u-zQ‖^2) := by
    have h := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith only [h,sq_nonneg (‖u-zF‖-‖u-zQ‖)]
  calc
    ‖uF-uQ‖^2 ≤ ‖zF-zQ‖^2 := hcoord
    _ ≤ 2*(‖u-zF‖^2+‖u-zQ‖^2) := hsquare
    _ ≤ 2*(2*R.val^2*ηF^2+2*R.val^2*ηQ^2) :=
      mul_le_mul_of_nonneg_left (add_le_add hF hQ) (by norm_num)
    _ = 4*R.val^2*(ηF^2+ηQ^2) := by ring

end SpaceTimeOptimality.Optimality
