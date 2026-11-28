module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBPhysicalMeasuredEstimator
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSelectedTrialEstimatorInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBProjectedTimeTrialMembershipInternal

/-! Identification of the actual local and pooled physical estimators on the entire data carrier. -/

public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality.PlaneNVBSpaceTimeMeshV2

theorem physicalLocalIndicatorSq_eq_measuredLocalSq_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (I₀ : TimePartition T) (j : ℕ) (hI : I₀.IsEqualMSectionRefinement ⟨j+2,Nat.le_add_left 2 j⟩ Q.time)
    (p : {n : ℕ // 1≤n}) (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hx : x∈planeNVBConformingFESpace p (Q.spatial ⟨0,Q.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 ⟨2,Nat.zero_lt_succ 1⟩ Ω T I₀ f) :
    Q.physicalLocalIndicatorSq I₀ j hI p x hx f hf = Q.measuredLocalSqInternal I₀ j hI p x hx f hf := by
  let k : {n : ℕ // 2≤n} := ⟨j+2,Nat.le_add_left 2 j⟩
  let trial : Q.trialStageInternal p k :=
    ⟨(planeNVB_projectedTime_existsUnique_internal Q.time Q.spatial j p x hx f).choose,
      Q.selectedPolynomial_mem_trialStage_internal p j x hx f⟩
  have htrial : (Q.selectedAmbient_existsUnique_fullTrial_internal p j x hx f).choose=trial :=
    Subtype.ext (Q.selectedAmbient_existsUnique_fullTrial_internal p j x hx f).choose_spec.1.1
  have lifts := Q.selectedFullTrial_slabLift_eq_internal p j x hx f
  dsimp only at lifts
  rw [htrial] at lifts
  funext tag
  rcases tag with i | ⟨i,n⟩
  · change planeNVBFETimeIndicatorSqInternal I₀ Q.time j hI Q.spatial p i
      (Q.trialStage_existsUnique_slabTrial_internal p k trial i).choose f hf = _
    rw [lifts]
    exact planeNVBFETimeIndicatorSq_selected_internal I₀ Q.time j hI Q.spatial p i f hf x hx
  · change planeNVBFEPrismSpatialIndicatorSqInternal Q.time Q.spatial p k i
      (Q.trialStage_existsUnique_slabTrial_internal p k trial i).choose f n = _
    rw [lifts]
    exact planeNVBFEPrismSpatialIndicatorSq_selected_internal Q.time Q.spatial j p x hx f i n

theorem physicalMeasuredEstimator_eq_measuredEstimator_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (I₀ : TimePartition T) (j : ℕ) (hI : I₀.IsEqualMSectionRefinement ⟨j+2,Nat.le_add_left 2 j⟩ Q.time)
    (p : {n : ℕ // 1≤n}) (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hx : x∈planeNVBConformingFESpace p (Q.spatial ⟨0,Q.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 ⟨2,Nat.zero_lt_succ 1⟩ Ω T I₀ f) :
    Q.physicalMeasuredEstimator I₀ j hI p x hx f hf=Q.measuredEstimatorInternal I₀ j hI p x hx f hf := by
  unfold physicalMeasuredEstimator measuredEstimatorInternal
  rw [physicalLocalIndicatorSq_eq_measuredLocalSq_internal]
  rfl

end SpaceTimeOptimality.Optimality.PlaneNVBSpaceTimeMeshV2
