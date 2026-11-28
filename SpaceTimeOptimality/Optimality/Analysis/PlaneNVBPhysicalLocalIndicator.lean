module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBTrialStageSlabTrialInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBProjectedTimeTrialMembershipInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFETimeIndicatorCharacterization
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFEPrismSpatialIndicator

/-! The squared temporal or prism indicator of the selected planar Radau solve. -/
public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality.PlaneNVBSpaceTimeMeshV2

/-- Use the same selected physical solution for every slab and prism, with the
original forcing in both the Radau data oscillation and the spatial residual. -/
@[expose] noncomputable def physicalLocalIndicatorSq
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (I₀ : TimePartition T) (j : ℕ) (hI : I₀.IsEqualMSectionRefinement ⟨j+2,Nat.le_add_left 2 j⟩ Q.time)
    (p : {n : ℕ // 1≤n}) (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hx : x∈planeNVBConformingFESpace p (Q.spatial ⟨0,Q.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 ⟨2,Nat.zero_lt_succ 1⟩ Ω T I₀ f) :
    (Fin Q.time.slabCount ⊕ (Σ i : Fin Q.time.slabCount,Fin (Q.spatial i).val.leafNodes.length)) → NNReal :=
  let k : {n : ℕ // 2≤n} := ⟨j+2,Nat.le_add_left 2 j⟩
  let poly := (planeNVB_projectedTime_existsUnique_internal Q.time Q.spatial j p x hx f).choose
  let trial : Q.trialStageInternal p k := ⟨poly,Q.selectedPolynomial_mem_trialStage_internal p j x hx f⟩
  let slab := fun i => (Q.trialStage_existsUnique_slabTrial_internal p k trial i).choose
  Sum.elim (fun i => planeNVBFETimeIndicatorSqInternal I₀ Q.time j hI Q.spatial p i (slab i) f hf)
    (fun q => planeNVBFEPrismSpatialIndicatorSqInternal Q.time Q.spatial p k q.1 (slab q.1) f q.2)

end SpaceTimeOptimality.Optimality.PlaneNVBSpaceTimeMeshV2
