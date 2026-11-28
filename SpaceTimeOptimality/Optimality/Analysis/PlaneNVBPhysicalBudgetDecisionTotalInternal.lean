module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBPhysicalBudgetDecision
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBRetainedPathRealizedComparisonInternal
public import SpaceTimeOptimality.Optimality.Temporal.RetainedTilingDependentScoreInternal

/-! Every completed legal physical budget has a decision, for every minimizing tie. -/
public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

/-- The actual base datum is admissible on every realized retained path. A
completed initialized or resumed worklist therefore executes every minimizing
tie, or records the empty feasible set. No estimate or future success is assumed. -/
theorem planeNVBPhysicalBudgetDecision_exists_of_completed_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (P F : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (j : ℕ) (p : {q : ℕ // 1≤q}) (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hx0 : x∈planeNVBConformingFESpace p (P.spatial ⟨0,P.time.slabCount_pos⟩))
    (hxF : x∈planeNVBConformingFESpace p (F.spatial ⟨0,F.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 ⟨2,Nat.zero_lt_succ 1⟩ Ω T P.time f)
    (C : {c : Finset (ℝ × ℝ) // TimePartition.IsTimeForestCatalog ⟨j+2,Nat.le_add_left 2 j⟩ P.time F.time c})
    (gStar : ℕ) (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c})
    (base : ∀ i,Relation.ReflTransGen PlaneNVBMeshV2.FixedPatchStep
      (P.spatial i) (PlaneNVBMeshV2.fullGeneration a gStar))
    (target : {c : NNReal // 0<c}) (initialBudget budget : {b : ℕ // 0<b})
    (start state : PlaneNVBCappedSearchCatalogState a C.val) :
    let floor := fun I : {q : ℝ × ℝ // q∈C.val} => a.slabFloor gStar Cg Cr
      ⟨I.val.2-I.val.1,sub_pos.mpr (C.property.node_left_lt_right_internal I.val I.property)⟩
    let w := planeNVBCatalogSearchCellTruncatedPriceInternal P.time F.time F.spatial j p x hxF f C
    let ready : PlaneNVBCappedSearchState a := ⟨budget,.ready⟩
    let β : {c : NNReal // 0<c} := ⟨ready.price target,ready.price_pos target⟩
    let score := planeNVBPhysicalRetainedPathScore P.time F j p x hxF f hf C state Cg β
    (∀ node,Relation.ReflTransGen (fun b e : PlaneNVBCappedSearchState a =>
      ∃ label,PlaneNVBCappedSearchEvent (floor node) (w node) target b label e)
      ⟨initialBudget,.ready⟩ ⟨budget,start.stages node⟩) →
    Relation.ReflTransGen (fun b e : PlaneNVBCappedSearchCatalogState a C.val =>
      ∃ label,PlaneNVBCappedSearchCatalogEvent C.val floor w target budget b label e) start state →
    state.pending=∅ →
    (∃ chosen accepted,
      IsPlaneNVBPhysicalBudgetDecision P.time F j p x hxF f hf C state Cg target budget chosen accepted) ∧
    ((TimePartition.retainedTilings (tEnd:=T) state.retainedIntervalsInternal Cg)=∅ →
      IsPlaneNVBPhysicalBudgetDecision P.time F j p x hxF f hf C state Cg target budget none none) ∧
    (∀ path : TimePartition.retainedTilings (tEnd:=T) state.retainedIntervalsInternal Cg,
      (∀ competitor,score path≤score competitor) → ∃ accepted,
        IsPlaneNVBPhysicalBudgetDecision P.time F j p x hxF f hf C state Cg target budget (some path) accepted) := by
  classical
  intro floor w ready β score init history completed
  have emptyDecision
      (empty : (TimePartition.retainedTilings (tEnd:=T) state.retainedIntervalsInternal Cg)=∅) :
      IsPlaneNVBPhysicalBudgetDecision P.time F j p x hxF f hf C state Cg target budget none none :=
    ⟨completed,empty,rfl⟩
  have everyTie
      (path : TimePartition.retainedTilings (tEnd:=T) state.retainedIntervalsInternal Cg)
      (minimal : ∀ competitor,score path≤score competitor) :
      ∃ accepted,IsPlaneNVBPhysicalBudgetDecision P.time F j p x hxF f hf C state Cg target budget
        (some path) accepted := by
    by_cases low : score path≤target.val^2
    · obtain ⟨_,_,_,⟨V,eqV⟩,_⟩ := planeNVBRetainedPath_realizedComparison_internal P F.time
        ⟨j+2,Nat.le_add_left 2 j⟩ C.property gStar Cg Cr base w target initialBudget budget
        start state init history path
      let U := planeNVBRetainedPathRealization state Cg path
      change V.val=U at eqV
      have href : P.time.IsEqualMSectionRefinement ⟨j+2,Nat.le_add_left 2 j⟩ U.time := by
        rw [← eqV]
        exact (PlaneNVBSpaceTimeMeshV2.reachable_parent_internal V.property.1).1
      have hxU : x∈planeNVBConformingFESpace p (U.spatial ⟨0,U.time.slabCount_pos⟩) := by
        rw [← eqV]
        exact PlaneNVBSpaceTimeMeshV2.first_fe_of_reachable_internal _ V.property.1 p hx0
      let η := U.physicalMeasuredEstimator P.time j href p x hxU f hf
      by_cases small : η≤(target.val : ℝ)
      · exact ⟨some U,completed,minimal,Or.inr ⟨low,href,hxU,Or.inl ⟨small,rfl⟩⟩⟩
      · exact ⟨none,completed,minimal,Or.inr ⟨low,href,hxU,Or.inr ⟨lt_of_not_ge small,rfl⟩⟩⟩
    · exact ⟨none,completed,minimal,Or.inl ⟨lt_of_not_ge low,rfl⟩⟩
  refine ⟨?_,emptyDecision,everyTie⟩
  rcases TimePartition.retainedTilingDependentScore_minimum_internal
      state.retainedIntervalsInternal Cg score with ⟨empty,_⟩ | ⟨path,_,minimal⟩
  · exact ⟨none,none,emptyDecision empty⟩
  · obtain ⟨accepted,decision⟩ := everyTie path minimal
    exact ⟨some path,accepted,decision⟩

end SpaceTimeOptimality.Optimality
