module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBPhysicalBudgetDecision
public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBRetainedPathBudgetCountInternal

/-! A successful physical decision satisfies the measured test and the planar prism-count bound. -/

public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

theorem planeNVBPhysicalBudgetDecision_estimator_count_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    (uniformPatchBound : ∀ (g : ℕ) (uniformNode : PlaneNVBNode r),
      uniformNode ∈ (PlaneNVBRawForestMeshV2.fullGeneration a g).leafNodes →
      ({other : PlaneNVBNode r |
        other ∈ (PlaneNVBRawForestMeshV2.fullGeneration a g).leafNodes ∧
          segment ℝ ((a.nodeTriangle uniformNode).triangle.points 0)
              ((a.nodeTriangle uniformNode).triangle.points 2) ⊆
            (a.nodeTriangle other).triangle.closedInterior}).ncard ≤ 2)
    {T : {t : ℝ // 0 < t}}
    (P : TimePartition T) (F : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (j : ℕ) (p : {q : ℕ // 1 ≤ q})
    (x : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω)
    (hx : x ∈ planeNVBConformingFESpace p (F.spatial ⟨0, F.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hload : HeatModelLoadHasInitialH1 ⟨2, Nat.zero_lt_succ 1⟩ Ω T P f)
    (C : {C : Finset (ℝ × ℝ) //
      TimePartition.IsTimeForestCatalog ⟨j + 2, Nat.le_add_left 2 j⟩ P F.time C})
    (gStar : ℕ) (Cg : {c : ℝ // 1 ≤ c}) (Cr : {c : ℝ // 0 < c})
    (target : {t : NNReal // 0 < t})
    (initialBudget budget : {b : ℕ // 0 < b})
    (start state : PlaneNVBCappedSearchCatalogState a C.val) :
    let floor := fun I : {q : ℝ × ℝ // q ∈ C.val} =>
      a.slabFloor gStar Cg Cr
        ⟨I.val.2 - I.val.1,
          sub_pos.mpr (C.property.node_left_lt_right_internal I.val I.property)⟩
    let w := planeNVBCatalogSearchCellTruncatedPriceInternal P F.time F.spatial j p x hx f C
    (∀ node : {q : ℝ × ℝ // q ∈ C.val},
      Relation.ReflTransGen
        (fun before after : PlaneNVBCappedSearchState a =>
          ∃ action, PlaneNVBCappedSearchEvent (floor node) (w node) target before action after)
        ⟨initialBudget, .ready⟩ ⟨budget, start.stages node⟩) →
    Relation.ReflTransGen
      (fun before after : PlaneNVBCappedSearchCatalogState a C.val =>
        ∃ label : {q : ℝ × ℝ // q ∈ C.val} × Option (PlaneNVBCappedSearchAction r),
          PlaneNVBCappedSearchCatalogEvent C.val floor w target budget before label after)
      start state →
    ∀ (choice : Option (TimePartition.retainedTilings (tEnd:=T) state.retainedIntervalsInternal Cg))
      (U : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T),
      IsPlaneNVBPhysicalBudgetDecision P F j p x hx f hload C state Cg target budget choice (some U) →
      ∃ (href : P.IsEqualMSectionRefinement ⟨j+2,Nat.le_add_left 2 j⟩ U.time)
        (hxU : x∈planeNVBConformingFESpace p (U.spatial ⟨0,U.time.slabCount_pos⟩)),
        U.physicalMeasuredEstimator P j href p x hxU f hload≤(target.val : ℝ) ∧
          U.prismCount≤6*budget.val := by
  intro floor w init hist choice U decision
  rcases choice with _ | path
  · exact False.elim (Option.some_ne_none _ decision.2.2)
  · obtain ⟨_,_,branches⟩ := decision
    rcases branches with ⟨_,absurdEq⟩ | ⟨cheap,href,hxU,answer⟩
    · cases absurdEq
    · rcases answer with ⟨measured,accepted⟩ | ⟨_,absurdEq⟩
      · obtain rfl := Option.some.inj accepted
        exact ⟨href,hxU,measured,planeNVBRetainedPath_physicalCount_of_score_test_internal
          uniformPatchBound P F j p x hx f hload C gStar Cg Cr target initialBudget budget start state
            init hist path cheap⟩
      · cases absurdEq

end SpaceTimeOptimality.Optimality
