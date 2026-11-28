module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBPhysicalBudgetDecision
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBPhysicalEstimatorIdentificationInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBCitedAffordableForcesMeasuredInternal

/-! An affordable accurate competitor forces every physical budget decision to accept. -/

public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

/-- A completed decision accepts its own tie whenever all minimizing candidates pass. -/
theorem planeNVBPhysicalBudgetDecision_accepts_of_all_minima_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (P : TimePartition T) (F : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (j : ℕ) (p : {q : ℕ // 1≤q}) (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hx : x∈planeNVBConformingFESpace p (F.spatial ⟨0,F.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 ⟨2,Nat.zero_lt_succ 1⟩ Ω T P f)
    (C : {c : Finset (ℝ × ℝ) // TimePartition.IsTimeForestCatalog ⟨j+2,Nat.le_add_left 2 j⟩ P F.time c})
    (state : PlaneNVBCappedSearchCatalogState a C.val) (Cg : {c : ℝ // 1≤c})
    (target : {c : NNReal // 0<c}) (budget : {b : ℕ // 0<b}) :
  let ready : PlaneNVBCappedSearchState a := ⟨budget,.ready⟩
  let β : {c : NNReal // 0<c} := ⟨ready.price target,ready.price_pos target⟩
  let score := planeNVBPhysicalRetainedPathScore P F j p x hx f hf C state Cg β
  let paths := TimePartition.retainedTilings (tEnd:=T) state.retainedIntervalsInternal Cg
  (∃ m : paths,∀ other : paths,score m≤score other) →
  (∀ m : paths,(∀ other : paths,score m≤score other) →
    score m≤target.val^2 ∧
    let U := planeNVBRetainedPathRealization state Cg m
    ∀ (href : P.IsEqualMSectionRefinement ⟨j+2,Nat.le_add_left 2 j⟩ U.time)
      (hxU : x∈planeNVBConformingFESpace p (U.spatial ⟨0,U.time.slabCount_pos⟩)),
      U.physicalMeasuredEstimator P j href p x hxU f hf ≤ (target.val : ℝ) ∧
        U.prismCount ≤ 6*budget.val) →
  ∀ choice accepted,IsPlaneNVBPhysicalBudgetDecision P F j p x hx f hf C state Cg target budget choice accepted →
    ∃ m : paths,choice=some m ∧ accepted=some (planeNVBRetainedPathRealization state Cg m) ∧
      (planeNVBRetainedPathRealization state Cg m).prismCount≤6*budget.val := by
  intro ready β score paths attained bound choice accepted decision
  rcases choice with _ | m
  · obtain ⟨m,_⟩ := attained
    have empty : paths=∅ := decision.2.1
    exact False.elim (Set.notMem_empty m.val (empty ▸ m.property))
  · obtain ⟨_,least,branches⟩ := decision
    obtain ⟨cheap,measured⟩ := bound m least
    rcases branches with ⟨tooLarge,_⟩ | ⟨_,href,hxU,answer⟩
    · exact False.elim ((not_lt_of_ge cheap) tooLarge)
    · obtain ⟨pass,count⟩ := measured href hxU
      rcases answer with ⟨_,accept⟩ | ⟨tooLarge,_⟩
      · exact ⟨m,rfl,accept,count⟩
      · exact False.elim ((not_lt_of_ge pass) tooLarge)

variable {Ω : Opens NVBPlane} {r : ℕ} [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0<n})
theorem planeNVBCited_affordable_forces_acceptance_internal
    (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r) (p : {q : ℕ // 1≤q}) (j : ℕ)
    (Cs : {c : ℝ // 0<c}) (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c})
    (uniformPatchBound : ∀ (g : ℕ) (uniformNode : PlaneNVBNode r),
      uniformNode ∈ (PlaneNVBRawForestMeshV2.fullGeneration a g).leafNodes →
      ({other : PlaneNVBNode r |
        other ∈ (PlaneNVBRawForestMeshV2.fullGeneration a g).leafNodes ∧
          segment ℝ ((a.nodeTriangle uniformNode).triangle.points 0)
              ((a.nodeTriangle uniformNode).triangle.points 2) ⊆
            (a.nodeTriangle other).triangle.closedInterior}).ncard ≤ 2)
    (hve : PlaneNVBLocalVeeserFamilyInternal a p) (sz : PlaneNVBLocalScottZhangFamilyInternal a p) :
    PlaneNVBCitedUniformReliabilityInternal (a:=a) p (⟨j+2,Nat.le_add_left 2 j⟩ : {q : ℕ // 2≤q}) →
    PlaneNVBCitedUniformQuasiBestInternal (a:=a) p (⟨j+2,Nat.le_add_left 2 j⟩ : {q : ℕ // 2≤q}) Cs Cg Cr →
    ∀ (T : {t : ℝ // 0<t}) (gStar : ℕ),
    ∃ K : {c : ℝ // 1<c}, ∀ (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
      (base : ∀ i,Relation.ReflTransGen PlaneNVBMeshV2.FixedPatchStep (P.spatial i) (PlaneNVBMeshV2.fullGeneration a gStar))
      (F : P.ComparisonMeshInternal (⟨j+2,Nat.le_add_left 2 j⟩ : {q : ℕ // 2≤q}) Cg Cr),
    ∃ R : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a,
      (∀ z : PlaneNVBNode r,PlaneNVBTree.isInternalAt (R.val.refinement z.root) z.path ↔
        ∃ q,PlaneNVBTree.isInternalAt ((F.val.spatial q).val.refinement z.root) z.path) ∧
      ∀ (_ : F.val.UsesMassProjectorStabilityInternal p Cs) (_ : R.FullMassProjectorStabilityAtInternal p Cs)
        (x : SpatialH10 n₂ Ω) (hx : x∈planeNVBConformingFESpace p (P.spatial ⟨0,P.time.slabCount_pos⟩))
        (f : Lp (SpatialL2 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val))) (hf : HeatModelLoadHasInitialH1 n₂ Ω T P.time f)
        (C : {c : Finset (ℝ × ℝ) // TimePartition.IsTimeForestCatalog (⟨j+2,Nat.le_add_left 2 j⟩ : {q : ℕ // 2≤q}) P.time F.val.time c})
        (target : {t : NNReal // 0<t}) (budget : {b : ℕ // 0<b}) (start state : PlaneNVBCappedSearchCatalogState a C.val),
      let hxF : x∈planeNVBConformingFESpace p (F.val.spatial ⟨0,F.val.time.slabCount_pos⟩) := PlaneNVBSpaceTimeMeshV2.first_fe_of_reachable_internal (⟨j+2,Nat.le_add_left 2 j⟩ : {q : ℕ // 2≤q}) F.property.1 p hx
      let floor := fun I : {q : ℝ × ℝ // q∈C.val} => a.slabFloor gStar Cg Cr
        ⟨I.val.2-I.val.1,sub_pos.mpr (C.property.node_left_lt_right_internal I.val I.property)⟩
      let w := planeNVBCatalogSearchCellTruncatedPriceInternal P.time F.val.time F.val.spatial j p x hxF f C
      let initialBudget : {b : ℕ // 0<b} := ⟨P.prismCount,P.prismCount_pos_internal⟩
      start.pending=Finset.univ →
      (∀ node,Relation.ReflTransGen (fun b e : PlaneNVBCappedSearchState a =>
        ∃ label,PlaneNVBCappedSearchEvent (floor node) (w node) target b label e)
        ⟨initialBudget,.ready⟩ ⟨budget,start.stages node⟩) →
      Relation.ReflTransGen (fun b e : PlaneNVBCappedSearchCatalogState a C.val =>
        ∃ label,PlaneNVBCappedSearchCatalogEvent C.val floor w target budget b label e) start state →
      state.pending=∅ →
      let β : {c : NNReal // 0<c} := ⟨(⟨budget,.ready⟩ : PlaneNVBCappedSearchState a).price target,
        (⟨budget,.ready⟩ : PlaneNVBCappedSearchState a).price_pos target⟩
      let paths : Set (TimePartition T) := TimePartition.retainedTilings (tEnd:=T) state.retainedIntervalsInternal Cg
      let score : paths → NNReal := planeNVBPhysicalRetainedPathScore P.time F.val j p x hxF f hf C state Cg β
      let ηF : ℝ := F.val.measuredEstimatorInternal P.time j (planeNVBComparison_timeRefinement_internal P (⟨j+2,Nat.le_add_left 2 j⟩ : {q : ℕ // 2≤q}) Cg Cr F) p x hxF f hf
      ηF≤(target.val : ℝ)/K.val →
      ∀ (Q : P.ComparisonMeshInternal (⟨j+2,Nat.le_add_left 2 j⟩ : {q : ℕ // 2≤q}) Cg Cr),Q.val.UsesMassProjectorStabilityInternal p Cs →
      let hxQ : x∈planeNVBConformingFESpace p (Q.val.spatial ⟨0,Q.val.time.slabCount_pos⟩) := PlaneNVBSpaceTimeMeshV2.first_fe_of_reachable_internal (⟨j+2,Nat.le_add_left 2 j⟩ : {q : ℕ // 2≤q}) Q.property.1 p hx
      Q.val.measuredEstimatorInternal P.time j (planeNVBComparison_timeRefinement_internal P (⟨j+2,Nat.le_add_left 2 j⟩ : {q : ℕ // 2≤q}) Cg Cr Q) p x hxQ f hf≤(target.val : ℝ)/K.val →
      (Q.val.prismCount : ℝ)≤(budget.val : ℝ)/K.val →
      (∀ path : paths,(∀ other : paths,score path≤score other) → score path≤target.val^2 →
      let node := fun i : Fin path.val.slabCount => (⟨(path.val.cut i.castSucc,path.val.cut i.succ),
        state.retainedIntervals_subset_catalog_internal (path.property.2 i)⟩ : {q : ℝ × ℝ // q∈C.val})
      let core := fun i => ((state.retainedMemoryOption (node i)).get
        (state.retainedMemoryOption_isSome_of_mem_internal (node i) (path.property.2 i))).mesh
      let U := planeNVBRetainedPathRealization state Cg path
      U.UsesMassProjectorStabilityInternal p Cs ∧
      (∀ i,(core i).localMassProjectorStableInternal p Cs.val) ∧
      (∀ i,((core (overlayPrevIndex i)).overlay (core i)).localMassProjectorStableInternal p Cs.val) ∧
      (∀ i,((core i).overlay (core (overlayNextIndex i))).localMassProjectorStableInternal p Cs.val)) →
      ∀ choice accepted,IsPlaneNVBPhysicalBudgetDecision P.time F.val j p x hxF f hf C state Cg target budget choice accepted →
        ∃ m : paths,choice=some m ∧ accepted=some (planeNVBRetainedPathRealization state Cg m) ∧
          (planeNVBRetainedPathRealization state Cg m).prismCount≤6*budget.val := by
  intro reliable best T gStar
  obtain ⟨K,all⟩ := planeNVBCited_affordable_forces_measured_internal a p j Cs Cg Cr uniformPatchBound hve sz reliable best T gStar
  refine ⟨K,?_⟩
  intro P base F
  obtain ⟨R,hR,each⟩ := all P base F
  refine ⟨R,hR,?_⟩
  intro sF sR x hx f hf C target budget start state hxF floor w initialBudget pending init hist done β paths score ηF
    smallF Q sQ hxQ smallQ sizeQ stable
  obtain ⟨attained,forces⟩ := each sF sR x hx f hf C target budget start state pending init hist done smallF Q sQ smallQ sizeQ
  apply planeNVBPhysicalBudgetDecision_accepts_of_all_minima_internal P.time F.val j p x hxF f hf C state Cg target budget attained
  intro m least
  obtain ⟨cheap,check⟩ := forces m least
  refine ⟨cheap,?_⟩
  intro U href hxU
  obtain ⟨sU,sC,sL,sR'⟩ := stable m least cheap
  obtain ⟨V,hV,hm,hn⟩ := check sU sC sL sR'
  have same (A B : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T) (h : A=B)
      (hrA : P.time.IsEqualMSectionRefinement ⟨j+2,Nat.le_add_left 2 j⟩ A.time)
      (hrB : P.time.IsEqualMSectionRefinement ⟨j+2,Nat.le_add_left 2 j⟩ B.time)
      (ha : x∈planeNVBConformingFESpace p (A.spatial ⟨0,A.time.slabCount_pos⟩))
      (hb : x∈planeNVBConformingFESpace p (B.spatial ⟨0,B.time.slabCount_pos⟩)) :
      A.physicalMeasuredEstimator P.time j hrA p x ha f hf=B.measuredEstimatorInternal P.time j hrB p x hb f hf := by
    subst B
    exact PlaneNVBSpaceTimeMeshV2.physicalMeasuredEstimator_eq_measuredEstimator_internal A P.time j hrA p x ha f hf
  exact ⟨(same U V.val hV.symm href _ hxU _).le.trans hm,(congrArg (fun M => PlaneNVBSpaceTimeMeshV2.prismCount M) hV.symm).le.trans hn⟩

end SpaceTimeOptimality.Optimality
