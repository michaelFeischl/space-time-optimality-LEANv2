module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBPhysicalAffordableAcceptanceInternal
public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBPhysicalCoarseningHistoryInternal
public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCatalogLiveStepsWellFoundedInternal

/-! Well-foundedness of all initialized physical coarsening steps once the fine mesh meets its target. -/

public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0<n})

theorem planeNVBCited_physical_coarsening_wellFounded_internal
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
        (target : {t : NNReal // 0<t}),
      let hxF : x∈planeNVBConformingFESpace p (F.val.spatial ⟨0,F.val.time.slabCount_pos⟩) := PlaneNVBSpaceTimeMeshV2.first_fe_of_reachable_internal (⟨j+2,Nat.le_add_left 2 j⟩ : {q : ℕ // 2≤q}) F.property.1 p hx
      let floor := fun I : {q : ℝ × ℝ // q∈C.val} => a.slabFloor gStar Cg Cr
        ⟨I.val.2-I.val.1,sub_pos.mpr (C.property.node_left_lt_right_internal I.val I.property)⟩
      let w := planeNVBCatalogSearchCellTruncatedPriceInternal P.time F.val.time F.val.spatial j p x hxF f C
      let initialBudget : {b : ℕ // 0<b} := ⟨P.prismCount,P.prismCount_pos_internal⟩
      let Live := {b : ℕ // 0<b} × PlaneNVBCappedSearchCatalogState a C.val
      let initial : Live := (initialBudget,PlaneNVBCappedSearchCatalogState.initial a C.val)
      let step := fun u v : Live => IsPlaneNVBPhysicalCoarseningStep P.time F.val j p x hxF f hf C gStar Cg Cr target (.inl u) (.inl v)
      let ηF : ℝ := F.val.measuredEstimatorInternal P.time j (planeNVBComparison_timeRefinement_internal P (⟨j+2,Nat.le_add_left 2 j⟩ : {q : ℕ // 2≤q}) Cg Cr F) p x hxF f hf
      ηF≤(target.val : ℝ)/K.val →
      (∀ u : Live,Relation.ReflTransGen step initial u → u.2.pending=∅ →
      let budget := u.1
      let state := u.2
      let β : {c : NNReal // 0<c} := ⟨(⟨budget,.ready⟩ : PlaneNVBCappedSearchState a).price target,
        (⟨budget,.ready⟩ : PlaneNVBCappedSearchState a).price_pos target⟩
      let paths : Set (TimePartition T) := TimePartition.retainedTilings (tEnd:=T) state.retainedIntervalsInternal Cg
      let score : paths → NNReal := planeNVBPhysicalRetainedPathScore P.time F.val j p x hxF f hf C state Cg β
      ∀ path : paths,(∀ other : paths,score path≤score other) → score path≤target.val^2 →
      let node := fun i : Fin path.val.slabCount => (⟨(path.val.cut i.castSucc,path.val.cut i.succ),
        state.retainedIntervals_subset_catalog_internal (path.property.2 i)⟩ : {q : ℝ × ℝ // q∈C.val})
      let core := fun i => ((state.retainedMemoryOption (node i)).get
        (state.retainedMemoryOption_isSome_of_mem_internal (node i) (path.property.2 i))).mesh
      let U := planeNVBRetainedPathRealization state Cg path
      U.UsesMassProjectorStabilityInternal p Cs ∧
      (∀ i,(core i).localMassProjectorStableInternal p Cs.val) ∧
      (∀ i,((core (overlayPrevIndex i)).overlay (core i)).localMassProjectorStableInternal p Cs.val) ∧
      (∀ i,((core i).overlay (core (overlayNextIndex i))).localMassProjectorStableInternal p Cs.val)) →
      WellFounded (fun after before : {v : Live // Relation.ReflTransGen step initial v} => step before.val after.val) := by
  intro reliable best T gStar
  obtain ⟨K,all⟩ := planeNVBCited_affordable_forces_acceptance_internal a p j Cs Cg Cr uniformPatchBound hve sz reliable best T gStar
  refine ⟨K,?_⟩
  intro P base F
  obtain ⟨R,hR,force⟩ := all P base F
  refine ⟨R,hR,?_⟩
  intro sF sR x hx f hf C target hxF floor w initialBudget Live initial step ηF fineSmall stable
  let limit : ℕ := ⌈(F.val.prismCount : ℝ)*K.val⌉₊
  apply planeNVBCatalog_liveSteps_wellFounded_internal C.val floor w target limit _ step
  intro u v reach _ h
  rcases u with ⟨B,s⟩
  rcases v with ⟨B',s'⟩
  rcases h with within | ⟨⟨choice,failed⟩,doubled,_,_⟩
  · exact Or.inl within
  · right
    refine ⟨?_,?_⟩
    · by_contra! high
      have hk : 0<K.val := zero_lt_one.trans K.property
      have count : (F.val.prismCount : ℝ)≤(B.val : ℝ)/K.val :=
        (le_div_iff₀ hk).mpr ((Nat.le_ceil _).trans (show (limit : ℝ)≤(B.val : ℝ) by exact_mod_cast high))
      obtain ⟨⟨start,pending,init,hist⟩,_⟩ :=
        planeNVBPhysicalCoarsening_history_internal P.time F.val j p x hxF f hf C gStar Cg Cr target initialBudget (B,s) reach
      have done : s.pending=∅ := failed.1
      obtain ⟨_,_,impossible,_⟩ := force sF sR x hx f hf C target B start s pending init hist done
        fineSmall F sF fineSmall count (stable (B,s) reach done) choice none failed
      cases impossible
    · dsimp only
      have positive := B.property
      omega

end SpaceTimeOptimality.Optimality
