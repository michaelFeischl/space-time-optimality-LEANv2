module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBPhysicalAffordableAcceptanceInternal
public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBPhysicalCoarseningHistoryInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBPhysicalBudgetAcceptanceCountInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBAcceptedBudgetInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBFirstBudgetPatchFactorInternal

/-! Instance comparison and measured acceptance for an arbitrary successful initialized physical budget. -/

public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0<n})

theorem planeNVBCited_physical_accepted_comparison_internal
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
      ∀ (v : Live),Relation.ReflTransGen step initial v →
      ∀ (V : P.ComparisonMeshInternal (⟨j+2,Nat.le_add_left 2 j⟩ : {q : ℕ // 2≤q}) Cg Cr),
      IsPlaneNVBPhysicalCoarseningStep P.time F.val j p x hxF f hf C gStar Cg Cr target (.inl v) (.inr V.val) →
      (∀ Q : P.ComparisonMeshInternal (⟨j+2,Nat.le_add_left 2 j⟩ : {q : ℕ // 2≤q}) Cg Cr,
        2*K.val*(Q.val.prismCount : ℝ) ≤ (v.1.val : ℝ) →
          Q.val.UsesMassProjectorStabilityInternal p Cs) →
      let cmp : NNReal := 12*⟨K.val,(zero_lt_one.trans K.property).le⟩
      P.comparisonEstimatorInternal j Cg Cr p x hx f hf V≤(target.val : ENNReal) ∧
      P.comparisonEstimatorInternal j Cg Cr p x hx f hf V≤
        (cmp : ENNReal)*P.bestMeasuredEstimatorInternal j Cg Cr p x hx f hf cmp V.val.prismCount := by
  intro reliable best T gStar
  obtain ⟨K,all⟩ := planeNVBCited_affordable_forces_acceptance_internal a p j Cs Cg Cr uniformPatchBound hve sz reliable best T gStar
  refine ⟨K,?_⟩
  intro P base F
  obtain ⟨R,hR,force⟩ := all P base F
  refine ⟨R,hR,?_⟩
  intro sF sR x hx f hf C target hxF floor w initialBudget Live initial step ηF fineSmall stable v reach V chosen sQ cmp
  have hk : 0<K.val := zero_lt_one.trans K.property
  let kn : NNReal := ⟨K.val,hk.le⟩
  have posK : (0 : NNReal)<kn := hk
  have oneK : (1 : NNReal)<kn := K.property
  have cmpEq : cmp=12*kn := rfl
  have posC : 0<cmp := cmpEq ▸ mul_pos (by norm_num) posK
  rcases v with ⟨B,s⟩
  obtain ⟨⟨start,pending,init,hist⟩,budgets⟩ :=
    planeNVBPhysicalCoarsening_history_internal P.time F.val j p x hxF f hf C gStar Cg Cr target initialBudget (B,s) reach
  obtain ⟨choice,decision⟩ := chosen
  obtain ⟨href,hxV,measured,count⟩ := planeNVBPhysicalBudgetDecision_estimator_count_internal uniformPatchBound
    P.time F.val j p x hxF f hf C gStar Cg Cr target initialBudget B start s init hist choice V.val decision
  have accept : P.comparisonEstimatorInternal j Cg Cr p x hx f hf V≤(target.val : ENNReal) := by
    have bound := (PlaneNVBSpaceTimeMeshV2.physicalMeasuredEstimator_eq_measuredEstimator_internal V.val P.time j href p x hxV f hf).symm.le.trans measured
    exact (ENNReal.ofReal_le_ofReal bound).trans_eq ENNReal.ofReal_coe_nnreal
  refine ⟨accept,?_⟩
  have size : (V.val.prismCount : NNReal)≤3*2*(B.val : NNReal) := by norm_num; exact_mod_cast count
  rcases budgets with first | ⟨prev,previous,⟨badChoice,failed⟩,doubled⟩
  · apply P.measuredComparison_firstBudget_with_patchFactor_internal j Cg Cr p x hx f hf V 2 cmp
    · rw [cmpEq]
      change (3:NNReal)*2<12*kn
      nlinarith only [oneK]
    · change (V.val.prismCount : NNReal)≤3*2*(initialBudget.val : NNReal)
      change B=initialBudget at first
      exact first ▸ size
  · apply P.measuredComparison_of_previousFailure_internal j Cg Cr p x hx f hf V 2 kn cmp B.val target.val
      (by norm_num) posK posC (by rw [cmpEq]; norm_num) (by rw [cmpEq]; nlinarith only [posK]) size accept
    intro Q affordable
    have paid : 2*K.val*(Q.val.prismCount : ℝ)≤(B.val : ℝ) := by exact_mod_cast affordable
    have twice : (B.val : ℝ)=2*(prev.1.val : ℝ) := by exact_mod_cast doubled
    have price : (Q.val.prismCount : ℝ)≤(prev.1.val : ℝ)/K.val := (le_div_iff₀ hk).mpr (by nlinarith only [paid,twice])
    let hxQ := PlaneNVBSpaceTimeMeshV2.first_fe_of_reachable_internal (⟨j+2,Nat.le_add_left 2 j⟩ : {q : ℕ // 2≤q}) Q.property.1 p hx
    let ηQ := Q.val.measuredEstimatorInternal P.time j (planeNVBComparison_timeRefinement_internal P _ Cg Cr Q) p x hxQ f hf
    have tooLarge : (target.val : ℝ) / K.val < ηQ := by
      by_contra! qSmall
      obtain ⟨⟨s₀,full,ready,walk⟩,_⟩ :=
        planeNVBPhysicalCoarsening_history_internal P.time F.val j p x hxF f hf C gStar Cg Cr target initialBudget prev previous
      have done : prev.2.pending=∅ := failed.1
      obtain ⟨_,_,impossible,_⟩ := force sF sR x hx f hf C target prev.1 s₀ prev.2 full ready walk done
        fineSmall Q (sQ Q paid) qSmall price (stable prev previous done) badChoice none failed
      cases impossible
    have lower : (target.val : ℝ)≤K.val*ηQ := (div_lt_iff₀ hk).mp tooLarge |>.le.trans_eq (mul_comm _ _)
    have comparison := ENNReal.ofReal_le_ofReal lower
    rw [ENNReal.ofReal_coe_nnreal,ENNReal.ofReal_mul hk.le] at comparison
    rw [show ENNReal.ofReal K.val=(kn : ENNReal) from @ENNReal.ofReal_coe_nnreal kn] at comparison
    exact comparison

end SpaceTimeOptimality.Optimality
