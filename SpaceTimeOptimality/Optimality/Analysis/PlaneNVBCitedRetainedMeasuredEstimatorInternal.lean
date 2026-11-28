module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBRetainedFullSpatialPriceInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBCitedMeasuredSpatialTransferInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBCitedRetainedTemporalConverseInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBRetainedPathRealizedComparisonInternal

/-! The measured estimator of an actual retained candidate against the physical retained price. -/
public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality
variable {Ω : Opens NVBPlane} {r : ℕ} [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0<n})

private theorem sqrt_sum_sq {e s : ℝ} (he : 0≤e) (hs : 0≤s) :
    Real.sqrt (e^2+s) ≤ e+Real.sqrt s := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨add_nonneg he (Real.sqrt_nonneg _),?_⟩
  nlinarith only [Real.sq_sqrt hs,mul_nonneg he (Real.sqrt_nonneg s)]


/-- Every actually retained path realizes a reachable, admissible candidate
whose measured estimator is bounded by the original fine estimator and the
square root of the score at the current budget. -/
theorem planeNVBCited_retainedMeasuredEstimator_internal
    (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r) (p : {q : ℕ // 1≤q}) (j : ℕ)
    (Cs : {c : ℝ // 0<c}) (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c})
    (hve : PlaneNVBLocalVeeserFamilyInternal a p) (sz : PlaneNVBLocalScottZhangFamilyInternal a p) :
    let k : {q : ℕ // 2≤q} := ⟨j+2,Nat.le_add_left 2 j⟩
    PlaneNVBCitedUniformReliabilityInternal (a:=a) p k →
    PlaneNVBCitedUniformQuasiBestInternal (a:=a) p k Cs Cg Cr →
    ∃ D : {c : ℝ // 0<c}, ∀ {T : {t : ℝ // 0<t}} (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
      (gStar : ℕ) (base : ∀ i,Relation.ReflTransGen PlaneNVBMeshV2.FixedPatchStep (P.spatial i) (PlaneNVBMeshV2.fullGeneration a gStar))
      (F : P.ComparisonMeshInternal k Cg Cr),
    ∃ R : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a,
      (∀ z : PlaneNVBNode r,PlaneNVBTree.isInternalAt (R.val.refinement z.root) z.path ↔
        ∃ q,PlaneNVBTree.isInternalAt ((F.val.spatial q).val.refinement z.root) z.path) ∧
      ∀ (_ : F.val.UsesMassProjectorStabilityInternal p Cs) (_ : R.FullMassProjectorStabilityAtInternal p Cs)
        (x : SpatialH10 n₂ Ω) (hx : x∈planeNVBConformingFESpace p (P.spatial ⟨0,P.time.slabCount_pos⟩))
        (f : Lp (SpatialL2 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val))) (hf : HeatModelLoadHasInitialH1 n₂ Ω T P.time f)
        (C : {c : Finset (ℝ × ℝ) // TimePartition.IsTimeForestCatalog k P.time F.val.time c})
        (target : {t : NNReal // 0<t}) (budget : {b : ℕ // 0<b}) (start state : PlaneNVBCappedSearchCatalogState a C.val),
      let hxF := PlaneNVBSpaceTimeMeshV2.first_fe_of_reachable_internal k F.property.1 p hx
      let floor := fun I : {q : ℝ × ℝ // q∈C.val} => a.slabFloor gStar Cg Cr
        ⟨I.val.2-I.val.1,sub_pos.mpr (C.property.node_left_lt_right_internal I.val I.property)⟩
      let w := planeNVBCatalogSearchCellTruncatedPriceInternal P.time F.val.time F.val.spatial j p x hxF f C
      let initialBudget : {b : ℕ // 0<b} := ⟨P.prismCount,P.prismCount_pos_internal⟩
      (∀ node,Relation.ReflTransGen (fun b e : PlaneNVBCappedSearchState a =>
        ∃ label,PlaneNVBCappedSearchEvent (floor node) (w node) target b label e)
        ⟨initialBudget,.ready⟩ ⟨budget,start.stages node⟩) →
      Relation.ReflTransGen (fun b e : PlaneNVBCappedSearchCatalogState a C.val =>
        ∃ label,PlaneNVBCappedSearchCatalogEvent C.val floor w target budget b label e) start state →
      ∀ path : TimePartition.retainedTilings (tEnd:=T) state.retainedIntervalsInternal Cg,
      let node := fun i : Fin path.val.slabCount => (⟨(path.val.cut i.castSucc,path.val.cut i.succ),
        state.retainedIntervals_subset_catalog_internal (path.property.2 i)⟩ : {q : ℝ × ℝ // q∈C.val})
      let core := fun i => ((state.retainedMemoryOption (node i)).get
        (state.retainedMemoryOption_isSome_of_mem_internal (node i) (path.property.2 i))).mesh
      let U := planeNVBRetainedPathRealization state Cg path
      U.UsesMassProjectorStabilityInternal p Cs →
      (∀ i,(core i).localMassProjectorStableInternal p Cs.val) →
      (∀ i,((core (overlayPrevIndex i)).overlay (core i)).localMassProjectorStableInternal p Cs.val) →
      (∀ i,((core i).overlay (core (overlayNextIndex i))).localMassProjectorStableInternal p Cs.val) →
      let β : {c : NNReal // 0<c} := ⟨(⟨budget,.ready⟩ : PlaneNVBCappedSearchState a).price target,
        (⟨budget,.ready⟩ : PlaneNVBCappedSearchState a).price_pos target⟩
      let score := (planeNVBPhysicalRetainedPathScore P.time F.val j p x hxF f hf C state Cg β path : ℝ)
      let ηF := F.val.measuredEstimatorInternal P.time j (planeNVBComparison_timeRefinement_internal P k Cg Cr F) p x hxF f hf
      ∃ V : P.ComparisonMeshInternal k Cg Cr,V.val=U ∧
        V.val.measuredEstimatorInternal P.time j (planeNVBComparison_timeRefinement_internal P k Cg Cr V) p x
          (PlaneNVBSpaceTimeMeshV2.first_fe_of_reachable_internal k V.property.1 p hx) f hf ≤
            D.val*(ηF+Real.sqrt score) := by
  intro k reliable best
  obtain ⟨L,time⟩ := planeNVBCited_retainedTemporalConverse_internal p j reliable
  obtain ⟨B,space⟩ := planeNVBCited_measuredSpatialTransfer_internal a p j Cs Cg Cr hve sz reliable best
  let H := L.val*(1+Cg.val^2)*max 1 (Cs.val^2)
  have hH : 0≤H :=
    mul_nonneg (mul_nonneg L.property.le (add_nonneg zero_le_one (sq_nonneg _)))
      (zero_le_one.trans (le_max_left _ _))
  refine ⟨⟨B.val*(2+Real.sqrt H),mul_pos B.property (by positivity)⟩,?_⟩
  intro T P gStar base F
  obtain ⟨R,hR,temporal⟩ := time Cs P Cg Cr F
  refine ⟨R,hR,?_⟩
  intro sF sR x hx f hf C target budget start state hxF floor w initialBudget init hist path node core U sU hc hl hr β score ηF
  let S : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T := ⟨path.val,core⟩
  obtain ⟨href,hfloor,equal,⟨V,hV⟩,hfirst⟩ := planeNVBRetainedPath_realizedComparison_internal P F.val.time k C.property
    gStar Cg Cr base w target initialBudget budget start state init hist path
  have hzero : x∈planeNVBConformingFESubmoduleInternal p (S.spatial ⟨0,S.time.slabCount_pos⟩) := by
    have hh := (hfirst p) hx
    rwa [←planeNVBConformingFESubmodule_coe_internal] at hh
  have hsu : S.neighborOverlayInternal.UsesMassProjectorStabilityInternal p Cs := equal ▸ sU
  obtain ⟨W,hW,z,v,localSq,hx₀,hv,hrepr,hη,hT⟩ := temporal sF sR x hxF f hf C state β path
  obtain ⟨hxU,transfer⟩ := space P F S gStar href base path.property.1 hfloor sF hsu hc hl hr
    x hxF hzero f hf z v hx₀ hrepr W hW hv localSq hη
  let e := ‖heatAmbientGraphPointInternal n₂ Ω T z -
    planeNVBSelectedGraphPointInternal F.val.time F.val.spatial j p x hxF f‖^2+∑ i,(localSq i : ℝ)
  let fullPrice := ∑ i,(planeNVBSearchCellForestPriceInternal F.val.time F.val.spatial j p x hxF f S.time i (S.spatial i) : ℝ)
  have hscore : 0≤score := NNReal.coe_nonneg _
  have hF : 0≤ηF := F.val.measuredEstimator_nonneg_internal P.time j _ p x hxF f hf
  have hD : Real.sqrt e ≤ Real.sqrt H*(ηF+Real.sqrt score) := calc
    _ ≤ Real.sqrt (H*(ηF^2+score)) := Real.sqrt_le_sqrt hT
    _ = Real.sqrt H*Real.sqrt (ηF^2+score) := Real.sqrt_mul hH _
    _ ≤ _ := mul_le_mul_of_nonneg_left (sqrt_sum_sq hF hscore) (Real.sqrt_nonneg _)
  have hPrice : fullPrice≤ηF^2+score :=
    (planeNVBRetainedPath_fullSpatialPrice_internal P.time F.val j p x hxF f hf C state Cg β path).2.2.trans_eq (add_comm _ _)
  have hp : Real.sqrt fullPrice ≤ ηF+Real.sqrt score := (Real.sqrt_le_sqrt hPrice).trans (sqrt_sum_sq hF hscore)
  have hbound : ηF+Real.sqrt e+Real.sqrt fullPrice ≤ (2+Real.sqrt H)*(ηF+Real.sqrt score) := calc
    _ ≤ ηF+Real.sqrt H*(ηF+Real.sqrt score)+(ηF+Real.sqrt score) := add_le_add (add_le_add le_rfl hD) hp
    _ ≤ _ := by nlinarith only [Real.sqrt_nonneg score]
  have hfinal := transfer.trans ((mul_le_mul_of_nonneg_left hbound B.property.le).trans_eq (mul_assoc _ _ _).symm)
  let satisfies (Z : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T) :=
    ∃ (hi : P.time.IsEqualMSectionRefinement k Z.time)
      (hxZ : x∈planeNVBConformingFESpace p (Z.spatial ⟨0,Z.time.slabCount_pos⟩)),
      Z.measuredEstimatorInternal P.time j hi p x hxZ f hf ≤ (B.val*(2+Real.sqrt H))*(ηF+Real.sqrt score)
  have goodS : satisfies S.neighborOverlayInternal := ⟨href,hxU,hfinal⟩
  have goodV : satisfies V.val := (congrArg satisfies (hV.trans equal)).mpr goodS
  obtain ⟨_,_,bound⟩ := goodV
  exact ⟨V,hV,bound⟩

end SpaceTimeOptimality.Optimality
