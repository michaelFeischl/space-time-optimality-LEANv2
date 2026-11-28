module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBCitedCatalogTemporalConverseInternal
public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBRetainedPathScoreDecompositionInternal

/-! Temporal comparison against the physical fine solve on any actually retained path. -/
public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality
local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0<n})

/-- The measured fine estimator and the literal retained score pay for one
prescribed-trace polynomial and all its temporal indicators on the chosen path. -/
theorem planeNVBCited_retainedTemporalConverse_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    (p : {q : ℕ // 1≤q}) (j : ℕ) :
    PlaneNVBCitedUniformReliabilityInternal (a:=a) p (⟨j+2,Nat.le_add_left 2 j⟩ : {q : ℕ // 2≤q}) →
    ∃ L : {c : ℝ // 0<c}, ∀ (Cstb : {c : ℝ // 0<c}) {T : {t : ℝ // 0<t}}
      (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T) (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c})
      (F : P.ComparisonMeshInternal (⟨j+2,Nat.le_add_left 2 j⟩ : {q : ℕ // 2≤q}) Cg Cr),
    ∃ R : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a,
      (∀ z : PlaneNVBNode r,PlaneNVBTree.isInternalAt (R.val.refinement z.root) z.path ↔
        ∃ q,PlaneNVBTree.isInternalAt ((F.val.spatial q).val.refinement z.root) z.path) ∧
      ∀ (_ : F.val.UsesMassProjectorStabilityInternal p Cstb) (_ : R.FullMassProjectorStabilityAtInternal p Cstb)
        (x : SpatialH10 n₂ Ω) (hx : x∈planeNVBConformingFESpace p (F.val.spatial ⟨0,F.val.time.slabCount_pos⟩))
        (f : Lp (SpatialL2 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val))) (hf : HeatModelLoadHasInitialH1 n₂ Ω T P.time f)
        (C : {c : Finset (ℝ × ℝ) // TimePartition.IsTimeForestCatalog (⟨j+2,Nat.le_add_left 2 j⟩ : {q : ℕ // 2≤q}) P.time F.val.time c})
        (state : PlaneNVBCappedSearchCatalogState a C.val) (β : {c : NNReal // 0<c})
        (path : TimePartition.retainedTilings (tEnd:=T) state.retainedIntervalsInternal Cg),
      let A : TimePartition T := path.val
      let η : ℝ := F.val.measuredEstimatorInternal P.time j (planeNVBComparison_timeRefinement_internal P (⟨j+2,Nat.le_add_left 2 j⟩ : {q : ℕ // 2≤q}) Cg Cr F) p x hx f hf
      let score : ℝ := (planeNVBPhysicalRetainedPathScore P.time F.val j p x hx f hf C state Cg β path : ℝ)
      ∃ W : Fin A.slabCount → PolynomialModule ℝ (SpatialH10 n₂ Ω),
        (∀ i l,j+2<l → (W i).coeff l=0) ∧
        ∃ (z : HeatAmbientXFTCIntersection n₂ Ω T) (v : C(Icc (0:ℝ) T.val,SpatialH10 n₂ Ω))
          (localSq : Fin A.slabCount → NNReal),
          v ⟨0,le_rfl,T.property.le⟩=x ∧
          (∀ i t,t∈Icc (A.cut i.castSucc) (A.cut i.succ) → ∀ ht : t∈Icc 0 T.val,
            v ⟨t,ht⟩=PolynomialModule.eval t (W i)) ∧
          (⇑(show Lp (SpatialH10 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)) from z.val.1)=ᵐ[volume.restrict (Ioo 0 T.val)]
            fun t => v (projIcc 0 T.val T.property.le t)) ∧
          (∀ i,IsHeatPhysicalTemporalIndicatorSqInternal n₂ Ω A j i (W i) f (localSq i)) ∧
          ‖heatAmbientGraphPointInternal n₂ Ω T z-planeNVBSelectedGraphPointInternal F.val.time F.val.spatial j p x hx f‖^2 +
            (∑ i,(localSq i : ℝ)) ≤ L.val*(1+Cg.val^2)*max 1 (Cstb.val^2)*(η^2+score) := by
  let k : {q : ℕ // 2≤q} := ⟨j+2,Nat.le_add_left 2 j⟩
  intro rel
  obtain ⟨L,go⟩ := planeNVBCited_catalogTemporalConverse_internal p k rel
  refine ⟨L,?_⟩
  intro Cstb T P Cg Cr F
  obtain ⟨R,hR,goPath⟩ := go Cstb P Cg Cr F
  refine ⟨R,hR,?_⟩
  intro sF sR x hx f hf C state β path A η score
  have nodes (i : Fin A.slabCount) : (A.cut i.castSucc,A.cut i.succ) ∈ C.val :=
    state.retainedIntervals_subset_catalog_internal (path.property.2 i)
  let poly := (planeNVB_projectedTime_existsUnique_internal F.val.time F.val.spatial j p x hx f).choose
  let trial : F.val.trialStageInternal p k := ⟨poly,F.val.selectedPolynomial_mem_trialStage_internal p j x hx f⟩
  let fine := (F.val.trialStageAmbientInternal p k trial).2
  let data := fun i : Fin A.slabCount => heatPracticalCatalogNodeDataInternal C.property fine.val.1 f hf
    ⟨(A.cut i.castSucc,A.cut i.succ),nodes i⟩
  let B := fun i => heatTemporalPolynomial_ofCoeffs k.val (data i).1
  let first : Fin A.slabCount := ⟨0,A.slabCount_pos⟩
  let penalty := A.slabLength first*‖x-PolynomialModule.eval 0 (B first)‖^2+
    ∑ i : Fin A.slabCount, if hi : i.val+1<A.slabCount then
      let next : Fin A.slabCount := ⟨i.val+1,hi⟩
      min (A.slabLength i) (A.slabLength next)*‖PolynomialModule.eval (A.cut i.succ) (B i)-
        PolynomialModule.eval (A.cut i.succ) (B next)‖^2 else 0
  let temp := (∑ i,((data i).2 : ℝ))+penalty
  have hscore : temp≤score := by
    have d := planeNVBRetainedPath_score_decomposition_internal P.time F.val j p x hx f hf C state Cg β path
    let node (i : Fin A.slabCount) : {q : ℝ × ℝ // q∈C.val} := ⟨(A.cut i.castSucc,A.cut i.succ),nodes i⟩
    let mem (i : Fin A.slabCount) := (state.retainedMemoryOption (node i)).get
      (state.retainedMemoryOption_isSome_of_mem_internal (node i) (path.property.2 i))
    let w := planeNVBCatalogSearchCellTruncatedPriceInternal P.time F.val.time F.val.spatial j p x hx f C
    let sp := ∑ i : Fin A.slabCount,(((mem i).leafSum (w (node i)) : ℝ)+(β.val : ℝ)*((mem i).cost : ℝ))
    have eq : score=temp+sp := d
    have hn : 0≤sp := Finset.sum_nonneg fun i _ => add_nonneg (NNReal.coe_nonneg _)
      (mul_nonneg (NNReal.coe_nonneg _) (Nat.cast_nonneg _))
    exact (le_add_of_nonneg_right hn).trans_eq eq.symm
  have heq : fine=planeNVBSelectedAmbientXInternal F.val.time F.val.spatial j p x hx f := by
    obtain ⟨s,hs,_⟩ := F.val.selectedAmbient_existsUnique_fullTrial_internal p j x hx f
    have he : s=trial := Subtype.ext hs.1
    exact (congrArg (fun q => (F.val.trialStageAmbientInternal p k q).2) he.symm).trans hs.2
  obtain ⟨W,hW,_,_,z,v,localSq,hx₀,hp,hv,hind,h⟩ := goPath sF sR x hx f hf C.property A path.property.1 nodes
  refine ⟨W,hW,z,v,localSq,hx₀,hp,hv,hind,?_⟩
  have bound : ‖heatAmbientGraphPointInternal n₂ Ω T z-heatAmbientGraphPointInternal n₂ Ω T fine‖^2+
      (∑ i,(localSq i : ℝ)) ≤ L.val*(1+Cg.val^2)*max 1 (Cstb.val^2)*(η^2+temp) := h
  have hmul : 0≤L.val*(1+Cg.val^2)*max 1 (Cstb.val^2) :=
    mul_nonneg (mul_nonneg L.property.le (add_nonneg zero_le_one (sq_nonneg _)))
      (zero_le_one.trans (le_max_left _ _))
  calc
    _ = ‖heatAmbientGraphPointInternal n₂ Ω T z-heatAmbientGraphPointInternal n₂ Ω T fine‖^2+
      (∑ i,(localSq i : ℝ)) := by rw [heq]; rfl
    _ ≤ _ := bound.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hscore) hmul)

end SpaceTimeOptimality.Optimality
