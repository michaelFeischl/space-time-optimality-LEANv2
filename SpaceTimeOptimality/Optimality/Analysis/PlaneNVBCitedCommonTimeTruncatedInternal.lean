module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBCitedCommonTimeSpatialInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBFiniteComparisonInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBComparisonPatchPathInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellTruncatedBoundInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCatalogTruncatedPriceBridgeInternal
public import SpaceTimeOptimality.Optimality.Temporal.TimePartitionCommonCoarseningCatalogInternal

public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

/-- Actual common-cut comparison forests are pruned inside the least fine
caps with unchanged truncated price. Genuine counted fixed-patch histories
bound total root-plus-patch work by the same physical competitor count. -/
theorem planeNVBCited_commonCut_truncated_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] :
    ∃ K : {t : ℝ // 0<t} → ℕ → {c : ℝ // 1≤c} → ℕ,
    ∀ (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
      (reliable : PlaneNVBCitedUniformReliabilityInternal (a := a) p k),
    ∃ R : {c : ℝ // 0<c}, ∀ (Cstb : {c : ℝ // 0<c})
      {T : {t : ℝ // 0<t}}
      (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
      (gStar : ℕ) (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c})
      (F Q : P.ComparisonMeshInternal k Cg Cr),
      F.val.UsesMassProjectorStabilityInternal p Cstb →
      Q.val.UsesMassProjectorStabilityInternal p Cstb →
      ∀ (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
        (hxF : x ∈ planeNVBConformingFESpace p (F.val.spatial ⟨0,F.val.time.slabCount_pos⟩))
        (hxQ : x ∈ planeNVBConformingFESpace p (Q.val.spatial ⟨0,Q.val.time.slabCount_pos⟩))
        (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
        (hf : HeatModelLoadHasInitialH1 ⟨2,Nat.zero_lt_succ 1⟩ Ω T P.time f),
      let j := k.val-2
      let k' : {q : ℕ // 2≤q} := ⟨j+2,Nat.le_add_left 2 j⟩
      ∀ {C : Finset (ℝ × ℝ)} (hC : TimePartition.IsTimeForestCatalog k' P.time F.val.time C),
      let A := TimePartition.commonCutPartitionInternal Q.val.time F.val.time
      let hA := hC.commonCutPartition_leaves_mem_internal Q.val.time
        (planeNVBComparison_timeRefinement_internal P k Cg Cr Q)
      let N := fun i => a.slabFloorInternal gStar Cg Cr ⟨A.slabLength i,A.slabLength_pos i⟩
      let ηF := F.val.measuredEstimatorInternal P.time j
        (planeNVBComparison_timeRefinement_internal P k Cg Cr F) p x hxF f hf
      let ηQ := Q.val.measuredEstimatorInternal P.time j
        (planeNVBComparison_timeRefinement_internal P k Cg Cr Q) p x hxQ f hf
      A.IsForwardGraded Cg ∧
      ∃ (S H U : Fin A.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
        (L : Fin A.slabCount → ℕ)
        (Γ : (i : Fin A.slabCount) → Fin (L i+1) → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a),
        (∀ i, Relation.ReflTransGen PlaneNVBMeshV2.FixedPatchStep (N i) (S i) ∧
          (∀ q, Q.val.time.slab q ⊆ A.slab i →
            Relation.ReflTransGen PlaneNVBMeshV2.FixedPatchStep (Q.val.spatial q) (S i)) ∧
          ∀ V, Relation.ReflTransGen PlaneNVBMeshV2.FixedPatchStep (N i) V →
            (∀ q, Q.val.time.slab q ⊆ A.slab i →
              Relation.ReflTransGen PlaneNVBMeshV2.FixedPatchStep (Q.val.spatial q) V) →
            Relation.ReflTransGen PlaneNVBMeshV2.FixedPatchStep (S i) V) ∧
        (∀ i, Relation.ReflTransGen PlaneNVBMeshV2.FixedPatchStep (N i) (H i) ∧
          (∀ q, F.val.time.slab q ⊆ A.slab i →
            Relation.ReflTransGen PlaneNVBMeshV2.FixedPatchStep (F.val.spatial q) (H i)) ∧
          ∀ V, Relation.ReflTransGen PlaneNVBMeshV2.FixedPatchStep (N i) V →
            (∀ q, F.val.time.slab q ⊆ A.slab i →
              Relation.ReflTransGen PlaneNVBMeshV2.FixedPatchStep (F.val.spatial q) V) →
            Relation.ReflTransGen PlaneNVBMeshV2.FixedPatchStep (H i) V) ∧
        (∀ i, U i = (S i).commonCoarsening (H i) ∧
          Relation.ReflTransGen PlaneNVBMeshV2.FixedPatchStep (N i) (U i) ∧
          Relation.ReflTransGen PlaneNVBMeshV2.FixedPatchStep (U i) (H i) ∧
          (U i).val.cells.toFinset.card ≤ (S i).val.cells.toFinset.card ∧
          planeNVBSearchCellTruncatedForestPriceInternal F.val.time F.val.spatial j p x hxF f A i (U i) =
            planeNVBSearchCellTruncatedForestPriceInternal F.val.time F.val.spatial j p x hxF f A i (S i)) ∧
        (∀ i, Γ i 0 = N i ∧ Γ i (Fin.last (L i)) = U i ∧
          (∀ q : Fin (L i), PlaneNVBMeshV2.FixedPatchStep (Γ i q.castSucc) (Γ i q.succ)) ∧
          (N i).val.cells.toFinset.card + L i ≤ (U i).val.cells.toFinset.card) ∧
        (∑ i,(S i).val.cells.toFinset.card) ≤ K T gStar Cg * Q.val.prismCount ∧
        (∑ i,(U i).val.cells.toFinset.card) ≤ K T gStar Cg * Q.val.prismCount ∧
        (∑ i,((N i).val.cells.toFinset.card + L i)) ≤ K T gStar Cg * Q.val.prismCount ∧
        (∑ i : Fin A.slabCount, ∑ l : Fin (U i).val.leafNodes.length,
          (planeNVBCatalogSearchCellTruncatedPriceInternal P.time F.val.time F.val.spatial
            j p x hxF f ⟨C,hC⟩ ⟨(A.cut i.castSucc,A.cut i.succ),hA i⟩
            ((U i).val.leafNodes.get l) : ℝ)) ≤ (4*R.val^2+1)*(ηF^2+ηQ^2) := by
  classical
  obtain ⟨K,hK⟩ := planeNVBCited_commonCut_spatial_internal (a:=a)
  refine ⟨K,?_⟩
  intro p k reliable
  obtain ⟨R,hR⟩ := hK p k reliable
  refine ⟨R,?_⟩
  intro Cstb T P gStar Cg Cr F Q hsitesF hsitesQ x hxF hxQ f hf j k' C hC A hA N ηF ηQ
  obtain ⟨hgrade,S,hgeom,hcount,hprice⟩ :=
    hR Cstb P gStar Cg Cr F Q hsitesF hsitesQ x hxF hxQ f hf
  have cap (i : Fin A.slabCount) := PlaneNVBMeshV2.exists_finiteSearchCap_internal
    F.val.time F.val.spatial j p x hxF f A i gStar Cg Cr
  choose H hg hcover hleast hprune using cap
  choose U hU hGU hUH hUcount hUprice using fun i => hprune i (S i) (hgeom i).1
  choose L Γ start finish steps cost using fun i =>
    PlaneNVBMeshV2.fixedPatchReachable_exists_counted_chain_internal (N i) (U i) (hGU i)
  have htotalU : (∑ i,(U i).val.cells.toFinset.card) ≤ K T gStar Cg * Q.val.prismCount :=
    (Finset.sum_le_sum fun i _ => hUcount i).trans hcount
  have hwork : (∑ i,((N i).val.cells.toFinset.card + L i)) ≤ K T gStar Cg * Q.val.prismCount :=
    (Finset.sum_le_sum fun i _ => cost i).trans htotalU
  refine ⟨hgrade,S,H,U,L,Γ,hgeom,
    (fun i => ⟨hg i,hcover i,hleast i⟩),
    (fun i => ⟨hU i,hGU i,hUH i,hUcount i,hUprice i⟩),
    (fun i => ⟨start i,finish i,steps i,cost i⟩),hcount,htotalU,hwork,?_⟩
  have cat_eq (i : Fin A.slabCount) :
      (∑ l : Fin (U i).val.leafNodes.length,
        (planeNVBCatalogSearchCellTruncatedPriceInternal P.time F.val.time F.val.spatial
          j p x hxF f ⟨C,hC⟩ ⟨(A.cut i.castSucc,A.cut i.succ),hA i⟩
          ((U i).val.leafNodes.get l) : ℝ)) =
      (planeNVBSearchCellTruncatedForestPriceInternal F.val.time F.val.spatial
        j p x hxF f A i (U i) : ℝ) := by
    unfold planeNVBSearchCellTruncatedForestPriceInternal
    rw [NNReal.coe_sum]
    apply Finset.sum_congr rfl
    intro l _
    exact congrArg (fun z : NNReal => (z : ℝ))
      (planeNVBCatalogSearchCellTruncatedPrice_eq_of_endpoints_internal P.time
        F.val.time F.val.spatial j p x hxF f ⟨C,hC⟩
        ⟨(A.cut i.castSucc,A.cut i.succ),hA i⟩ ((U i).val.leafNodes.get l) A i rfl)
  calc
    _ = ∑ i : Fin A.slabCount,
        (planeNVBSearchCellTruncatedForestPriceInternal F.val.time F.val.spatial
          j p x hxF f A i (S i) : ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [cat_eq,hUprice]
    _ ≤ ∑ i : Fin A.slabCount,
        (planeNVBSearchCellForestPriceInternal F.val.time F.val.spatial
          j p x hxF f A i (S i) : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      exact_mod_cast planeNVBSearchCellTruncatedForestPrice_le_internal
        F.val.time F.val.spatial j p x hxF f A i (S i)
    _ ≤ (4*R.val^2+1)*(ηF^2+ηQ^2) := hprice

end SpaceTimeOptimality.Optimality
