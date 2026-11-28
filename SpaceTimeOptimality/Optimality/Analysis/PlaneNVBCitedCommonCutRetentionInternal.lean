module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBCitedCommonTimeTruncatedInternal
public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchCatalogRetentionInternal
public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchRetainedMemoryInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCatalogTruncatedSubadditiveInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSlabFloor
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBUniformFloorOffsetPropertiesInternal

/-! Strict global comparator affordability retains the actual common-cut path
at the same completed budget endpoint, including actual resumed histories. -/

public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

private theorem slabFloor_eq_legacy
    {Ω : Opens NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
    (gStar : ℕ) (Cg : {c : ℝ // 1 ≤ c}) (Cr : {c : ℝ // 0 < c})
    (duration : {s : ℝ // 0 < s}) :
    a.slabFloor gStar Cg Cr duration = a.slabFloorInternal gStar Cg Cr duration := by
  unfold PlaneNVBInitialV2.slabFloor PlaneNVBInitialV2.slabFloorInternal
  dsimp only
  rw [a.uniformFloorOffset_eq_legacy_internal]

/-- The actual common-cut competitor is retained by every actual completed
catalog continuation satisfying the global strict comparator margin. -/
theorem planeNVBCited_commonCut_retained_internal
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
      let floor := fun I : {q : ℝ × ℝ // q ∈ C} =>
        a.slabFloor gStar Cg Cr
          ⟨I.val.2 - I.val.1, sub_pos.mpr (hC.node_left_lt_right_internal I.val I.property)⟩
      let w := planeNVBCatalogSearchCellTruncatedPriceInternal
        P.time F.val.time F.val.spatial j p x hxF f ⟨C,hC⟩
      let ηF := F.val.measuredEstimatorInternal P.time j
        (planeNVBComparison_timeRefinement_internal P k Cg Cr F) p x hxF f hf
      let ηQ := Q.val.measuredEstimatorInternal P.time j
        (planeNVBComparison_timeRefinement_internal P k Cg Cr Q) p x hxQ f hf
      ∀ (target : {t : NNReal // 0 < t})
        (initialBudget budget : {b : ℕ // 0 < b})
        (start state : PlaneNVBCappedSearchCatalogState a C),
        start.pending = Finset.univ →
        (∀ node : {q : ℝ × ℝ // q ∈ C},
          Relation.ReflTransGen
            (fun before after : PlaneNVBCappedSearchState a =>
              ∃ action, PlaneNVBCappedSearchEvent (floor node) (w node) target before action after)
            ⟨initialBudget, .ready⟩ ⟨budget, start.stages node⟩) →
        Relation.ReflTransGen
          (fun before after : PlaneNVBCappedSearchCatalogState a C =>
            ∃ label : {q : ℝ × ℝ // q ∈ C} × Option (PlaneNVBCappedSearchAction r),
              PlaneNVBCappedSearchCatalogEvent C floor w target budget before label after)
          start state →
        state.pending = ∅ →
        let β := (⟨budget, .ready⟩ : PlaneNVBCappedSearchState a).price target
        (4 * R.val^2 + 1) * (ηF^2 + ηQ^2) +
            (β : ℝ) * (K T gStar Cg * Q.val.prismCount : ℕ) < (target.val : ℝ)^2 →
        A ∈ TimePartition.retainedTilings state.retainedIntervalsInternal Cg := by
  classical
  obtain ⟨K,hK⟩ := planeNVBCited_commonCut_truncated_internal (a := a)
  refine ⟨K,?_⟩
  intro p k reliable
  obtain ⟨R,hR⟩ := hK p k reliable
  refine ⟨R,?_⟩
  intro Cstb T P gStar Cg Cr F Q sitesF sitesQ x hxF hxQ f hf j k' C hC
    A floor w ηF ηQ target initialBudget budget start state pending histories history empty β margin
  obtain ⟨grade,S,H,U,L,Γ,_geometry,_cap,_meet,chain,_countS,_countU,work,price⟩ :=
    hR Cstb P gStar Cg Cr F Q sitesF sitesQ x hxF hxQ f hf hC
  let hA := hC.commonCutPartition_leaves_mem_internal Q.val.time
    (planeNVBComparison_timeRefinement_internal P k Cg Cr Q)
  let node (i : Fin A.slabCount) : {q : ℝ × ℝ // q ∈ C} :=
    ⟨(A.cut i.castSucc,A.cut i.succ),hA i⟩
  let N (i : Fin A.slabCount) :=
    a.slabFloorInternal gStar Cg Cr ⟨A.slabLength i,A.slabLength_pos i⟩
  let E (i : Fin A.slabCount) : NNReal :=
    ∑ l : Fin (U i).val.leafNodes.length, w (node i) ((U i).val.leafNodes.get l)
  have total_error : (∑ i : Fin A.slabCount, (E i : ℝ)) ≤
      (4 * R.val^2 + 1) * (ηF^2 + ηQ^2) := by
    simpa only [E,NNReal.coe_sum] using price
  have floor_eq (i : Fin A.slabCount) : floor (node i) = N i := by
    exact slabFloor_eq_legacy a gStar Cg Cr ⟨A.slabLength i,A.slabLength_pos i⟩
  have target_identity : β * (budget.val : NNReal) = target.val^2 :=
    (⟨budget,.ready⟩ : PlaneNVBCappedSearchState a).price_mul_budget target
  refine ⟨grade,fun i => ?_⟩
  have each_error : (E i : ℝ) ≤ (4 * R.val^2 + 1) * (ηF^2 + ηQ^2) :=
    (Finset.single_le_sum (fun q _ => NNReal.coe_nonneg (E q)) (Finset.mem_univ i)).trans total_error
  have each_work : (N i).val.cells.toFinset.card + L i ≤ K T gStar Cg * Q.val.prismCount :=
    (Finset.single_le_sum (fun q _ => Nat.zero_le ((N q).val.cells.toFinset.card + L q))
      (Finset.mem_univ i)).trans work
  have affordable_real : (E i : ℝ) + (β : ℝ) * ((N i).val.cells.toFinset.card + L i : ℕ) <
      (target.val : ℝ)^2 :=
    (add_le_add each_error (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr each_work) β.coe_nonneg)).trans_lt margin
  let last : PlaneNVBCappedSearchState a := ⟨budget,state.stages (node i)⟩
  have affordable :
      (∑ l : Fin (Γ i (Fin.last (L i))).val.leafNodes.length,
        w (node i) ((Γ i (Fin.last (L i))).val.leafNodes.get l)) +
      last.price target * ((floor (node i)).val.cells.toFinset.card + L i : ℕ) <
        last.price target * (last.budget.val : NNReal) := by
    have price_eq : last.price target = β := rfl
    rw [(chain i).2.1,price_eq,floor_eq]
    change E i + β * ((N i).val.cells.toFinset.card + L i : ℕ) < β * (budget.val : NNReal)
    rw [target_identity]
    exact_mod_cast affordable_real
  have projection := PlaneNVBCappedSearchCatalogEvent.projected_local_history_from_start_internal
    C floor w target budget start state history (node i)
  have initialized : Relation.ReflTransGen
      (fun before after : PlaneNVBCappedSearchState a =>
        ∃ action, PlaneNVBCappedSearchEvent (floor (node i)) (w (node i)) target before action after)
      ⟨initialBudget,.ready⟩ last :=
    (histories (node i)).trans
      (Relation.ReflTransGen.mono (fun _ _ event => event.2) _ _ projection)
  have completed := PlaneNVBCappedSearchCatalogEvent.removed_stage_completed_of_all_pending_internal
    C floor w target budget start state pending history (node i)
      (by rw [empty]; exact Finset.notMem_empty _)
  have subadditive := fun z => planeNVBCatalogSearchCellTruncatedPrice_children_le_internal
    P.time F.val.time F.val.spatial j p x hxF f ⟨C,hC⟩ (node i) z
  obtain ⟨memory,retained⟩ :=
    PlaneNVBCappedSearchEvent.retained_of_terminal_of_strict_comparator_affordability
      subadditive initialBudget last initialized (L i) (Γ i)
      ((chain i).1.trans (floor_eq i).symm) (chain i).2.2.1 affordable
      ((PlaneNVBCappedSearchEvent.fixed_budget_terminal_iff
        (floor (node i)) (w (node i)) target last).mpr completed)
  exact (state.mem_retainedIntervals_iff_internal (node i)).mpr
    ⟨memory,(state.retainedMemoryOption_eq_some_iff_internal (node i) memory).mpr retained⟩

end SpaceTimeOptimality.Optimality
