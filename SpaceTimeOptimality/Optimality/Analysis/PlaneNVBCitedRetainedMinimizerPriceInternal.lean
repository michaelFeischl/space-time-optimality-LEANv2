module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBCitedCommonCutRetentionInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBCitedCommonTimeScoreInternal
public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchRetainedPrice
public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBRetainedPathScoreDecompositionInternal
public import SpaceTimeOptimality.Optimality.Temporal.RetainedTilingDependentScoreInternal

/-! Actual retained common-cut physical price and every minimizing retained
path, at one actual initialized/resumed completed catalog endpoint. -/

public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

private theorem successor_sum_eq {T : {t : ℝ // 0 < t}}
    (A : TimePartition T) (J : Fin A.slabCount → Fin A.slabCount → ℝ) :
    (∑ i : Fin A.slabCount, (A.successor i).elim 0 (J i)) =
      ∑ i : Fin A.slabCount, if hi : i.val+1<A.slabCount then J i ⟨i.val+1,hi⟩ else 0 := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.val+1<A.slabCount
  · simp only [TimePartition.successor,hi,dite_true,Option.elim_some]
  · simp only [TimePartition.successor,hi,dite_false,Option.elim_none]

/-- Under the actual global strict comparator margin, the retained common-cut
physical score obeys the uniform estimator/work bound. A minimum exists and
all minimizing ties in the same completed catalog satisfy that same bound. -/
theorem planeNVBCited_retained_minimizer_price_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    (uniformPatchBound : ∀ (g : ℕ) (uniformNode : PlaneNVBNode r),
      uniformNode ∈ (PlaneNVBRawForestMeshV2.fullGeneration a g).leafNodes →
      ({other : PlaneNVBNode r |
        other ∈ (PlaneNVBRawForestMeshV2.fullGeneration a g).leafNodes ∧
          segment ℝ ((a.nodeTriangle uniformNode).triangle.points 0)
              ((a.nodeTriangle uniformNode).triangle.points 2) ⊆
            (a.nodeTriangle other).triangle.closedInterior}).ncard ≤ 2) :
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
        let β : {b : NNReal // 0 < b} :=
          ⟨(⟨budget,.ready⟩ : PlaneNVBCappedSearchState a).price target,
            (⟨budget,.ready⟩ : PlaneNVBCappedSearchState a).price_pos target⟩
        let temporalConstant := (1 + 2 * Cg.val * ((k.val : ℝ) + 1)^2) *
          (3 + 4 * R.val^2 * (2 + 8 * ((k.val : ℝ) + 1)^2))
        let bound := (temporalConstant + 4 * (4 * R.val^2 + 1)) * (ηF^2 + ηQ^2) +
          4 * (β.val : ℝ) * (K T gStar Cg * Q.val.prismCount : ℕ)
        let paths := TimePartition.retainedTilings (tEnd := T) state.retainedIntervalsInternal Cg
        let score := planeNVBPhysicalRetainedPathScore
          P.time F.val j p x hxF f hf ⟨C,hC⟩ state Cg β
        (4 * R.val^2 + 1) * (ηF^2 + ηQ^2) +
            (β.val : ℝ) * (K T gStar Cg * Q.val.prismCount : ℕ) < (target.val : ℝ)^2 →
        ∃ comparison : paths,
          comparison.val = A ∧ (score comparison : ℝ) ≤ bound ∧
          (∃ minimizer : paths, ∀ candidate : paths, score minimizer ≤ score candidate) ∧
          ∀ minimizer : paths, (∀ candidate : paths, score minimizer ≤ score candidate) →
            (score minimizer : ℝ) ≤ bound := by
  classical
  obtain ⟨Kp,hKp⟩ := planeNVBCited_commonCut_truncated_internal (a := a)
  obtain ⟨Kr,hKr⟩ := planeNVBCited_commonCut_retained_internal (a := a)
  let K := fun T gStar Cg => Kp T gStar Cg + Kr T gStar Cg
  refine ⟨K,?_⟩
  intro p k reliable
  obtain ⟨Rp,hRp⟩ := hKp p k reliable
  obtain ⟨Rr,hRr⟩ := hKr p k reliable
  obtain ⟨Rt,hRt⟩ := planeNVBCited_commonCut_temporalScore_internal p k reliable
  let R : {c : ℝ // 0<c} :=
    ⟨max Rp.val (max Rr.val Rt.val),lt_of_lt_of_le Rp.property (le_max_left _ _)⟩
  have hpR : Rp.val ≤ R.val := le_max_left _ _
  have hrR : Rr.val ≤ R.val := (le_max_left _ _).trans (le_max_right _ _)
  have htR : Rt.val ≤ R.val := (le_max_right _ _).trans (le_max_right _ _)
  have hpSq := pow_le_pow_left₀ Rp.property.le hpR 2
  have hrSq := pow_le_pow_left₀ Rr.property.le hrR 2
  have htSq := pow_le_pow_left₀ Rt.property.le htR 2
  refine ⟨R,?_⟩
  intro Cstb T P gStar Cg Cr F Q sitesF sitesQ x hxF hxQ f hf j k' C hC
    A floor w ηF ηQ target initialBudget budget start state pending histories history empty
    β temporalConstant bound paths score margin
  have eta_nonneg : 0 ≤ ηF^2+ηQ^2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have countp : Kp T gStar Cg * Q.val.prismCount ≤ K T gStar Cg * Q.val.prismCount :=
    Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have countr : Kr T gStar Cg * Q.val.prismCount ≤ K T gStar Cg * Q.val.prismCount :=
    Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  have coeffp : 4*Rp.val^2+1 ≤ 4*R.val^2+1 := by linarith only [hpSq]
  have coeffr : 4*Rr.val^2+1 ≤ 4*R.val^2+1 := by linarith only [hrSq]
  have marginr : (4*Rr.val^2+1)*(ηF^2+ηQ^2) +
      (β.val : ℝ)*(Kr T gStar Cg * Q.val.prismCount : ℕ) < (target.val : ℝ)^2 :=
    (add_le_add (mul_le_mul_of_nonneg_right coeffr eta_nonneg)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr countr) β.val.coe_nonneg)).trans_lt margin
  have retained : A ∈ paths :=
    hRr Cstb P gStar Cg Cr F Q sitesF sitesQ x hxF hxQ f hf hC target initialBudget budget
      start state pending histories history empty marginr
  let comparison : paths := ⟨A,retained⟩
  obtain ⟨_grade,S,H,U,L,Γ,_geometry,_cap,_meet,chain,_countS,_countU,work,price⟩ :=
    hRp Cstb P gStar Cg Cr F Q sitesF sitesQ x hxF hxQ f hf hC
  let hA := hC.commonCutPartition_leaves_mem_internal Q.val.time
    (planeNVBComparison_timeRefinement_internal P k Cg Cr Q)
  let node (i : Fin A.slabCount) : {q : ℝ × ℝ // q ∈ C} :=
    ⟨(A.cut i.castSucc,A.cut i.succ),hA i⟩
  let memory (i : Fin A.slabCount) :=
    (state.retainedMemoryOption (node i)).get
      (state.retainedMemoryOption_isSome_of_mem_internal (node i) (retained.2 i))
  let N (i : Fin A.slabCount) :=
    a.slabFloorInternal gStar Cg Cr ⟨A.slabLength i,A.slabLength_pos i⟩
  let E (i : Fin A.slabCount) : NNReal :=
    ∑ l : Fin (U i).val.leafNodes.length,w (node i) ((U i).val.leafNodes.get l)
  let storeSum : ℝ := ∑ i : Fin A.slabCount,
    (((memory i).leafSum (w (node i)) : ℝ) + (β.val : ℝ)*(memory i).cost)
  have floor_eq (i : Fin A.slabCount) : floor (node i) = N i := by
    dsimp only [floor,node,N]
    unfold PlaneNVBInitialV2.slabFloor PlaneNVBInitialV2.slabFloorInternal
    dsimp only
    rw [a.uniformFloorOffset_eq_legacy_internal]
    rfl
  have stored (i : Fin A.slabCount) : state.stages (node i) = .retained (memory i) :=
    (state.retainedMemoryOption_eq_some_iff_internal (node i) (memory i)).mp
      (Option.some_get _).symm
  have point (i : Fin A.slabCount) :
      ((memory i).leafSum (w (node i)) : ℝ) + (β.val : ℝ)*(memory i).cost ≤
        4*((E i : ℝ)+(β.val : ℝ)*((N i).val.cells.toFinset.card+L i : ℕ)) := by
    have projection := PlaneNVBCappedSearchCatalogEvent.projected_local_history_from_start_internal
      C floor w target budget start state history (node i)
    have initialized : Relation.ReflTransGen
        (fun before after : PlaneNVBCappedSearchState a =>
          ∃ action,PlaneNVBCappedSearchEvent (floor (node i)) (w (node i)) target before action after)
        ⟨initialBudget,.ready⟩ ⟨budget,.retained (memory i)⟩ := by
      rw [←stored i]
      exact (histories (node i)).trans
        (Relation.ReflTransGen.mono (fun _ _ event => event.2) _ _ projection)
    have h := PlaneNVBCappedSearchEvent.retained_price_comparison uniformPatchBound
      (floor (node i)) (w (node i)) target
      (fun z => planeNVBCatalogSearchCellTruncatedPrice_children_le_internal
        P.time F.val.time F.val.spatial j p x hxF f ⟨C,hC⟩ (node i) z)
      initialBudget budget (memory i) initialized (L i) (Γ i)
      ((chain i).1.trans (floor_eq i).symm) (chain i).2.2.1
    rw [(chain i).2.1,floor_eq] at h
    change (memory i).leafSum (w (node i)) + β.val*((memory i).cost : NNReal) ≤
      4*(E i + β.val*((N i).val.cells.toFinset.card+L i : ℕ)) at h
    exact_mod_cast h
  have total_error : (∑ i : Fin A.slabCount,(E i : ℝ)) ≤
      (4*R.val^2+1)*(ηF^2+ηQ^2) := by
    have hp : (∑ i : Fin A.slabCount,(E i : ℝ)) ≤
        (4*Rp.val^2+1)*(ηF^2+ηQ^2) := by
      simpa only [E,NNReal.coe_sum] using price
    exact hp.trans (mul_le_mul_of_nonneg_right coeffp eta_nonneg)
  have total_work : (∑ i : Fin A.slabCount,((N i).val.cells.toFinset.card+L i)) ≤
      K T gStar Cg * Q.val.prismCount := work.trans countp
  have spatial_bound : storeSum ≤
      4*((4*R.val^2+1)*(ηF^2+ηQ^2)+(β.val : ℝ)*(K T gStar Cg * Q.val.prismCount : ℕ)) := by
    calc
      _ ≤ ∑ i : Fin A.slabCount,
          4*((E i : ℝ)+(β.val : ℝ)*((N i).val.cells.toFinset.card+L i : ℕ)) :=
        Finset.sum_le_sum fun i _ => point i
      _ = 4*((∑ i : Fin A.slabCount,(E i : ℝ))+
          (β.val : ℝ)*(∑ i : Fin A.slabCount,((N i).val.cells.toFinset.card+L i) : ℕ)) := by
        rw [Nat.cast_sum]
        simp only [Finset.mul_sum,Finset.sum_add_distrib,mul_add]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (add_le_add total_error (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr total_work)
          β.val.coe_nonneg)) (by norm_num)
  let poly := (planeNVB_projectedTime_existsUnique_internal F.val.time F.val.spatial j p x hxF f).choose
  let trial : F.val.trialStageInternal p k' :=
    ⟨poly,F.val.selectedPolynomial_mem_trialStage_internal p j x hxF f⟩
  let u := (F.val.trialStageAmbientInternal p k' trial).2.val.1
  let data := fun i : Fin A.slabCount => heatPracticalCatalogNodeDataInternal hC u f hf (node i)
  let B := fun i => heatTemporalPolynomial_ofCoeffs k'.val (data i).1
  let first : Fin A.slabCount := ⟨0,A.slabCount_pos⟩
  let initialScore := A.slabLength first * ‖x-PolynomialModule.eval 0 (B first)‖^2
  let localScore := ∑ i : Fin A.slabCount,((data i).2 : ℝ)
  let jumpScore := ∑ i : Fin A.slabCount,if hi : i.val+1<A.slabCount then
    let next : Fin A.slabCount := ⟨i.val+1,hi⟩
    min (A.slabLength i) (A.slabLength next) *
      ‖PolynomialModule.eval (A.cut i.succ) (B i)-PolynomialModule.eval (A.cut i.succ) (B next)‖^2
    else 0
  let temporalSum := initialScore+localScore+jumpScore
  have temporal_bound : temporalSum ≤ temporalConstant*(ηF^2+ηQ^2) := by
    have ht := hRt Cstb P Cg Cr F Q sitesF sitesQ x hxF hxQ f hf hC
    change initialScore+localScore+
      (∑ i : Fin A.slabCount,(A.successor i).elim 0 fun next =>
        min (A.slabLength i) (A.slabLength next) *
          ‖PolynomialModule.eval (A.cut i.succ) (B i)-PolynomialModule.eval (A.cut i.succ) (B next)‖^2) ≤
        (1+2*Cg.val*((k.val : ℝ)+1)^2)*(3+4*Rt.val^2*(2+8*((k.val : ℝ)+1)^2)) *
          (ηF^2+ηQ^2) at ht
    rw [successor_sum_eq] at ht
    have hm : 0 ≤ 1+2*Cg.val*((k.val : ℝ)+1)^2 :=
      add_nonneg zero_le_one (mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans Cg.property)) (sq_nonneg _))
    have he : 0 ≤ 2+8*((k.val : ℝ)+1)^2 := by positivity
    have ht4 : 4*Rt.val^2 ≤ 4*R.val^2 :=
      mul_le_mul_of_nonneg_left htSq (by norm_num)
    have coeff :
        (1+2*Cg.val*((k.val : ℝ)+1)^2)*(3+4*Rt.val^2*(2+8*((k.val : ℝ)+1)^2)) ≤
          temporalConstant :=
      mul_le_mul_of_nonneg_left
        (add_le_add (le_refl 3) (mul_le_mul_of_nonneg_right ht4 he)) hm
    exact ht.trans (mul_le_mul_of_nonneg_right coeff eta_nonneg)
  have decomposition : (score comparison : ℝ) = temporalSum+storeSum := by
    have hd := planeNVBRetainedPath_score_decomposition_internal
      P.time F.val j p x hxF f hf ⟨C,hC⟩ state Cg β comparison
    change (score comparison : ℝ) = (localScore+(initialScore+jumpScore))+storeSum at hd
    rw [hd]
    dsimp only [temporalSum]
    ring
  have comparison_bound : (score comparison : ℝ) ≤ bound := by
    rw [decomposition]
    calc
      _ ≤ temporalConstant*(ηF^2+ηQ^2)+
          4*((4*R.val^2+1)*(ηF^2+ηQ^2)+(β.val : ℝ)*(K T gStar Cg * Q.val.prismCount : ℕ)) :=
        add_le_add temporal_bound spatial_bound
      _ = bound := by dsimp only [bound]; ring
  have minimum : ∃ minimizer : paths,∀ candidate : paths,score minimizer ≤ score candidate := by
    rcases TimePartition.retainedTilingDependentScore_minimum_internal
        state.retainedIntervalsInternal Cg score with ⟨emptyPaths,_⟩ | ⟨minimizer,_,best⟩
    · have impossible := retained
      change paths = ∅ at emptyPaths
      rw [emptyPaths] at impossible
      exact False.elim impossible
    · exact ⟨minimizer,best⟩
  refine ⟨comparison,rfl,comparison_bound,minimum,?_⟩
  intro minimizer best
  have le_comparison : (score minimizer : ℝ) ≤ (score comparison : ℝ) := by
    exact_mod_cast best comparison
  exact le_comparison.trans comparison_bound

end SpaceTimeOptimality.Optimality
