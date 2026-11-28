module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPracticalCatalogCommonTimeScoreInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPracticalCatalogPathComparisonInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPracticalCatalogSelfScoreInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBCitedFieldComparisonInternal

public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

private theorem score_coe_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : {t : ℝ // 0<t}} (Z : TimePartition T) (k : ℕ) (x : E)
    (data : Fin Z.slabCount → (Fin (k+1) → E) × NNReal) :
    let value := fun i t => ∑ q : Fin (k+1),t^q.val • (data i).1 q
    let duration : Fin Z.slabCount → NNReal := fun i =>
      ⟨Z.cut i.succ-Z.cut i.castSucc,sub_nonneg.mpr (Z.cut_strictMono i.castSucc_lt_succ).le⟩
    let first : Fin Z.slabCount := ⟨0,Z.slabCount_pos⟩
    ((duration first * ‖x-value first 0‖₊^2 + (∑ i,(data i).2) +
      ∑ i : Fin Z.slabCount, if hi : i.val+1<Z.slabCount then
        let next : Fin Z.slabCount := ⟨i.val+1,hi⟩
        min (duration i) (duration next) *
          ‖value i (Z.cut i.succ)-value next (Z.cut i.succ)‖₊^2
      else 0 : NNReal) : ℝ) =
    Z.slabLength first *
      ‖x-PolynomialModule.eval 0 (heatTemporalPolynomial_ofCoeffs k (data first).1)‖^2 +
      (∑ i,((data i).2 : ℝ)) +
      ∑ i : Fin Z.slabCount, (Z.successor i).elim 0 fun next =>
        min (Z.slabLength i) (Z.slabLength next) *
          ‖PolynomialModule.eval (Z.cut i.succ) (heatTemporalPolynomial_ofCoeffs k (data i).1)-
            PolynomialModule.eval (Z.cut i.succ) (heatTemporalPolynomial_ofCoeffs k (data next).1)‖^2 := by
  intro value duration first
  have ev (i : Fin Z.slabCount) (t : ℝ) :
      PolynomialModule.eval t (heatTemporalPolynomial_ofCoeffs k (data i).1)=value i t :=
    heatTemporalPolynomial_ofCoeffs_eval ..
  simp only [NNReal.coe_add,NNReal.coe_sum,NNReal.coe_mul,NNReal.coe_pow,coe_nnNorm,ev]
  apply congrArg₂ (·+·)
  · rfl
  · apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i.val+1<Z.slabCount
    · simp only [hi,dite_true,TimePartition.successor,Option.elim_some,NNReal.coe_mul,
        NNReal.coe_pow,NNReal.coe_min,coe_nnNorm]
      rfl
    · simp only [hi,dite_false,TimePartition.successor,Option.elim_none,NNReal.coe_zero]

private theorem temporal_sum_le_pooled
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T) (P : TimePartition T)
    (j : ℕ) (hQ : P.IsEqualMSectionRefinement ⟨j+2,Nat.le_add_left 2 j⟩ Q.time)
    (p : {q : ℕ // 1≤q}) (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hx : x ∈ planeNVBConformingFESpace p (Q.spatial ⟨0,Q.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 ⟨2,Nat.zero_lt_succ 1⟩ Ω T P f) :
    (∑ i : Fin Q.time.slabCount,
      (((planeNVB_solvedTemporalIndicators_existsUnique_internal P Q.time j hQ Q.spatial p x hx f hf).choose.2 i) : ℝ)) ≤
      (Q.measuredEstimatorInternal P j hQ p x hx f hf)^2 := by
  rw [Q.measuredEstimator_sq_internal P j hQ p x hx f hf]
  apply le_add_of_nonneg_right
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun q _ => NNReal.coe_nonneg _


/-- The actual common-cut temporal score of the
same canonical selected field is controlled by the two actual estimators. -/
theorem planeNVBCited_commonCut_temporalScore_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (reliable : PlaneNVBCitedUniformReliabilityInternal (a := a) p k) :
    ∃ R : {c : ℝ // 0 < c}, ∀ (Cstb : {c : ℝ // 0 < c})
      {T : {t : ℝ // 0 < t}}
      (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
      (Cg : {c : ℝ // 1 ≤ c}) (Cr : {c : ℝ // 0 < c})
      (F Q : P.ComparisonMeshInternal k Cg Cr),
      F.val.UsesMassProjectorStabilityInternal p Cstb →
      Q.val.UsesMassProjectorStabilityInternal p Cstb →
      ∀ (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
        (hxF : x ∈ planeNVBConformingFESpace p (F.val.spatial ⟨0,F.val.time.slabCount_pos⟩))
        (hxQ : x ∈ planeNVBConformingFESpace p (Q.val.spatial ⟨0,Q.val.time.slabCount_pos⟩))
        (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
        (hf : HeatModelLoadHasInitialH1 ⟨2,Nat.zero_lt_succ 1⟩ Ω T P.time f),
      let j := k.val-2
      let k' : {q : ℕ // 2 ≤ q} := ⟨j+2,Nat.le_add_left 2 j⟩
      ∀ {C : Finset (ℝ × ℝ)} (hC : TimePartition.IsTimeForestCatalog k' P.time F.val.time C),
      let poly := (planeNVB_projectedTime_existsUnique_internal F.val.time F.val.spatial j p x hxF f).choose
      let trial : F.val.trialStageInternal p k' :=
        ⟨poly,F.val.selectedPolynomial_mem_trialStage_internal p j x hxF f⟩
      let uF := (F.val.trialStageAmbientInternal p k' trial).2.val.1
      let A := TimePartition.commonCutPartitionInternal Q.val.time F.val.time
      let hQ := planeNVBComparison_timeRefinement_internal P k Cg Cr Q
      let hA := hC.commonCutPartition_leaves_mem_internal Q.val.time hQ
      let data := fun i : Fin A.slabCount => heatPracticalCatalogNodeDataInternal hC uF f hf
        ⟨(A.cut i.castSucc,A.cut i.succ),hA i⟩
      let B := fun i => heatTemporalPolynomial_ofCoeffs k'.val (data i).1
      let first : Fin A.slabCount := ⟨0,A.slabCount_pos⟩
      let score := A.slabLength first * ‖x-PolynomialModule.eval 0 (B first)‖^2 +
        (∑ i : Fin A.slabCount, ((data i).2 : ℝ)) +
        ∑ i : Fin A.slabCount, (A.successor i).elim 0 fun l =>
          min (A.slabLength i) (A.slabLength l) *
            ‖PolynomialModule.eval (A.cut i.succ) (B i)-PolynomialModule.eval (A.cut i.succ) (B l)‖^2
      let ηF := F.val.measuredEstimatorInternal P.time j
        (planeNVBComparison_timeRefinement_internal P k Cg Cr F) p x hxF f hf
      let ηQ := Q.val.measuredEstimatorInternal P.time j hQ p x hxQ f hf
      score ≤ (1+2*Cg.val*((k.val : ℝ)+1)^2) *
        (3+4*R.val^2*(2+8*((k.val : ℝ)+1)^2)) * (ηF^2+ηQ^2) := by
  obtain ⟨R,hR⟩ := planeNVBCitedFieldComparison_internal p k reliable
  refine ⟨R,?_⟩
  intro Cstb T P Cg Cr F Q hsitesF hsitesQ x hxF hxQ f hf j k' C hC poly trial uF A hQ hA data B first score ηF ηQ
  let qPoly := (planeNVB_projectedTime_existsUnique_internal Q.val.time Q.val.spatial j p x hxQ f).choose
  let qTrial : Q.val.trialStageInternal p k' :=
    ⟨qPoly,Q.val.selectedPolynomial_mem_trialStage_internal p j x hxQ f⟩
  let uQ := (Q.val.trialStageAmbientInternal p k' qTrial).2.val.1
  have hField : ‖uF-uQ‖^2 ≤ 4*R.val^2*(ηF^2+ηQ^2) :=
    hR Cstb P Cg Cr F Q hsitesF hsitesQ x hxF hxQ f hf
  let D := (TimePartition.exists_timeForestCatalog_of_refinement hQ).choose
  let hD : TimePartition.IsTimeForestCatalog k' P.time Q.val.time D :=
    (TimePartition.exists_timeForestCatalog_of_refinement hQ).choose_spec
  have nodeF (i : Fin F.val.time.slabCount) : (F.val.time.cut i.castSucc,F.val.time.cut i.succ)∈C :=
    hC.roots_leaves_subset.2 (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  have nodeQ (i : Fin Q.val.time.slabCount) : (Q.val.time.cut i.castSucc,Q.val.time.cut i.succ)∈D :=
    hD.roots_leaves_subset.2 (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  let fData := fun i : Fin F.val.time.slabCount => heatPracticalCatalogNodeDataInternal hC uF f hf
    ⟨(F.val.time.cut i.castSucc,F.val.time.cut i.succ),nodeF i⟩
  let qData := fun (u : Lp (SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (i : Fin Q.val.time.slabCount) => heatPracticalCatalogNodeDataInternal hD u f hf
      ⟨(Q.val.time.cut i.castSucc,Q.val.time.cut i.succ),nodeQ i⟩
  let realScore := fun (Z : TimePartition T)
      (ds : Fin Z.slabCount → (Fin (k'.val+1) → SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω) × NNReal) =>
    let b := fun i => heatTemporalPolynomial_ofCoeffs k'.val (ds i).1
    let first : Fin Z.slabCount := ⟨0,Z.slabCount_pos⟩
    Z.slabLength first * ‖x-PolynomialModule.eval 0 (b first)‖^2 + (∑ i,((ds i).2 : ℝ)) +
      ∑ i : Fin Z.slabCount,(Z.successor i).elim 0 fun next => min (Z.slabLength i) (Z.slabLength next) *
        ‖PolynomialModule.eval (Z.cut i.succ) (b i)-PolynomialModule.eval (Z.cut i.succ) (b next)‖^2
  let nnScore := fun (Z : TimePartition T)
      (ds : Fin Z.slabCount → (Fin (k'.val+1) → SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω) × NNReal) =>
    let value := fun i t => ∑ q : Fin (k'.val+1),t^q.val • (ds i).1 q
    let duration : Fin Z.slabCount → NNReal := fun i =>
      ⟨Z.cut i.succ-Z.cut i.castSucc,sub_nonneg.mpr (Z.cut_strictMono i.castSucc_lt_succ).le⟩
    let first : Fin Z.slabCount := ⟨0,Z.slabCount_pos⟩
    duration first * ‖x-value first 0‖₊^2 + (∑ i,(ds i).2) +
      ∑ i : Fin Z.slabCount,if hi : i.val+1<Z.slabCount then
        let next : Fin Z.slabCount := ⟨i.val+1,hi⟩
        min (duration i) (duration next) * ‖value i (Z.cut i.succ)-value next (Z.cut i.succ)‖₊^2
      else 0
  have representation (Z : TimePartition T) (ds) : (nnScore Z ds : ℝ)=realScore Z ds :=
    score_coe_eq Z k'.val x ds
  let c : ℝ := ((k'.val : ℝ)+1)^2
  let M : ℝ := 1+2*Cg.val*c
  let E : ℝ := 2+8*c
  have hc : 0≤c := sq_nonneg _
  have hM : 0≤M := add_nonneg zero_le_one (mul_nonneg
    (mul_nonneg (by norm_num) (zero_le_one.trans Cg.property)) hc)
  have hE : 0≤E := add_nonneg (by norm_num) (mul_nonneg (by norm_num) hc)
  have hMeet := heatPracticalCatalog_commonCut_score_internal hC hQ Cg F.property.2.1 Q.property.2.1 uF f hf x
  change score ≤ M*(realScore F.val.time fData+realScore Q.val.time (qData uF)) at hMeet
  have hSelfF := (heatPracticalCatalogPath_selected_selfScore_internal P.time F.val.time F.val j p
    (planeNVBComparison_timeRefinement_internal P k Cg Cr F) hC nodeF x hxF f hf).2
  change (nnScore F.val.time fData : ℝ) ≤ _ at hSelfF
  rw [representation] at hSelfF
  have hSelfQ := (heatPracticalCatalogPath_selected_selfScore_internal P.time Q.val.time Q.val j p
    hQ hD nodeQ x hxQ f hf).2
  change (nnScore Q.val.time (qData uQ) : ℝ) ≤ _ at hSelfQ
  rw [representation] at hSelfQ
  have hSF : realScore F.val.time fData ≤ ηF^2 := hSelfF.trans
    (temporal_sum_le_pooled F.val P.time j (planeNVBComparison_timeRefinement_internal P k Cg Cr F) p x hxF f hf)
  have hSQ : realScore Q.val.time (qData uQ) ≤ ηQ^2 := hSelfQ.trans
    (temporal_sum_le_pooled Q.val P.time j hQ p x hxQ f hf)
  have hPath := heatPracticalCatalogPath_perturbation_internal hD Q.val.time nodeQ uF uQ f hf x
  change (nnScore Q.val.time (qData uF) : ℝ) ≤ 3*(nnScore Q.val.time (qData uQ) : ℝ)+E*‖uF-uQ‖^2 at hPath
  rw [representation,representation] at hPath
  have hQbound : realScore Q.val.time (qData uF) ≤ 3*ηQ^2+E*(4*R.val^2*(ηF^2+ηQ^2)) :=
    hPath.trans (add_le_add (mul_le_mul_of_nonneg_left hSQ (by norm_num))
      (mul_le_mul_of_nonneg_left hField hE))
  have hcombined := hMeet.trans (mul_le_mul_of_nonneg_left (add_le_add hSF hQbound) hM)
  have hbase : ηF^2+3*ηQ^2 ≤ 3*(ηF^2+ηQ^2) := by
    nlinarith only [sq_nonneg ηF]
  have hcost : ηF^2+(3*ηQ^2+E*(4*R.val^2*(ηF^2+ηQ^2))) ≤
      (3+4*R.val^2*E)*(ηF^2+ηQ^2) := by
    calc
      _ = (ηF^2+3*ηQ^2)+E*(4*R.val^2*(ηF^2+ηQ^2)) := (add_assoc ..).symm
      _ ≤ 3*(ηF^2+ηQ^2)+E*(4*R.val^2*(ηF^2+ηQ^2)) := add_le_add hbase le_rfl
      _ = _ := by ring
  have hfinal := hcombined.trans (mul_le_mul_of_nonneg_left hcost hM)
  have hk : k'.val=k.val := Nat.sub_add_cancel k.property
  simpa only [M,E,c,hk,mul_assoc] using hfinal


end SpaceTimeOptimality.Optimality
