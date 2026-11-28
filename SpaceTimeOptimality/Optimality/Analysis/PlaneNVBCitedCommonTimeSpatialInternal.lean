module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCommonCutComparisonInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBCitedFieldComparisonInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBTrialStageFineGradientIdentityInternal

public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

private theorem gradient_compLp_norm
    {Ω : Opens NVBPlane} [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    {μ : Measure ℝ} (u : Lp (SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 μ) :
    ‖(heatSpatialGradientCLM_internal ⟨2,Nat.zero_lt_succ 1⟩ Ω).compLp u‖ = ‖u‖ := by
  let L := heatSpatialGradientCLM_internal ⟨2,Nat.zero_lt_succ 1⟩ Ω
  have hL (z : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω) : ‖L z‖ = ‖z‖ := by
    change ‖spatialH10GradientLinear ⟨2,Nat.zero_lt_succ 1⟩ Ω z‖ = ‖z‖
    rw [spatialH10GradientLinear_apply,spatialH10_norm_eq_gradientNorm]
    rfl
  apply le_antisymm (Lp.norm_le_norm_of_ae_le _) (Lp.norm_le_norm_of_ae_le _)
  all_goals
    filter_upwards [L.coeFn_compLp u] with t h
    rw [h,hL]

private theorem gradient_compLp_sub_norm
    {Ω : Opens NVBPlane} [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    {μ : Measure ℝ} (u v : Lp (SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 μ) :
    let L := heatSpatialGradientCLM_internal ⟨2,Nat.zero_lt_succ 1⟩ Ω
    ‖L.compLp u-L.compLp v‖^2 = ‖u-v‖^2 := by
  intro L
  have hsub : L.compLp u-L.compLp v = L.compLp (u-v) :=
    (map_sub (L.compLpₗ 2 μ) u v).symm
  exact (congrArg (fun w => ‖w‖^2) hsub).trans
    (congrArg (fun z : ℝ => z^2) (gradient_compLp_norm (u-v)))

private theorem spatial_sum_le_pooled
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T) (P : TimePartition T)
    (j : ℕ) (hQ : P.IsEqualMSectionRefinement ⟨j+2,Nat.le_add_left 2 j⟩ Q.time)
    (p : {q : ℕ // 1≤q}) (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hx : x ∈ planeNVBConformingFESpace p (Q.spatial ⟨0,Q.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 ⟨2,Nat.zero_lt_succ 1⟩ Ω T P f) :
    (∑ i : Fin Q.time.slabCount, ∑ l : Fin (Q.spatial i).val.leafNodes.length,
      (planeNVBSpatialIndicatorSqInternal Q.time Q.spatial j p x hx f i l : ℝ)) ≤
      (Q.measuredEstimatorInternal P j hQ p x hx f hf)^2 := by
  rw [Q.measuredEstimator_sq_internal P j hQ p x hx f hf]
  apply le_add_of_nonneg_left
  exact Finset.sum_nonneg fun i _ => NNReal.coe_nonneg _

/-- The actual least common-cut overlay forests have linear physical count
and full spatial price bounded by the two actual cited estimators. The count
family depends only on horizon, floor generation and forward grading; the
reliability constant precedes all later horizon, mesh and data inputs. -/
theorem planeNVBCited_commonCut_spatial_internal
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
      let A := TimePartition.commonCutPartitionInternal Q.val.time F.val.time
      let N := fun i => a.slabFloorInternal gStar Cg Cr ⟨A.slabLength i,A.slabLength_pos i⟩
      let ηF := F.val.measuredEstimatorInternal P.time j
        (planeNVBComparison_timeRefinement_internal P k Cg Cr F) p x hxF f hf
      let ηQ := Q.val.measuredEstimatorInternal P.time j
        (planeNVBComparison_timeRefinement_internal P k Cg Cr Q) p x hxQ f hf
      A.IsForwardGraded Cg ∧
      ∃ S : Fin A.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a,
        (∀ i, Relation.ReflTransGen PlaneNVBMeshV2.FixedPatchStep (N i) (S i) ∧
          (∀ q, Q.val.time.slab q ⊆ A.slab i →
            Relation.ReflTransGen PlaneNVBMeshV2.FixedPatchStep (Q.val.spatial q) (S i)) ∧
          ∀ V, Relation.ReflTransGen PlaneNVBMeshV2.FixedPatchStep (N i) V →
            (∀ q, Q.val.time.slab q ⊆ A.slab i →
              Relation.ReflTransGen PlaneNVBMeshV2.FixedPatchStep (Q.val.spatial q) V) →
            Relation.ReflTransGen PlaneNVBMeshV2.FixedPatchStep (S i) V) ∧
        (∑ i,(S i).val.cells.toFinset.card) ≤ K T gStar Cg * Q.val.prismCount ∧
        (∑ i : Fin A.slabCount,
          (planeNVBSearchCellForestPriceInternal F.val.time F.val.spatial j p x hxF f A i (S i) : ℝ)) ≤
          (4*R.val^2+1)*(ηF^2+ηQ^2) := by
  classical
  have geometry (T : {t : ℝ // 0<t}) (gStar : ℕ) (Cg : {c : ℝ // 1≤c}) :=
    PlaneNVBInitialV2.commonCut_comparisonForests_internal (a:=a) (T:=T) gStar Cg
  choose K hK using geometry
  refine ⟨K,?_⟩
  intro p k reliable
  obtain ⟨R,hR⟩ := planeNVBCitedFieldComparison_internal p k reliable
  refine ⟨R,?_⟩
  intro Cstb T P gStar Cg Cr F Q hsitesF hsitesQ x hxF hxQ f hf j A N ηF ηQ
  obtain ⟨hgrade,S,hgeom,hcount⟩ := hK T gStar Cg Cr k P.time Q.val F.val
    (PlaneNVBSpaceTimeMeshV2.reachable_parent_internal Q.property.1).1
    (PlaneNVBSpaceTimeMeshV2.reachable_parent_internal F.property.1).1
    Q.property.2 F.property.2.1
  refine ⟨hgrade,S,hgeom,hcount,?_⟩
  let k' : {q : ℕ // 2≤q} := ⟨j+2,Nat.le_add_left 2 j⟩
  let PF := (planeNVB_projectedTime_existsUnique_internal F.val.time F.val.spatial j p x hxF f).choose
  let PQ := (planeNVB_projectedTime_existsUnique_internal Q.val.time Q.val.spatial j p x hxQ f).choose
  let vF : F.val.trialStageInternal p k' :=
    ⟨PF,F.val.selectedPolynomial_mem_trialStage_internal p j x hxF f⟩
  let vQ : Q.val.trialStageInternal p k' :=
    ⟨PQ,Q.val.selectedPolynomial_mem_trialStage_internal p j x hxQ f⟩
  let uF := (F.val.trialStageAmbientInternal p k' vF).2.val.1
  let uQ := (Q.val.trialStageAmbientInternal p k' vQ).2.val.1
  let gF := planeNVBSearchCellFineGradientInternal F.val.time F.val.spatial j p x hxF f
  let gQ := planeNVBSearchCellFineGradientInternal Q.val.time Q.val.spatial j p x hxQ f
  let L := heatSpatialGradientCLM_internal ⟨2,Nat.zero_lt_succ 1⟩ Ω
  have hF : gF = L.compLp uF := F.val.fineGradient_eq_trialStageGradient_internal j p x hxF f
  have hQ : gQ = L.compLp uQ := Q.val.fineGradient_eq_trialStageGradient_internal j p x hxQ f
  have hgradient : ‖gF-gQ‖^2 = ‖uF-uQ‖^2 :=
    (congrArg (fun w => ‖w‖^2) (congrArg₂ (·-·) hF hQ)).trans
      (gradient_compLp_sub_norm uF uQ)
  have hfield : ‖uF-uQ‖^2 ≤ 4*R.val^2*(ηF^2+ηQ^2) :=
    hR Cstb P Cg Cr F Q hsitesF hsitesQ x hxF hxQ f hf
  have hspatial : (∑ i : Fin Q.val.time.slabCount,
      ∑ l : Fin (Q.val.spatial i).val.leafNodes.length,
        (planeNVBSpatialIndicatorSqInternal Q.val.time Q.val.spatial j p x hxQ f i l : ℝ)) ≤ ηQ^2 :=
    spatial_sum_le_pooled Q.val P.time j
      (planeNVBComparison_timeRefinement_internal P k Cg Cr Q) p x hxQ f hf
  calc
    _ ≤ ‖gF-gQ‖^2 + ∑ i : Fin Q.val.time.slabCount,
        ∑ l : Fin (Q.val.spatial i).val.leafNodes.length,
          (planeNVBSpatialIndicatorSqInternal Q.val.time Q.val.spatial j p x hxQ f i l : ℝ) :=
      planeNVBSearchCommonCutPrice_le_spatialIndicator_internal F.val.time F.val.spatial
        Q.val.time Q.val.spatial j p x hxF hxQ f S (fun i q hsub => (hgeom i).2.1 q hsub)
    _ ≤ 4*R.val^2*(ηF^2+ηQ^2)+ηQ^2 := by
      rw [hgradient]
      exact add_le_add hfield hspatial
    _ ≤ 4*R.val^2*(ηF^2+ηQ^2)+(ηF^2+ηQ^2) :=
      add_le_add le_rfl (show ηQ^2 ≤ ηF^2+ηQ^2 from le_add_of_nonneg_left (sq_nonneg ηF))
    _ = (4*R.val^2+1)*(ηF^2+ηQ^2) := by ring

end SpaceTimeOptimality.Optimality
