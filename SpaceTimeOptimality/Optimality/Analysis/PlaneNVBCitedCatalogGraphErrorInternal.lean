module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPracticalCatalogGraphErrorInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBCitedUniformErrorEstimatesInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSelectedTrialSlabInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBProjectedTimeTrialMembershipInternal

/-! Broken approximation by the fine-solution moments on a graded search path,
paid for by the measured fine estimator and the actual local catalog prices. -/
public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0 < n})

/-- The reliability constant is uniform over all search paths. Each local
polynomial and price is computed from the same selected fine solution. -/
theorem planeNVBCited_catalogGraphError_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (reliable : PlaneNVBCitedUniformReliabilityInternal (a := a) p k) :
    ∃ R : {c : ℝ // 0 < c}, ∀ (Cstb : {c : ℝ // 0 < c}) {T : {t : ℝ // 0 < t}}
      (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
      (Cg : {c : ℝ // 1 ≤ c}) (Cr : {c : ℝ // 0 < c})
      (F : P.ComparisonMeshInternal k Cg Cr),
      F.val.UsesMassProjectorStabilityInternal p Cstb →
      ∀ (x : SpatialH10 n₂ Ω)
        (hx : x ∈ planeNVBConformingFESpace p (F.val.spatial ⟨0,F.val.time.slabCount_pos⟩))
        (f : Lp (SpatialL2 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)))
        (hf : HeatModelLoadHasInitialH1 n₂ Ω T P.time f)
        {C : Finset (ℝ × ℝ)} (hC : TimePartition.IsTimeForestCatalog k P.time F.val.time C)
        (A : TimePartition T) (hnode : ∀ i : Fin A.slabCount, (A.cut i.castSucc,A.cut i.succ) ∈ C),
      let j := k.val-2
      let k' : {q : ℕ // 2 ≤ q} := ⟨j+2,Nat.le_add_left 2 j⟩
      let poly := (planeNVB_projectedTime_existsUnique_internal F.val.time F.val.spatial j p x hx f).choose
      let trial : F.val.trialStageInternal p k' :=
        ⟨poly,F.val.selectedPolynomial_mem_trialStage_internal p j x hx f⟩
      let w := (F.val.trialStageAmbientInternal p k' trial).2
      let v : Lp (SpatialH10 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)) := w.val.1
      let dv : Lp (SpatialH10Dual n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)) := w.val.2.val.2
      let J := (spatialGelfandPivotCLMInternal n₂ Ω).comp (spatialH10ValueContinuousInternal n₂ Ω)
      let data := fun i : Fin A.slabCount => heatPracticalCatalogNodeDataInternal hC v f hf
        ⟨(A.cut i.castSucc,A.cut i.succ), hnode i⟩
      let B := fun i => heatTemporalPolynomial_ofCoeffs k.val (data i).1
      let BD := fun i => PolynomialModule.map ℝ J.toLinearMap (B i)
      let η := F.val.measuredEstimatorInternal P.time j
        (planeNVBComparison_timeRefinement_internal P k Cg Cr F) p x hx f hf
      (∑ i : Fin A.slabCount,
        ((∫ t in Ioo (A.cut i.castSucc) (A.cut i.succ), ‖v t-PolynomialModule.eval t (B i)‖^2) +
         ∫ t in Ioo (A.cut i.castSucc) (A.cut i.succ),
           ‖dv t-PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (BD i))‖^2)) ≤
        (9+8*heatTemporalInverseSquaredConstantInternal k.val)*
          (2*R.val^2*η^2 + ∑ i : Fin A.slabCount, ((data i).2 : ℝ)) := by
  obtain ⟨R,hR⟩ := reliable
  refine ⟨R,?_⟩
  intro Cstb T P Cg Cr F hsite x hx f hf C hC A hnode j k' poly trial w v dv J data B BD η
  letI := spatialH10DualRieszInnerInternal n₂ Ω
  letI : CompleteSpace (SpatialH10Dual n₂ Ω) := by unfold SpatialH10Dual; infer_instance
  let u := heatActualSolutionInternal n₂ Ω T x f
  let y : Lp (SpatialH10 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)) := u.val.1
  let dy : Lp (SpatialH10Dual n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)) := u.val.2.val.2
  let z := heatAmbientGraphPointInternal n₂ Ω T w - heatAmbientGraphPointInternal n₂ Ω T u
  have he : w = planeNVBSelectedAmbientXInternal F.val.time F.val.spatial j p x hx f := by
    obtain ⟨s,hs,_⟩ := F.val.selectedAmbient_existsUnique_fullTrial_internal p j x hx f
    have eq : s = trial := Subtype.ext hs.1
    exact (congrArg (fun q => (F.val.trialStageAmbientInternal p k' q).2) eq.symm).trans hs.2
  have herr := planeNVBCitedReliability_pooled_sq_internal P p k Cg Cr R F x hx f hf
    (hR Cstb P Cg Cr F hsite x hx f hf)
  have hgraph : ‖z‖^2 ≤ 2*R.val^2*η^2 := by
    dsimp only [z]
    rw [he, norm_sub_rev]
    exact herr
  have hcoords : ‖dv-dy‖^2 + ‖v-y‖^2 ≤ ‖z‖^2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2 z,WithLp.prod_norm_sq_eq_of_L2 z.fst]
    exact le_add_of_nonneg_right (sq_nonneg ‖z.snd‖)
  have hbroken := heatPracticalCatalogPath_graphError_internal hC hnode x f hf w
  change _ ≤ (9+8*heatTemporalInverseSquaredConstantInternal k.val)*
    (‖dv-dy‖^2+‖v-y‖^2+∑ i : Fin A.slabCount, ((data i).2 : ℝ)) at hbroken
  have hc := heatTemporalInverseSquaredConstantInternal_pos k.val
  exact hbroken.trans (mul_le_mul_of_nonneg_left (add_le_add (hcoords.trans hgraph) le_rfl) (by positivity))

end SpaceTimeOptimality.Optimality
