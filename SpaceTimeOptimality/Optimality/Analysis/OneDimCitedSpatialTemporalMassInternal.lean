module

public import SpaceTimeOptimality.Optimality.Analysis.OneDimModelFixedTrialBulkContractionInternal

/-! The temporal fixed-trial mass reduction, separated from the spatial
fixed-trial comparison so it can combine with the source cited A1x/A2x bounds
for the recomputed spatial estimator. -/

@[expose] public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

theorem oneDimCitedSpatial_temporalMass_internal
    (domain : SpatialInterval) (roots : {n : ℕ // 0 < n}) (tEnd : {t : ℝ // 0 < t})
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (Cgrad : {c : ℝ // 1 ≤ c}) (CrCFL : {c : ℝ // 0 < c})
    (P : OneDimSpaceTimeMesh domain roots tEnd) (hP : P.IsAdmissible Cgrad CrCFL)
    (Q U : OneDimAdmissibleComparisonMesh domain roots tEnd k Cgrad CrCFL P)
    (href : Q.val.Reachable k U.val)
    (Mt : Finset (Fin Q.val.time.slabCount)) (Mx : Finset Q.val.PrismTag)
    (hOut : Q.val.IsNestedMarkedOutputInternal k Cgrad CrCFL Mt Mx U.val)
    (load : Lp (SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain)
      2 (volume.restrict (Ioo 0 tEnd.val)))
    (u₀ : SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain)
    (hload : OneDimModelLoadHasInitialH1Internal domain roots tEnd P load) :
    letI : Fact (Bornology.IsBounded (domain.openDomain :
      Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    letI : InnerProductSpace ℝ (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) :=
      spatialH10DualRieszInnerInternal _ _
    letI : CompleteSpace (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) := by
      unfold SpatialH10Dual; infer_instance
    let u := oneDimRadauSolution domain roots tEnd p k Cgrad CrCFL P hP Q load u₀
    let f := fun t : ℝ => spatialGelfandPivotCLMInternal ⟨1,Nat.zero_lt_one⟩ domain.openDomain (load t)
    ∃ (d : (s : Fin U.val.time.slabCount) →
        Lp (SpatialVectorL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2
          (volume.restrict (U.val.time.slab s)))
      (w : (s : Fin U.val.time.slabCount) →
        Lp (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2
          (volume.restrict (Ioo (U.val.time.cut s.castSucc) (U.val.time.cut s.succ)))),
      (∀ s, OneDimFixedTrialSlabGradientDefectInternal domain roots tEnd Q.val p k u U.val s (d s) ∧
        HasSlabLoadDerivativeInternal f (U.val.time.cut s.castSucc) (U.val.time.cut s.succ) (w s)) ∧
      (∑ s, (‖d s‖ ^ 2 + heatSlabDataOscillationInternal (k.val-2) _ _
        (U.val.time.cut_strictMono s.castSucc_lt_succ) (w s))) +
        (1/2 : ℝ) * (∑ i ∈ Mt,
          (oneDimRadauModelTimeIndicatorSqInternal domain roots tEnd p k
            Cgrad CrCFL P hP Q load u₀ hload i).val) ≤
        ∑ i, (oneDimRadauModelTimeIndicatorSqInternal domain roots tEnd p k
          Cgrad CrCFL P hP Q load u₀ hload i).val := by
  let : Fact (Bornology.IsBounded (domain.openDomain :
      Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  let : InnerProductSpace ℝ (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) :=
    spatialH10DualRieszInnerInternal _ _
  let : CompleteSpace (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) := by
    unfold SpatialH10Dual; infer_instance
  intro u f
  obtain ⟨d,w,hfield⟩ := oneDimRadau_fixedTrialTemporalFields_exists_internal
    domain roots tEnd p k Cgrad CrCFL P hP Q U load u₀ hload href
  refine ⟨d,w,hfield,?_⟩
  let F := fun s : Fin U.val.time.slabCount =>
    ‖d s‖ ^ 2 + heatSlabDataOscillationInternal (k.val-2) _ _
      (U.val.time.cut_strictMono s.castSucc_lt_succ) (w s)
  let G := fun i : Fin Q.val.time.slabCount =>
    oneDimRadauModelTimeIndicatorSqInternal domain roots tEnd p k
      Cgrad CrCFL P hP Q load u₀ hload i
  exact oneDimNestedTemporalMass_of_parent_estimates_internal k href Mt
    (Q.val.nestedOutput_timeMarks_absent_internal k Cgrad CrCFL Mt Mx hOut)
    F G (fun i => oneDimRadauModelTimeIndicatorSq_fixedTrial_deepDescendants_internal
      domain roots tEnd p k Cgrad CrCFL P hP Q U load u₀ hload href i d w hfield)

end SpaceTimeOptimality.Optimality
