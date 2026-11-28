module

public import SpaceTimeOptimality.Optimality.Analysis.OneDimModelSpatialMassReductionInternal
public import SpaceTimeOptimality.Optimality.Analysis.OneDimNestedTemporalMassInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimDeepTemporalReductionInternal

/-! Pooled contraction of the actual fixed coarse trial on the genuine
one-dimensional marked successor. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable (domain : SpatialInterval) (roots : {n : ℕ // 0 < n}) (tEnd : {t : ℝ // 0 < t})
  (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
  (Cgrad : {c : ℝ // 1 ≤ c}) (CrCFL : {c : ℝ // 0 < c})
  (Q₀ : OneDimSpaceTimeMesh domain roots tEnd) (hQ₀ : Q₀.IsAdmissible Cgrad CrCFL)
  (Q : OneDimAdmissibleComparisonMesh domain roots tEnd k Cgrad CrCFL Q₀)
  (load : Lp (SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 tEnd.val)))
  (u₀ : SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain)
  (hload : OneDimModelLoadHasInitialH1Internal domain roots tEnd Q₀ load)

/-- For any pooled legal mark at positive measured estimator, the actual
fine temporal and spatial masses of the original selected solution sum to
at most (1−θ/2) times the full old squared estimator. The fields witnessing
the new-slab masses satisfy their physical tests on every fine slab. -/
theorem oneDimModel_nestedStep_fixedTrial_bulk_contraction_internal
    (θ : {r : ℝ // 0 < r ∧ r ≤ 1}) (M : Finset Q.val.BulkTag)
    (hpos : 0 < oneDimRadauModelEstimatorInternal domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ Q load u₀ hload)
    (hm : let η := oneDimRadauModelLocalIndicatorSqInternal domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ Q load u₀ hload
      Q.val.IsBulkMarking (fun i => (η (.inl i)).val) (fun t => (η (.inr t)).val) θ.val M) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    letI : InnerProductSpace ℝ (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) := spatialH10DualRieszInnerInternal _ _
    letI : CompleteSpace (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) := by unfold SpatialH10Dual; infer_instance
    let u := oneDimRadauSolution domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ Q load u₀
    let f := fun t : ℝ => spatialGelfandPivotCLMInternal ⟨1,Nat.zero_lt_one⟩ domain.openDomain (load t)
    let η := oneDimRadauModelEstimatorInternal domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ Q load u₀ hload
    ∃ U : OneDimAdmissibleComparisonMesh domain roots tEnd k Cgrad CrCFL Q₀,
      Q.val.IsNestedMarkedOutputInternal k Cgrad CrCFL M.toLeft M.toRight U.val ∧ Q.val.Reachable k U.val ∧ U ≠ Q ∧
      ∃ (v : OneDimRadauTrialGlobalLpIntersection domain roots tEnd U.val p k)
        (d : (s : Fin U.val.time.slabCount) → Lp (SpatialVectorL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (U.val.time.slab s)))
        (w : (s : Fin U.val.time.slabCount) → Lp (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2
          (volume.restrict (Ioo (U.val.time.cut s.castSucc) (U.val.time.cut s.succ)))),
        v.val.val = u.val.val ∧
        (∀ s, OneDimFixedTrialSlabGradientDefectInternal domain roots tEnd Q.val p k u U.val s (d s) ∧
          HasSlabLoadDerivativeInternal f (U.val.time.cut s.castSucc) (U.val.time.cut s.succ) (w s)) ∧
        (∑ s, (‖d s‖^2 + heatSlabDataOscillationInternal (k.val-2) _ _ (U.val.time.cut_strictMono s.castSucc_lt_succ) (w s))) +
          (∑ q : U.val.PrismTag, oneDimRadauPrismTagSqInternal U.val p k v load q) ≤ (1-θ.val/2)*η^2 := by
  classical
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  let : InnerProductSpace ℝ (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) := spatialH10DualRieszInnerInternal _ _
  let : CompleteSpace (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) := by unfold SpatialH10Dual; infer_instance
  intro u f η
  obtain ⟨U,hOut,href,hne,v,he,hspace⟩ := oneDimModel_nestedStep_spatialMassReduction_internal domain roots tEnd p k
    Cgrad CrCFL Q₀ hQ₀ Q load u₀ hload θ M hpos hm
  obtain ⟨d,w,hfield⟩ := oneDimRadau_fixedTrialTemporalFields_exists_internal domain roots tEnd p k Cgrad CrCFL
    Q₀ hQ₀ Q U load u₀ hload href
  refine ⟨U,hOut,href,hne,v,d,w,he,hfield,?_⟩
  let ηloc := oneDimRadauModelLocalIndicatorSqInternal domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ Q load u₀ hload
  let tOld := fun i : Fin Q.val.time.slabCount => (ηloc (.inl i)).val
  let xOld := fun t : Q.val.PrismTag => (ηloc (.inr t)).val
  let mass := fun s : Fin U.val.time.slabCount => ‖d s‖^2 + heatSlabDataOscillationInternal (k.val-2) _ _
    (U.val.time.cut_strictMono s.castSucc_lt_succ) (w s)
  let fine := oneDimRadauPrismTagSqInternal U.val p k v load
  have htime := oneDimNestedTemporalMass_of_parent_estimates_internal k href M.toLeft
    (Q.val.nestedOutput_timeMarks_absent_internal k Cgrad CrCFL M.toLeft M.toRight hOut) mass
    (fun i => ηloc (.inl i)) (fun i => oneDimRadauModelTimeIndicatorSq_fixedTrial_deepDescendants_internal
      domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ Q U load u₀ hload href i d w hfield)
  have hsum : (∑ i, tOld i) + (∑ t, xOld t) = η^2 := by
    rw [Fintype.sum_sigma]
    exact (oneDimRadauModelEstimatorInternal_sq domain roots tEnd p k Cgrad CrCFL Q₀ hQ₀ Q load u₀ hload).symm
  have hbulk : θ.val*η^2 ≤ (∑ i ∈ M.toLeft, tOld i) + ∑ t ∈ M.toRight, xOld t := by
    change θ.val*Q.val.bulkTotalSq tOld xOld ≤ Q.val.bulkMarkedSq tOld xOld M at hm
    rw [Q.val.bulkTotalSq_eq,← Finset.toLeft_disjSum_toRight (u := M),Q.val.bulkMarkedSq_disjSum] at hm
    simpa only [← hsum,Fintype.sum_sigma] using hm
  change (∑ s, mass s) + (1/2:ℝ)*(∑ i ∈ M.toLeft, tOld i) ≤ ∑ i, tOld i at htime
  change (∑ t, fine t) + (1/2:ℝ)*(∑ t ∈ M.toRight, xOld t) ≤ ∑ t, xOld t at hspace
  change (∑ s, mass s) + (∑ t, fine t) ≤ (1-θ.val/2)*η^2
  linarith only [htime,hspace,hsum,hbulk]

end SpaceTimeOptimality.Optimality
