module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPracticalCatalogNodeDataCharacterization
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBProjectedTimeTrialMembershipInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBTrialStageFineGradientIdentityInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCatalogSearchCellTruncatedPrice
public import SpaceTimeOptimality.Optimality.Temporal.RetainedTilingDependentScoreInternal
public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchLeafSum

/-! Literal practical path price on actual retained graded tilings. Both spatial
and temporal terms use the same whole selected Radau family and original load. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

@[expose] noncomputable def planeNVBPhysicalRetainedPathScore
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}
    (P : TimePartition T) (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (j : ℕ) (p : {q : ℕ // 1 ≤ q})
    (x : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω)
    (hx : x ∈ planeNVBConformingFESpace p (Q.spatial ⟨0, Q.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hload : HeatModelLoadHasInitialH1 ⟨2, Nat.zero_lt_succ 1⟩ Ω T P f)
    (C : {C : Finset (ℝ × ℝ) //
      TimePartition.IsTimeForestCatalog ⟨j + 2, Nat.le_add_left 2 j⟩ P Q.time C})
    (state : PlaneNVBCappedSearchCatalogState a C.val)
    (Cgrad : {c : ℝ // 1 ≤ c}) (β : {b : NNReal // 0 < b})
    (path : TimePartition.retainedTilings (tEnd := T) state.retainedIntervalsInternal Cgrad) :
    NNReal := by
  classical
  let k : {q : ℕ // 2 ≤ q} := ⟨j + 2, Nat.le_add_left 2 j⟩
  let poly := (planeNVB_projectedTime_existsUnique_internal Q.time Q.spatial j p x hx f).choose
  let trial : Q.trialStageInternal p k :=
    ⟨poly, Q.selectedPolynomial_mem_trialStage_internal p j x hx f⟩
  let u := (Q.trialStageAmbientInternal p k trial).2.val.1
  let node (i : Fin path.val.slabCount) : {q : ℝ × ℝ // q ∈ C.val} :=
    ⟨(path.val.cut i.castSucc, path.val.cut i.succ),
      state.retainedIntervals_subset_catalog_internal (path.property.2 i)⟩
  let memory (i : Fin path.val.slabCount) :=
    (state.retainedMemoryOption (node i)).get
      (state.retainedMemoryOption_isSome_of_mem_internal (node i) (path.property.2 i))
  let data (i : Fin path.val.slabCount) :=
    heatPracticalCatalogNodeDataInternal C.property u f hload (node i)
  let value (i : Fin path.val.slabCount) (t : ℝ) :=
    ∑ q : Fin (k.val + 1), t ^ q.val • (data i).1 q
  let duration (i : Fin path.val.slabCount) : NNReal :=
    ⟨path.val.cut i.succ - path.val.cut i.castSucc,
      sub_nonneg.mpr (path.val.cut_strictMono i.castSucc_lt_succ).le⟩
  let first : Fin path.val.slabCount := ⟨0, path.val.slabCount_pos⟩
  let initial : NNReal := duration first * ‖x - value first 0‖₊ ^ 2
  let localTerms : NNReal := ∑ i, (data i).2
  let interfaces : NNReal := ∑ i : Fin path.val.slabCount,
    if hi : i.val + 1 < path.val.slabCount then
      let next : Fin path.val.slabCount := ⟨i.val + 1, hi⟩
      min (duration i) (duration next) *
        ‖value i (path.val.cut i.succ) - value next (path.val.cut i.succ)‖₊ ^ 2
    else 0
  let spatialTerms : NNReal := ∑ i : Fin path.val.slabCount,
    ((memory i).leafSum
      (planeNVBCatalogSearchCellTruncatedPriceInternal P Q.time Q.spatial j p x hx f C (node i)) +
      β.val * ((memory i).cost : NNReal))
  exact initial + localTerms + interfaces + spatialTerms

end SpaceTimeOptimality.Optimality
