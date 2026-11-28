module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBPhysicalRetainedPathScore
public import SpaceTimeOptimality.Optimality.Analytic.HeatTemporalPolynomialCoeffProductInternal

/-! Real-valued temporal and stored-spatial summands of the literal retained-path price. -/
public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

/-- On every retained tiling the physical score is exactly the temporal
catalog price, including both kinds of jumps, plus the stored spatial errors and work. -/
theorem planeNVBRetainedPath_score_decomposition_internal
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
    let B := fun i => heatTemporalPolynomial_ofCoeffs k.val (data i).1
    let first : Fin path.val.slabCount := ⟨0,path.val.slabCount_pos⟩
    let penalty := path.val.slabLength first * ‖x-PolynomialModule.eval 0 (B first)‖^2 +
      ∑ i : Fin path.val.slabCount, if hi : i.val+1<path.val.slabCount then
        let next : Fin path.val.slabCount := ⟨i.val+1,hi⟩
        min (path.val.slabLength i) (path.val.slabLength next) *
          ‖PolynomialModule.eval (path.val.cut i.succ) (B i)-
            PolynomialModule.eval (path.val.cut i.succ) (B next)‖^2 else 0
    let spatial := ∑ i : Fin path.val.slabCount,(((memory i).leafSum
        (planeNVBCatalogSearchCellTruncatedPriceInternal P Q.time Q.spatial j p x hx f C (node i)) : ℝ)+
        (β.val : ℝ)*((memory i).cost : ℝ))
    (planeNVBPhysicalRetainedPathScore P Q j p x hx f hload C state Cgrad β path : ℝ) =
      ((∑ i,((data i).2 : ℝ))+penalty)+spatial := by
  classical
  intro k poly trial u node memory data B first penalty spatial
  let value := fun (i : Fin path.val.slabCount) (t : ℝ) => ∑ q : Fin (k.val+1), t^q.val • (data i).1 q
  let duration (i : Fin path.val.slabCount) : NNReal := ⟨path.val.cut i.succ-path.val.cut i.castSucc,
    sub_nonneg.mpr (path.val.cut_strictMono i.castSucc_lt_succ).le⟩
  let edges := ∑ i : Fin path.val.slabCount, if hi : i.val+1<path.val.slabCount then
    let next : Fin path.val.slabCount := ⟨i.val+1,hi⟩
    min (duration i) (duration next)*‖value i (path.val.cut i.succ)-value next (path.val.cut i.succ)‖₊^2 else 0
  let localPart := ∑ i,(data i).2
  let initial := duration first*‖x-value first 0‖₊^2
  let storePart := ∑ i : Fin path.val.slabCount,((memory i).leafSum
    (planeNVBCatalogSearchCellTruncatedPriceInternal P Q.time Q.spatial j p x hx f C (node i))+β.val*((memory i).cost : NNReal))
  change ((initial+localPart+edges+storePart : NNReal) : ℝ) = _
  have heval (i : Fin path.val.slabCount) (t : ℝ) : PolynomialModule.eval t (B i)=value i t :=
    heatTemporalPolynomial_ofCoeffs_eval .. 
  have hp : (initial : ℝ)+(edges : ℝ)=penalty := by
    dsimp only [penalty]
    apply congrArg₂ (·+·)
    · rw [heval]
      rfl
    · dsimp only [edges]
      rw [NNReal.coe_sum]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i.val+1<path.val.slabCount
      · simp only [hi,dite_true,NNReal.coe_mul,NNReal.coe_min,NNReal.coe_pow,coe_nnNorm,heval]
        rfl
      · simp only [hi,dite_false,NNReal.coe_zero]
  have hs : (storePart : ℝ)=spatial := by
    simp only [storePart,spatial,NNReal.coe_sum,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_natCast]
  have hl : (localPart : ℝ)=∑ i,((data i).2 : ℝ) := NNReal.coe_sum ..
  simp only [NNReal.coe_add,hs,←hp,←hl]
  ring

end SpaceTimeOptimality.Optimality
