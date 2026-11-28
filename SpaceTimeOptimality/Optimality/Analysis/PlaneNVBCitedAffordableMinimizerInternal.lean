module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBCitedRetainedMinimizerPriceInternal
public import SpaceTimeOptimality.Optimality.PriceAcceptanceInternal

/-! The affordable-competitor score bound at every actual completed planar budget. -/
public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

/-- A single threshold before the fine solve, competitor, data, budget, histories and
tie choices suffices to keep the common cut and bound every minimizing physical score. -/
theorem planeNVBCited_affordable_minimizer_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    (uniformPatchBound : ∀ (g : ℕ) (uniformNode : PlaneNVBNode r),
      uniformNode ∈ (PlaneNVBRawForestMeshV2.fullGeneration a g).leafNodes →
      ({other : PlaneNVBNode r |
        other ∈ (PlaneNVBRawForestMeshV2.fullGeneration a g).leafNodes ∧
          segment ℝ ((a.nodeTriangle uniformNode).triangle.points 0)
              ((a.nodeTriangle uniformNode).triangle.points 2) ⊆
            (a.nodeTriangle other).triangle.closedInterior}).ncard ≤ 2)
    (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
    (reliable : PlaneNVBCitedUniformReliabilityInternal (a:=a) p k)
    (T : {t : ℝ // 0<t}) (gStar : ℕ) (Cg : {c : ℝ // 1≤c}) (D : {c : ℝ // 1≤c}) :
    ∃ K : {c : ℝ // 1<c}, D.val/K.val≤1/2 ∧
      ∀ (Cstb : {c : ℝ // 0<c}) (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
        (Cr : {c : ℝ // 0<c}),
      ∀ (F Q : P.ComparisonMeshInternal k Cg Cr),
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
        let paths := TimePartition.retainedTilings (tEnd:=T) state.retainedIntervalsInternal Cg
        let score := planeNVBPhysicalRetainedPathScore P.time F.val j p x hxF f hf ⟨C,hC⟩ state Cg β
        ηF≤(target.val : ℝ)/K.val → ηQ≤(target.val : ℝ)/K.val →
        (Q.val.prismCount : ℝ)≤(budget.val : ℝ)/K.val →
        ∃ comparison : paths,comparison.val=A ∧
          (∃ minimizer : paths,∀ candidate : paths,score minimizer≤score candidate) ∧
          ∀ minimizer : paths,(∀ candidate : paths,score minimizer≤score candidate) →
            (score minimizer : ℝ)≤((target.val : ℝ)/(2*D.val))^2 := by
  obtain ⟨g,raw⟩ := planeNVBCited_retained_minimizer_price_internal (a:=a) uniformPatchBound
  obtain ⟨R,compare⟩ := raw p k reliable
  let T₀ := (1+2*Cg.val*((k.val : ℝ)+1)^2)*(3+4*R.val^2*(2+8*((k.val : ℝ)+1)^2))
  let E := 4*R.val^2+1
  let W : ℝ := g T gStar Cg
  let A₀ := T₀+4*E+4*W
  have hCg : 0≤Cg.val := zero_le_one.trans Cg.property
  have hT₀ : 0≤T₀ := by dsimp only [T₀]; positivity
  have hE : 0≤E := by dsimp only [E]; positivity
  have hW : 0≤W := Nat.cast_nonneg _
  have hA₀ : 0≤A₀ := by dsimp only [A₀]; positivity
  have hD : 0<D.val := zero_lt_one.trans_le D.property
  obtain ⟨K,hK,scale,fineK⟩ := exists_price_threshold A₀ D.val hA₀ hD
  refine ⟨⟨K,hK⟩,fineK,?_⟩
  intro Cstb P Cr F Q sF sQ x hxF hxQ f hf j k' C hC A floor w ηF ηQ target initB budget start state
    pending histories hist done β paths score smallF smallQ count
  let τ : ℝ := target.val
  let b : ℝ := budget.val
  let n : ℝ := Q.val.prismCount
  let errs := ηF^2+ηQ^2
  let cost := (β.val : ℝ)*(g T gStar Cg*Q.val.prismCount : ℕ)
  let bound := (T₀+4*E)*errs+4*cost
  have hb : 0<b := Nat.cast_pos.mpr budget.property
  have hτ : 0<τ := by exact_mod_cast target.property
  have hβ : (β.val : ℝ)=τ^2/b := by
    change ((target.val^2/(budget.val : NNReal) : NNReal) : ℝ) = τ^2/b
    rw [NNReal.coe_div,NNReal.coe_pow,NNReal.coe_natCast]
  have hcost : cost=W*((τ^2/b)*n) := by
    dsimp only [cost,W,n]; rw [Nat.cast_mul,hβ]; ring
  have he : 0≤errs := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hn : 0≤n := Nat.cast_nonneg _
  have hc : 0≤(τ^2/b)*n := mul_nonneg (div_nonneg (sq_nonneg _) hb.le) hn
  have cap : E*errs+cost≤bound := by
    dsimp only [bound]; rw [hcost]
    nlinarith only [mul_nonneg hT₀ he,mul_nonneg hE he,mul_nonneg hW hc]
  have packed : bound≤A₀*(errs+(τ^2/b)*n) := by
    dsimp only [bound,A₀]; rw [hcost]
    nlinarith only [mul_nonneg hT₀ hc,mul_nonneg hE hc,mul_nonneg hW he]
  have hP := (mul_le_mul_of_nonneg_left (show n≤b/K from count) (div_nonneg (sq_nonneg τ) hb.le)).trans_eq
    (show τ^2/b*(b/K)=τ^2/K by field_simp)
  have hpF : 0≤ηF := F.val.measuredEstimator_nonneg_internal P.time j _ p x hxF f hf
  have hpQ : 0≤ηQ := Q.val.measuredEstimator_nonneg_internal P.time j _ p x hxQ f hf
  have price : bound≤(τ/(2*D.val))^2 := calc
    _ ≤ A₀*(errs+(τ^2/b)*n) := packed
    _ ≤ A₀*((τ/K)^2+(τ/K)^2+τ^2/K) := mul_le_mul_of_nonneg_left (add_le_add
      (add_le_add (pow_le_pow_left₀ hpF smallF 2) (pow_le_pow_left₀ hpQ smallQ 2)) hP) hA₀
    _ = τ^2*(A₀*(2/K^2+1/K)) := by ring
    _ ≤ τ^2*(1/(4*D.val^2)) := mul_le_mul_of_nonneg_left scale (sq_nonneg τ)
    _ = _ := by field_simp; ring
  have fraclt : τ/(2*D.val)<τ := (div_lt_iff₀ (mul_pos (by norm_num) hD)).mpr (by
    nlinarith only [mul_le_mul_of_nonneg_left D.property hτ.le,hτ])
  have strict : E*errs+cost<τ^2 := (cap.trans price).trans_lt
    ((sq_lt_sq₀ (div_nonneg hτ.le (mul_nonneg (by norm_num) hD.le)) hτ.le).mpr fraclt)
  obtain ⟨common,hcommon,_,attained,minBound⟩ := compare Cstb P gStar Cg Cr F Q sF sQ x hxF hxQ f hf hC
    target initB budget start state pending histories hist done strict
  refine ⟨common,hcommon,attained,?_⟩
  intro minimizer hmin
  apply le_trans _ price
  have measured : (score minimizer : ℝ) ≤ (T₀+4*E)*errs+
      4*(β.val : ℝ)*(g T gStar Cg*Q.val.prismCount : ℕ) := minBound minimizer hmin
  simpa only [bound,cost,mul_assoc] using measured

end SpaceTimeOptimality.Optimality
