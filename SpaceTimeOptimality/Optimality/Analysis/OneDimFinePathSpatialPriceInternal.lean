module

public import SpaceTimeOptimality.Optimality.Analysis.OneDimPhysicalPricedStoppingInternal
public import SpaceTimeOptimality.Optimality.Analysis.OneDimModelBudgetSearchInternal

/-! At all sufficiently large budgets every tie choice retains the fine
temporal path and its actual total spatial cost is small with the price. -/

public section

open Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {m : ℕ // 0<m}} {T : {t : ℝ // 0<t}}
    {P : TimePartition T} (F : OneDimSpaceTimeMesh domain roots T)
    (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q}) (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c}) (gStar : ℕ)
    [Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]
    {C : Finset (ℝ × ℝ)} (hC : TimePartition.IsTimeForestCatalog k P F.time C)
local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {d : ℕ // 0<d})
local notation "Ω" => domain.openDomain
local notation "Mesh" => OneDimForestMesh domain roots

/-- On the fine temporal path, only the three practical temporal price
terms survive as the price tends to zero. Every spatial stopping output is
allowed and B₀ is chosen before the trial, forcing, price, and ties. -/
theorem oneDimFinePath_spatialPrice_le_internal (hg : F.time.IsForwardGraded Cg) :
    let N := fun z : C => OneDimUniformFloor.mesh domain roots gStar Cg Cr
      ⟨z.val.2-z.val.1,sub_pos.mpr (hC.node_left_lt_right_internal z.val z.property)⟩
    ∃ B₀ : ℕ, ∀ B≥B₀, ∀ (u : OneDimRadauTrialGlobalLpIntersection domain roots T F p k)
      (f : Lp (SpatialL2 n₁ Ω) 2 (volume.restrict (Ioo 0 T.val))) (hf : HeatModelLoadHasInitialH1 n₁ Ω T P f)
      (x : SpatialH10 n₁ Ω) (β : NNReal) (out : (ℝ × ℝ) → Option (Mesh × (SpatialInterval → NNReal))),
      let e := oneDimPhysicalSearchWeightInternal F p k u f
      let start := oneDimPracticalInitialPriceInternal hC u.val.val f hf x
      let time := fun z => (oneDimPracticalTimeNodeInternal hC u.val.val f hf z).2
      let jump := oneDimPracticalInterfacePriceInternal hC u.val.val f hf
      let space := fun z => (out z).elim 0 fun q => oneDimFiniteSearchLeafSumInternal F z e q.1
      let cost := fun z => (out z).elim 0 fun q => q.1.cells.length
      (∀ z : C, (N z).PricedRunInternal (oneDimFiniteSearchWeightInternal F z.val e) β B (fun _ => 0) (out z.val)) →
      F.time ∈ TimePartition.retainedTilings (C.filter fun z => (out z).isSome) Cg ∧
      F.time.tilingPrice start time space jump cost β ≤
        F.time.tilingPrice start time (fun _ => 0) jump (fun _ => 0) β+(F.time.slabCount : NNReal)*(3*β*B₀) := by
  classical
  intro N
  have th (z : C) := oneDimPhysicalPricedSearch_eventualCostError_internal F p k (N z)
    (oneDimUniformGenerationMesh_isTwoToOneGraded domain roots _)
  let b := fun z : C => (th z).choose
  let B₀ := Finset.univ.sup b
  refine ⟨B₀,?_⟩
  intro B hB u f hf x β out e start time jump space cost hrun
  have hc (z : C) : b z≤B₀ := Finset.le_sup (f:=b) (Finset.mem_univ _)
  have hnode (z : C) := (th z).choose_spec B ((hc z).trans hB) u f z.val β (out z.val) (hrun z)
  constructor
  · apply TimePartition.mem_retainedTilings_of_leaves F.time _ Cg hg
    intro z hz
    have hzc := hC.roots_leaves_subset.2 hz
    obtain ⟨M,v,he,_,_⟩ := hnode ⟨z,hzc⟩
    exact Finset.mem_filter.mpr ⟨hzc,by rw [he]; rfl⟩
  · apply TimePartition.tilingPrice_spatial_error_le
    intro i z
    have hz : z∈C := hC.roots_leaves_subset.2 (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    obtain ⟨M,v,he,_,hprice⟩ := hnode ⟨z,hz⟩
    dsimp only [space,cost]
    rw [he]
    exact hprice.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hc ⟨z,hz⟩) (by positivity))

end SpaceTimeOptimality.Optimality
