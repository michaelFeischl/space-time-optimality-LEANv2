module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimStoppingPrefixCostInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimReachabilityCharacterizationInternal
public import SpaceTimeOptimality.Optimality.Temporal.RetainedTilingSiblingCompletenessInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimCommonUniformBase

/-! A retained tiling of the actual time forest, with executed spatial
stopping histories, supplies a full competitor and its physical price bound. -/

public section

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}} {tEnd : {t : ℝ // 0 < t}}

/-- A finite search prefix of actual singleton patches refines its initial
forest, including when it stops immediately. -/
theorem OneDimForestMesh.refines_last_of_split_prefix_internal {n : ℕ}
    (history : Fin (n+1) → OneDimForestMesh domain roots)
    (hstep : ∀ j : Fin n, ∃ r,
      OneDimTreeSplit ((history j.castSucc).refinement r) ((history j.succ).refinement r) ∧
      ∀ l, l ≠ r → (history j.succ).refinement l = (history j.castSucc).refinement l) :
    (history 0).Refines (history (Fin.last n)) := by
  have h (i : Fin (n+1)) : (history 0).Refines (history i) := by
    induction i using Fin.induction with
    | zero => exact refines_refl _
    | succ j hj =>
      apply refines_trans hj
      obtain ⟨r,hr,hrest⟩ := hstep j
      apply ((history j.castSucc).refines_iff_structurallyRefines _).2
      intro s
      by_cases hs : s = r
      · subst s; exact hr.refines
      · rw [hrest s hs]; exact OneDimTreeRefines.refl _
  exact h _

/-- From any common uniform initial generation, every retained time path
and actual prefix from its prescribed floors yields a generated admissible
three-neighbor candidate. Its prism count is at most three budgets when
the source's price test succeeds. -/
theorem OneDimSpaceTimeMesh.retainedOverlay_realizes_budget_internal
    (k : {q : ℕ // 2 ≤ q}) (Cgrad : {c : ℝ // 1 ≤ c}) (CrCFL : {c : ℝ // 0 < c})
    (P F M : OneDimSpaceTimeMesh domain roots tEnd) (gStar : ℕ)
    (hbase : ∀ i, (P.spatial i).Refines (oneDimUniformGenerationMesh domain roots gStar))
    (C retained : Finset (ℝ × ℝ)) (hC : TimePartition.IsTimeForestCatalog k P.time F.time C)
    (hret : retained ⊆ C) (hM : M.time ∈ TimePartition.retainedTilings retained Cgrad)
    (n : Fin M.time.slabCount → ℕ)
    (his : ∀ i, Fin (n i+1) → OneDimForestMesh domain roots)
    (hstart : ∀ i, his i 0 = OneDimUniformFloor.mesh domain roots gStar Cgrad CrCFL
      ⟨M.time.slabLength i,M.time.slabLength_pos i⟩)
    (hstep : ∀ i (j : Fin (n i)), ∃ r,
      OneDimTreeSplit ((his i j.castSucc).refinement r) ((his i j.succ).refinement r) ∧
      ∀ l, l ≠ r → (his i j.succ).refinement l = (his i j.castSucc).refinement l)
    (hlast : ∀ i, his i (Fin.last (n i)) = M.spatial i)
    (initial localTime spatialError : (ℝ × ℝ) → NNReal)
    (interface : (ℝ × ℝ) → (ℝ × ℝ) → NNReal) (cost : (ℝ × ℝ) → ℕ)
    (hcost : ∀ i, cost (M.time.cut i.castSucc, M.time.cut i.succ) = (his i 0).cells.length + n i)
    (τ : NNReal) (B : ℕ) (hτ : 0 < τ) (hB : 0 < B)
    (hprice : M.time.tilingPrice initial localTime spatialError interface cost (τ^2/B) ≤ τ^2) :
    ∃ U : OneDimAdmissibleComparisonMesh domain roots tEnd k Cgrad CrCFL P,
      U.val = M.neighborOverlayInternal ∧ U.val.prismCount ≤ 3*B := by
  have htime := hC.selected_tiling_isEqualMSectionRefinement_internal M.time (fun i => hret (hM.2 i))
  have hfloor i := OneDimForestMesh.refines_last_of_split_prefix_internal (his i) (hstep i)
  obtain ⟨U,hU⟩ := OneDimSpaceTimeMesh.exists_admissibleComparisonMesh_neighborOverlay k P M gStar Cgrad CrCFL
    htime hM.1 hbase (fun i => by simpa only [hstart i,hlast i] using hfloor i)
  refine ⟨U,hU,?_⟩
  rw [hU]
  exact M.neighborOverlay_prismCount_le_of_split_prefixes initial localTime spatialError interface cost τ B hτ hB
    n his hstep hlast hcost hprice

end SpaceTimeOptimality.Optimality
