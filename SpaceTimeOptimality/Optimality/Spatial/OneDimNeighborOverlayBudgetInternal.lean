module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimNeighborOverlayCountInternal
public import SpaceTimeOptimality.Optimality.Temporal.RetainedTilingPriceInternal

/-! Physical size of the candidate mesh at an affordable positive price. -/

public section

namespace SpaceTimeOptimality.Optimality

/-- In 1D the stored cost counts physical leaves. Bounding the local leaf
counts by those costs makes every affordable path realize at most 3B prisms. -/
theorem OneDimSpaceTimeMesh.neighborOverlay_prismCount_le_of_price
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {tEnd : {t : ℝ // 0 < t}} (M : OneDimSpaceTimeMesh domain rootCount tEnd)
    (initial localTime spatialError : (ℝ × ℝ) → NNReal)
    (interface : (ℝ × ℝ) → (ℝ × ℝ) → NNReal) (cost : (ℝ × ℝ) → ℕ)
    (τ : NNReal) (B : ℕ) (hτ : 0 < τ) (hB : 0 < B)
    (hc : ∀ i, (M.spatial i).cells.length ≤ cost (M.time.cut i.castSucc, M.time.cut i.succ))
    (hprice : M.time.tilingPrice initial localTime spatialError interface cost
        (τ ^ 2 / B) ≤ τ ^ 2) : M.neighborOverlayInternal.prismCount ≤ 3 * B := by
  have hsum := M.time.sum_cost_le_budget_of_tilingPrice_le initial localTime spatialError
    interface cost τ B hτ (by exact_mod_cast hB) hprice
  have hs : (∑ i : Fin M.time.slabCount, cost (M.time.cut i.castSucc, M.time.cut i.succ)) ≤ B := by
    exact_mod_cast hsum
  have hcM : M.prismCount ≤ B := by
    unfold OneDimSpaceTimeMesh.prismCount
    rw [← Fin.sum_univ_def]
    exact (Finset.sum_le_sum fun i _ => hc i).trans hs
  exact M.neighborOverlay_prismCount_bounds.2.trans (Nat.mul_le_mul_left 3 hcM)

end SpaceTimeOptimality.Optimality
