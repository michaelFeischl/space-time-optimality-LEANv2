module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimSpatialSplitCountInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimNeighborOverlayBudgetInternal

/-! Exact cost of an arbitrary finite 1D search prefix and the resulting
physical size bound at the budget acceptance test. -/

public section

namespace SpaceTimeOptimality.Optimality

/-- The starting forest plus the number of executed singleton patches is
the number of leaves at the end of the entire prefix. -/
theorem OneDimForestMesh.cells_length_last_of_split_prefix
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}} {n : ℕ}
    (history : Fin (n + 1) → OneDimForestMesh domain rootCount)
    (hstep : ∀ j : Fin n, ∃ r,
      OneDimTreeSplit ((history j.castSucc).refinement r) ((history j.succ).refinement r) ∧
      ∀ l, l ≠ r → (history j.succ).refinement l = (history j.castSucc).refinement l) :
    (history (Fin.last n)).cells.length = (history 0).cells.length + n := by
  have h (i : Fin (n + 1)) : (history i).cells.length = (history 0).cells.length + i.val := by
    induction i using Fin.induction with
    | zero => simp
    | succ j ih =>
      obtain ⟨r, hr, hrest⟩ := hstep j
      have hc := cells_length_eq_succ_of_tree_split r hr hrest
      simpa only [Fin.val_succ, Fin.val_castSucc, Nat.add_assoc] using
        hc.trans (congrArg (fun x => x + 1) ih)
  exact h (Fin.last n)

/-- An affordable tiling of 1D stopping prefixes realizes at most 3B prisms,
with each stored W obtained by counting its executed singleton patches from
the prescribed starting forest. -/
theorem OneDimSpaceTimeMesh.neighborOverlay_prismCount_le_of_split_prefixes
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {tEnd : {t : ℝ // 0 < t}} (M : OneDimSpaceTimeMesh domain rootCount tEnd)
    (initial localTime spatialError : (ℝ × ℝ) → NNReal)
    (interface : (ℝ × ℝ) → (ℝ × ℝ) → NNReal) (cost : (ℝ × ℝ) → ℕ)
    (τ : NNReal) (B : ℕ) (hτ : 0 < τ) (hB : 0 < B)
    (n : Fin M.time.slabCount → ℕ)
    (history : ∀ i, Fin (n i + 1) → OneDimForestMesh domain rootCount)
    (hstep : ∀ i (j : Fin (n i)), ∃ r,
      OneDimTreeSplit ((history i j.castSucc).refinement r) ((history i j.succ).refinement r) ∧
      ∀ l, l ≠ r → (history i j.succ).refinement l = (history i j.castSucc).refinement l)
    (hlast : ∀ i, history i (Fin.last (n i)) = M.spatial i)
    (hcost : ∀ i, cost (M.time.cut i.castSucc, M.time.cut i.succ) =
      (history i 0).cells.length + n i)
    (hprice : M.time.tilingPrice initial localTime spatialError interface cost
        (τ ^ 2 / B) ≤ τ ^ 2) : M.neighborOverlayInternal.prismCount ≤ 3 * B := by
  apply M.neighborOverlay_prismCount_le_of_price initial localTime spatialError interface cost τ B hτ hB _ hprice
  intro i
  rw [← hlast i, hcost]
  exact (OneDimForestMesh.cells_length_last_of_split_prefix (history i) (hstep i)).le

end SpaceTimeOptimality.Optimality
