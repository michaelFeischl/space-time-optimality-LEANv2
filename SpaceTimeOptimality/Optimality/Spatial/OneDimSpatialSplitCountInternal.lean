module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimIsSpatialStepAnchor
public import SpaceTimeOptimality.Optimality.Spatial.OneDimPrismCount
public import SpaceTimeOptimality.Optimality.Spatial.OneDimTreeRefinementCount
public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestMeshCount
import Mathlib.Algebra.BigOperators.Fin

/-! A one-dimensional necessary patch bisects one physical leaf. -/

public section

namespace SpaceTimeOptimality.Optimality

private theorem sum_eq_succ_of_single_increment {n : ℕ} {f g : Fin n → ℕ}
    (i : Fin n) (hi : g i = f i + 1) (hrest : ∀ j, j ≠ i → g j = f j) :
    (∑ j, g j) = (∑ j, f j) + 1 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i), hi]
  have h : (Finset.univ.erase i).sum g = (Finset.univ.erase i).sum f :=
    Finset.sum_congr rfl (fun j hj => hrest j (Finset.ne_of_mem_erase hj))
  rw [h]
  ac_rfl

/-- Bisecting exactly one leaf in one physical root increases the forest's
cell count by one irrespective of which blocking neighbor is bisected. -/
theorem OneDimForestMesh.cells_length_eq_succ_of_tree_split
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {M N : OneDimForestMesh domain rootCount} (root : Fin rootCount.val)
    (h : OneDimTreeSplit (M.refinement root) (N.refinement root))
    (hrest : ∀ j, j ≠ root → N.refinement j = M.refinement j) :
    N.cells.length = M.cells.length + 1 := by
  simp only [cells_length_eq_sum_numLeaves, ← Fin.sum_univ_def]
  exact sum_eq_succ_of_single_increment root h.numLeaves_eq_succ fun j hj =>
    congrArg BinaryTree.numLeaves (hrest j hj)

/-- A spatial step on the literal space-time mesh adds one physical prism. -/
theorem OneDimSpaceTimeMesh.IsSpatialStep.prismCount_eq_add_one
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {tEnd : {t : ℝ // 0 < t}} {P Q : OneDimSpaceTimeMesh domain rootCount tEnd}
    (h : P.IsSpatialStep Q) : Q.prismCount = P.prismCount + 1 := by
  obtain ⟨tp, sp⟩ := P
  obtain ⟨tq, sq⟩ := Q
  obtain ⟨heq, i, r, hr, hother, hslabs⟩ := h
  change tp = tq at heq
  subst tq
  simp only [Fin.cast_refl] at hr hother hslabs
  simp only [OneDimSpaceTimeMesh.prismCount, ← Fin.sum_univ_def]
  apply sum_eq_succ_of_single_increment i
  · exact OneDimForestMesh.cells_length_eq_succ_of_tree_split r hr hother
  · intro j hj
    exact congrArg (fun M : OneDimForestMesh domain rootCount => M.cells.length) (hslabs j hj)

end SpaceTimeOptimality.Optimality
