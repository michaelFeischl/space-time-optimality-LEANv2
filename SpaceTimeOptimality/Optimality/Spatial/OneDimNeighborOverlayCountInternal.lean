module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimPrismCount
public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestRefinesLattice
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

public section

namespace SpaceTimeOptimality.Optimality

private theorem join_numLeaves_le (A B : BinaryTree Unit) :
    (OneDimTreeRefines.join A B).numLeaves ≤ A.numLeaves + B.numLeaves := by
  induction A generalizing B with
  | nil => simp [OneDimTreeRefines.join, BinaryTree.numLeaves]
  | node v l r il ir =>
    cases v
    cases B with
    | nil => simp [OneDimTreeRefines.join, BinaryTree.numLeaves]
    | node w l' r' =>
      cases w
      simp only [OneDimTreeRefines.join, BinaryTree.numLeaves]
      have := il l'
      have := ir r'
      omega

theorem OneDimForestMesh.cells_length_treeJoin_le
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M N : OneDimForestMesh domain rootCount) :
    (M.treeJoin N).cells.length ≤ M.cells.length + N.cells.length := by
  simp only [cells_length_eq_sum_numLeaves, ← Fin.sum_univ_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => join_numLeaves_le _ _

/-- The preceding slab index with the first index repeated on the left. -/
@[expose] def overlayPrevIndex : {n : ℕ} → Fin n → Fin n
  | 0, i => Fin.elim0 i
  | _ + 1, i => Fin.cases 0 Fin.castSucc i

/-- The succeeding slab index with the last index repeated on the right. -/
@[expose] def overlayNextIndex : {n : ℕ} → Fin n → Fin n
  | 0, i => Fin.elim0 i
  | n + 1, i => Fin.lastCases (Fin.last n) Fin.succ i

private theorem neighbor_cost_sum {n : ℕ} (f : Fin n → ℕ) :
    (∑ i, (f (overlayPrevIndex i) + f i + f (overlayNextIndex i))) = 3 * ∑ i, f i := by
  cases n with
  | zero => simp
  | succ n =>
    have hp : (∑ i, f (overlayPrevIndex i)) = f 0 + ∑ j : Fin n, f j.castSucc := by
      rw [Fin.sum_univ_succ]
      simp [overlayPrevIndex]
    have hn : (∑ i, f (overlayNextIndex i)) = (∑ j : Fin n, f j.succ) + f (Fin.last n) := by
      rw [Fin.sum_univ_castSucc]
      simp [overlayNextIndex]
    have hl := Fin.sum_univ_succ f
    have hr := Fin.sum_univ_castSucc f
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hp, hn]
    omega

/-- Realization of three neighboring stopping meshes on each physical slab. -/
@[expose] def OneDimSpaceTimeMesh.neighborOverlayInternal
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {tEnd : {t : ℝ // 0 < t}} (M : OneDimSpaceTimeMesh domain rootCount tEnd) :
    OneDimSpaceTimeMesh domain rootCount tEnd :=
  ⟨M.time, fun i => ((M.spatial (overlayPrevIndex i)).treeJoin (M.spatial i)).treeJoin
    (M.spatial (overlayNextIndex i))⟩

/-- The realization contains at least as many physical prisms as the input
slab meshes and at most three times their total number of prisms. -/
theorem OneDimSpaceTimeMesh.neighborOverlay_prismCount_bounds
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {tEnd : {t : ℝ // 0 < t}} (M : OneDimSpaceTimeMesh domain rootCount tEnd) :
    M.prismCount ≤ M.neighborOverlayInternal.prismCount ∧
      M.neighborOverlayInternal.prismCount ≤ 3 * M.prismCount := by
  let f := fun i => (M.spatial i).cells.length
  change ((List.finRange _).map f).sum ≤ _ ∧ _ ≤ 3 * ((List.finRange _).map f).sum
  simp only [OneDimSpaceTimeMesh.prismCount, neighborOverlayInternal, ← Fin.sum_univ_def]
  constructor
  · apply Finset.sum_le_sum
    intro i _
    exact OneDimForestMesh.cells_length_le_of_refines
      (OneDimForestMesh.refines_trans (OneDimForestMesh.refines_treeJoin_right _ _)
        (OneDimForestMesh.refines_treeJoin_left _ _))
  · rw [← neighbor_cost_sum f]
    apply Finset.sum_le_sum
    intro i _
    exact (OneDimForestMesh.cells_length_treeJoin_le _ _).trans
      (Nat.add_le_add_right (OneDimForestMesh.cells_length_treeJoin_le _ _) _)

end SpaceTimeOptimality.Optimality
