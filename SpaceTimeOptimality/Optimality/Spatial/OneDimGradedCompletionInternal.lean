module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimPhysicalInternalNodesInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestMeshCount
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Fin

/-! The finite physical-cell enlargement in the one-dimensional graded
completion argument. The root-tree realization and grading proof are separate. -/

public section

namespace SpaceTimeOptimality.Optimality

/-- A full binary root tree has one more leaf than bisected nodes. This
identity turns the source's internal-node count into its physical leaf count. -/
theorem OneDimTreeRefines.internalPaths_card_add_one
    (A : BinaryTree Unit) :
    (OneDimTreeRefines.internalPaths A).card + 1 = A.numLeaves := by
  classical
  induction A with
  | nil => simp [OneDimTreeRefines.internalPaths, BinaryTree.numLeaves]
  | node value left right ihLeft ihRight =>
      cases value
      have hnil : ([] : List Bool) ∉
          (OneDimTreeRefines.internalPaths left).image (false :: ·) ∪
            (OneDimTreeRefines.internalPaths right).image (true :: ·) := by
        simp
      have hdisj : Disjoint
          ((OneDimTreeRefines.internalPaths left).image (false :: ·))
          ((OneDimTreeRefines.internalPaths right).image (true :: ·)) := by
        apply Finset.disjoint_left.mpr
        intro x hx hy
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hy
        cases hq
      simp only [OneDimTreeRefines.internalPaths, BinaryTree.numLeaves]
      rw [Finset.card_insert_of_notMem hnil,
        Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (by intro a b h; exact (List.cons.inj h).2),
        Finset.card_image_of_injective _ (by intro a b h; exact (List.cons.inj h).2)]
      omega

/-- The original number of distinct physical bisected cells is at most the
number of physical leaves, without any grading or depth bound. -/
theorem OneDimForestMesh.internalCells_card_le_cells_length
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount) :
    M.internalCells.card ≤ M.cells.length := by
  classical
  rw [OneDimForestMesh.internalCells, M.cells_length_eq_sum_numLeaves]
  simp only [← Fin.sum_univ_def]
  calc
    _ ≤ ∑ root : Fin rootCount.val,
        ((OneDimTreeRefines.internalPaths (M.refinement root)).image
          (domain.oneDimForestCell rootCount root)).card := Finset.card_biUnion_le
    _ ≤ ∑ root : Fin rootCount.val,
        (OneDimTreeRefines.internalPaths (M.refinement root)).card := by
          apply Finset.sum_le_sum
          intro root _
          exact Finset.card_image_le
    _ ≤ ∑ root : Fin rootCount.val, (M.refinement root).numLeaves := by
          apply Finset.sum_le_sum
          intro root _
          have h := OneDimTreeRefines.internalPaths_card_add_one (M.refinement root)
          omega

/-- The interval immediately left of a cell at the same physical length. -/
@[expose] def SpatialInterval.sameLevelLeft (T : SpatialInterval) : SpatialInterval :=
  ⟨2 * T.left - T.right, T.left, by linarith [T.left_lt_right]⟩

/-- The interval immediately right of a cell at the same physical length. -/
@[expose] def SpatialInterval.sameLevelRight (T : SpatialInterval) : SpatialInterval :=
  ⟨T.right, 2 * T.right - T.left, by linarith [T.left_lt_right]⟩

/-- A physical cell belongs to the uniform forest at some finite generation. -/
@[expose] def SpatialInterval.IsUniformForestCell
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (T : SpatialInterval) : Prop :=
  ∃ root : Fin rootCount.val, ∃ path : List Bool,
    T = domain.oneDimForestCell rootCount root path

/-- Original bisected cells together with any existing same-level immediate
neighbors. This is the precise finite physical set added in the source argument;
it is not yet asserted to be the internal set of a completed mesh. -/
@[expose] noncomputable def OneDimForestMesh.gradedCompletionCells
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount) : Finset SpatialInterval := by
  classical
  let base := M.internalCells
  exact base ∪
    (base.image SpatialInterval.sameLevelLeft).filter
      (SpatialInterval.IsUniformForestCell domain rootCount) ∪
    (base.image SpatialInterval.sameLevelRight).filter
      (SpatialInterval.IsUniformForestCell domain rootCount)

/-- The source's same-level neighbor enlargement adds at most two cells for
each original internal physical cell, independently of refinement depth. -/
theorem OneDimForestMesh.gradedCompletionCells_card_le_three
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount) :
    M.gradedCompletionCells.card ≤ 3 * M.internalCells.card := by
  classical
  let base := M.internalCells
  let left := (base.image SpatialInterval.sameLevelLeft).filter
    (SpatialInterval.IsUniformForestCell domain rootCount)
  let right := (base.image SpatialInterval.sameLevelRight).filter
    (SpatialInterval.IsUniformForestCell domain rootCount)
  have hl : left.card ≤ base.card :=
    (Finset.card_filter_le _ _).trans (Finset.card_image_le)
  have hr : right.card ≤ base.card :=
    (Finset.card_filter_le _ _).trans (Finset.card_image_le)
  have h := Finset.card_union_le (base ∪ left) right
  have h' := Finset.card_union_le base left
  change (base ∪ left ∪ right).card ≤ 3 * base.card
  omega

/-- The finite source enlargement uses at most three times the comparison
mesh's actual physical leaf count, even when the comparison mesh is ungraded. -/
theorem OneDimForestMesh.gradedCompletionCells_card_le_three_cells
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount) :
    M.gradedCompletionCells.card ≤ 3 * M.cells.length := by
  exact (M.gradedCompletionCells_card_le_three).trans
    (Nat.mul_le_mul_left 3 M.internalCells_card_le_cells_length)

/-- Every original internal physical cell remains in the enlargement. -/
theorem OneDimForestMesh.internalCells_subset_gradedCompletionCells
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount) :
    M.internalCells ⊆ M.gradedCompletionCells := by
  classical
  intro T hT
  simp only [gradedCompletionCells, Finset.mem_union]
  exact Or.inl (Or.inl hT)

end SpaceTimeOptimality.Optimality
