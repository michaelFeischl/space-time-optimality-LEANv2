module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestRefinementPhysicalConverse
public import SpaceTimeOptimality.Optimality.Spatial.OneDimPhysicalInternalNodesInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestMeshCount
public import SpaceTimeOptimality.Optimality.Spatial.OneDimGradedCompletionInternal
public import Mathlib.Algebra.BigOperators.Fin

/-! Physical injectivity of uniform-root/dyadic-path addresses and exact
internal-node counting for a finite midpoint forest. -/

public section

namespace SpaceTimeOptimality.Optimality

/-- Distinct uniform-root/path addresses cannot describe the same positive
physical interval, even when paths have different lengths. -/
theorem SpatialInterval.oneDimForestCell_root_path_injective
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    {r s : Fin rootCount.val} {p q : List Bool}
    (h : domain.oneDimForestCell rootCount r p =
      domain.oneDimForestCell rootCount s q) : r = s ∧ p = q := by
  have hsubset :
      Set.Icc (domain.oneDimForestCell rootCount r p).left
          (domain.oneDimForestCell rootCount r p).right ⊆
        Set.Icc (domain.oneDimForestCell rootCount s q).left
          (domain.oneDimForestCell rootCount s q).right := by
    rw [h]
  have hr := domain.oneDimForestCell_root_eq_of_Icc_subset rootCount r s p q hsubset
  subst s
  have hpref : ∃ t : List Bool, q = p ++ t :=
    (domain.uniformRoot rootCount r).dyadicDescendant_prefix_of_Icc_subset p q
      (by simpa only [SpatialInterval.oneDimForestCell] using
        (show Set.Icc (domain.oneDimForestCell rootCount r q).left
              (domain.oneDimForestCell rootCount r q).right ⊆
            Set.Icc (domain.oneDimForestCell rootCount r p).left
              (domain.oneDimForestCell rootCount r p).right from by rw [h]))
  have hqref : ∃ t : List Bool, p = q ++ t :=
    (domain.uniformRoot rootCount r).dyadicDescendant_prefix_of_Icc_subset q p
      (by simpa only [SpatialInterval.oneDimForestCell] using hsubset)
  obtain ⟨t, ht⟩ := hpref
  obtain ⟨u, hu⟩ := hqref
  have hzero : t.length = 0 := by
    have hlen₁ := congrArg List.length ht
    have hlen₂ := congrArg List.length hu
    simp only [List.length_append] at hlen₁ hlen₂
    omega
  have ht0 : t = [] := List.length_eq_zero_iff.mp hzero
  exact ⟨rfl, by simpa [ht0] using ht.symm⟩

/-- Exact physical internal-cell count: the root/path image loses no nodes
within a root or across distinct uniform roots. -/
theorem OneDimForestMesh.internalCells_card_eq_sum_internalPaths
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount) :
    M.internalCells.card =
      ∑ root : Fin rootCount.val,
        (OneDimTreeRefines.internalPaths (M.refinement root)).card := by
  classical
  let F : Fin rootCount.val → Finset SpatialInterval := fun root =>
    (OneDimTreeRefines.internalPaths (M.refinement root)).image
      (domain.oneDimForestCell rootCount root)
  have hdisj :
      (↑(Finset.univ : Finset (Fin rootCount.val)) : Set (Fin rootCount.val)).PairwiseDisjoint F := by
    intro r _ s _ hrs
    apply Finset.disjoint_left.mpr
    intro T hTr hTs
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hTr
    obtain ⟨q, _, heq⟩ := Finset.mem_image.mp hTs
    exact hrs (domain.oneDimForestCell_root_path_injective rootCount heq.symm).1
  calc
    M.internalCells.card = ((Finset.univ : Finset (Fin rootCount.val)).biUnion F).card := rfl
    _ = ∑ root : Fin rootCount.val, (F root).card := Finset.card_biUnion hdisj
    _ = ∑ root : Fin rootCount.val,
          (OneDimTreeRefines.internalPaths (M.refinement root)).card := by
        apply Finset.sum_congr rfl
        intro root _
        apply Finset.card_image_of_injective
        intro p q hpq
        exact (domain.oneDimForestCell_root_path_injective rootCount hpq).2

/-- Exact forest Euler count in physical cells: one unsplit root contributes
one leaf, and every physical bisected interval contributes one more. -/
theorem OneDimForestMesh.internalCells_card_add_roots_eq_cells_length
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount) :
    M.internalCells.card + rootCount.val = M.cells.length := by
  rw [M.internalCells_card_eq_sum_internalPaths, M.cells_length_eq_sum_numLeaves]
  simp only [← Fin.sum_univ_def]
  calc
    (∑ root : Fin rootCount.val,
        (OneDimTreeRefines.internalPaths (M.refinement root)).card) + rootCount.val =
      ∑ root : Fin rootCount.val,
        ((OneDimTreeRefines.internalPaths (M.refinement root)).card + 1) := by
          rw [Finset.sum_add_distrib]
          simp
    _ = ∑ root : Fin rootCount.val, (M.refinement root).numLeaves := by
          apply Finset.sum_congr rfl
          intro root _
          exact OneDimTreeRefines.internalPaths_card_add_one (M.refinement root)

/-- Once the source's enlarged internal-cell set is realized by a finite
forest, its leaf budget follows exactly, with no grading assumption on M. -/
theorem OneDimForestMesh.gradedCompletion_leaf_bound_of_internalCells_eq
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M N : OneDimForestMesh domain rootCount)
    (hN : N.internalCells = M.gradedCompletionCells) :
    N.cells.length ≤ 3 * M.cells.length := by
  have hcountN := N.internalCells_card_add_roots_eq_cells_length
  have hcountM := M.internalCells_card_add_roots_eq_cells_length
  have hbound := M.gradedCompletionCells_card_le_three
  rw [hN] at hcountN
  omega

end SpaceTimeOptimality.Optimality
