module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimGradedCompletionMirrorInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestRefinesStructural

/-! The source's two-to-one grading conclusion for its exact finite
same-generation-neighbor enlargement. -/

public section

namespace SpaceTimeOptimality.Optimality

private theorem dyadic_length_le_twice_of_depth_le
    (base : ℝ) (hbase : 0 ≤ base) (m n : ℕ) (hdepth : n ≤ m + 1) :
    base / (2 : ℝ) ^ m ≤ 2 * (base / (2 : ℝ) ^ n) := by
  have hm : 0 < (2 : ℝ) ^ m := pow_pos (by norm_num) _
  have hn : 0 < (2 : ℝ) ^ n := pow_pos (by norm_num) _
  have hpow : (2 : ℝ) ^ n ≤ 2 * (2 : ℝ) ^ m := by
    calc
      (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (m + 1) :=
        pow_le_pow_right₀ (by norm_num) hdepth
      _ = 2 * (2 : ℝ) ^ m := by rw [pow_succ]; ring
  rw [show 2 * (base / (2 : ℝ) ^ n) =
      (2 * base) / (2 : ℝ) ^ n by ring]
  apply (div_le_div_iff₀ hm hn).2
  nlinarith only [mul_le_mul_of_nonneg_left hpow hbase]

/-- Every actual forest obtained from the exact source neighbor enlargement
is physically two-to-one graded. No grading or bounded-generation premise is
placed on the original comparison forest. -/
theorem OneDimForestMesh.gradedCompletion_isTwoToOneGraded_internal
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M N : OneDimForestMesh domain rootCount)
    (hCells : N.internalCells = M.gradedCompletionCells) :
    N.IsTwoToOneGraded := by
  intro a b hab
  obtain ⟨ha,hb,hadj⟩ := hab
  obtain ⟨r,_,hr⟩ := List.mem_flatMap.mp ha
  obtain ⟨p,_,hpa⟩ := List.mem_map.mp hr
  obtain ⟨s,_,hs⟩ := List.mem_flatMap.mp hb
  obtain ⟨q,_,hqb⟩ := List.mem_map.mp hs
  have haaddr : a = domain.oneDimForestCell rootCount r p := hpa.symm
  have hbaddr : b = domain.oneDimForestCell rootCount s q := hqb.symm
  have hdepths : q.length ≤ p.length + 1 ∧ p.length ≤ q.length + 1 := by
    rcases hadj with hright | hleft
    · exact ⟨M.gradedCompletion_right_adjacent_depth_le N hCells
        a b ha hb r s p q haaddr hbaddr hright,
        M.gradedCompletion_left_adjacent_depth_le N hCells
        b a hb ha s r q p hbaddr haaddr hright⟩
    · exact ⟨M.gradedCompletion_left_adjacent_depth_le N hCells
        a b ha hb r s p q haaddr hbaddr hleft,
        M.gradedCompletion_right_adjacent_depth_le N hCells
        b a hb ha s r q p hbaddr haaddr hleft⟩
  have haGen : a ∈ (oneDimUniformGenerationMesh domain rootCount p.length).cells := by
    rw [haaddr]
    exact domain.oneDimForestCell_mem_uniformGeneration rootCount r p
  have hbGen : b ∈ (oneDimUniformGenerationMesh domain rootCount q.length).cells := by
    rw [hbaddr]
    exact domain.oneDimForestCell_mem_uniformGeneration rootCount s q
  have haLen := oneDimUniformGenerationMesh_cell_length domain rootCount
    p.length a haGen
  have hbLen := oneDimUniformGenerationMesh_cell_length domain rootCount
    q.length b hbGen
  have hbase : 0 ≤ (domain.right - domain.left) / (rootCount.val : ℝ) := by
    apply div_nonneg (le_of_lt (sub_pos.mpr domain.left_lt_right))
    exact_mod_cast Nat.zero_le rootCount.val
  constructor
  · rw [haLen,hbLen]
    exact dyadic_length_le_twice_of_depth_le _ hbase p.length q.length hdepths.1
  · rw [hbLen,haLen]
    exact dyadic_length_le_twice_of_depth_le _ hbase q.length p.length hdepths.2

/-- The manuscript's actual graded comparison refinement exists with at
most three times as many physical leaves, from an arbitrary ungraded
midpoint competitor on the ordered uniform roots. -/
theorem OneDimForestMesh.exists_gradedCompletion_internal
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount) :
    ∃ N : OneDimForestMesh domain rootCount,
      M.StructurallyRefines N ∧ N.IsTwoToOneGraded ∧
      N.cells.length ≤ 3 * M.cells.length := by
  obtain ⟨N,hMN,hCells,hcard⟩ := M.exists_gradedCompletionForest_internal
  exact ⟨N,hMN,M.gradedCompletion_isTwoToOneGraded_internal N hCells,hcard⟩

/-- The same result stated with the installed physical closed-cell
refinement relation used for comparison meshes. -/
theorem OneDimForestMesh.exists_gradedCompletion_physical_internal
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount) :
    ∃ N : OneDimForestMesh domain rootCount,
      M.Refines N ∧ N.IsTwoToOneGraded ∧
      N.cells.length ≤ 3 * M.cells.length := by
  obtain ⟨N,hMN,hgraded,hcard⟩ := M.exists_gradedCompletion_internal
  exact ⟨N,(M.refines_iff_structurallyRefines N).2 hMN,hgraded,hcard⟩

end SpaceTimeOptimality.Optimality
