module

public import SpaceTimeOptimality.Optimality.Semantics.TimeEqualMSectionRefinement

public section

namespace SpaceTimeOptimality.Optimality

/-- A single equal-section step retains every old temporal cut. -/
theorem TimePartition.cuts_subset_of_equalMSectionStep
    {tEnd : {t : ℝ // 0 < t}} (k : {k : ℕ // 2 ≤ k})
    (P Q : TimePartition tEnd) (h : P.IsEqualMSectionStep Q k) :
    Set.range P.cut ⊆ Set.range Q.cut := by
  obtain ⟨i, _, hcuts⟩ := h
  rw [hcuts]
  exact Set.subset_union_left

/-- A single equal-section step cannot decrease the slab count. -/
theorem TimePartition.slabCount_le_of_equalMSectionStep
    {tEnd : {t : ℝ // 0 < t}} (k : {k : ℕ // 2 ≤ k})
    (P Q : TimePartition tEnd) (h : P.IsEqualMSectionStep Q k) :
    P.slabCount ≤ Q.slabCount := by
  obtain ⟨i, hcount, _⟩ := h
  have hm : 2 ≤ temporalSubdivisionCount k := by
    unfold temporalSubdivisionCount
    exact le_max_left _ _
  omega

/-- Finite equal-section refinement preserves cuts and cannot shrink the partition. -/
theorem TimePartition.equalMSectionRefinement_preserves
    {tEnd : {t : ℝ // 0 < t}} (k : {k : ℕ // 2 ≤ k})
    (P Q : TimePartition tEnd) (h : P.IsEqualMSectionRefinement k Q) :
    P.slabCount ≤ Q.slabCount ∧ Set.range P.cut ⊆ Set.range Q.cut := by
  change Relation.ReflTransGen
    (fun A B : TimePartition tEnd => A.IsEqualMSectionStep B k) P Q at h
  induction h with
  | refl => exact ⟨le_refl _, Set.Subset.rfl⟩
  | tail hrel hstep ih =>
      exact ⟨le_trans ih.1
        (TimePartition.slabCount_le_of_equalMSectionStep k _ _ hstep),
        Set.Subset.trans ih.2
          (TimePartition.cuts_subset_of_equalMSectionStep k _ _ hstep)⟩

/-- A finite equal-section refinement retains every old temporal cut. -/
theorem TimePartition.cuts_subset_of_equalMSectionRefinement
    {tEnd : {t : ℝ // 0 < t}} (k : {k : ℕ // 2 ≤ k})
    (P Q : TimePartition tEnd) (h : P.IsEqualMSectionRefinement k Q) :
    Set.range P.cut ⊆ Set.range Q.cut :=
  (P.equalMSectionRefinement_preserves k Q h).2

/-- A finite equal-section refinement has at least the old number of slabs. -/
theorem TimePartition.slabCount_le_of_equalMSectionRefinement
    {tEnd : {t : ℝ // 0 < t}} (k : {k : ℕ // 2 ≤ k})
    (P Q : TimePartition tEnd) (h : P.IsEqualMSectionRefinement k Q) :
    P.slabCount ≤ Q.slabCount :=
  (P.equalMSectionRefinement_preserves k Q h).1

end SpaceTimeOptimality.Optimality
