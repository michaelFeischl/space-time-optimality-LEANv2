module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBNestedRealizationInternal

/-! Every requested time mark is absent from an actual nested realization.
Thus its old temporal indicator receives the proper-descendant factor. -/

public section

open Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality

theorem TimePartition.equalChild_excludes_parent_internal {T : {t : ℝ // 0 < t}}
    (P Q : TimePartition T) (k : {d : ℕ // 2 ≤ d}) (i : Fin P.slabCount)
    (b : Fin (temporalSubdivisionCount k)) (q : Fin Q.slabCount)
    (child : Q.slab q = P.equalChildSlab i k b) :
    ∀ t, Q.slab t ≠ P.slab i := by
  intro t retained
  have sub : Q.slab q ⊆ P.slab i := child ▸ P.equalChildSlab_subset_parent k i b
  have same : q = t := by
    by_contra ne
    obtain ⟨s, hs⟩ := Q.slab_nonempty q
    exact (Q.slabs_disjoint q t ne).le_bot ⟨hs, retained.symm ▸ sub hs⟩
  have eq : P.slab i = P.equalChildSlab i k b := retained.symm.trans (same ▸ child)
  have ends := (Ioc_eq_Ioc_iff (Or.inl (P.cut_strictMono i.castSucc_lt_succ))).mp eq
  have length : P.slabLength i = P.slabLength i / (temporalSubdivisionCount k : ℝ) := by
    conv_lhs => unfold TimePartition.slabLength; rw [ends.1, ends.2]
    exact P.equalChildCut_succ_sub i k b
  have multiple : (1 : ℝ) < temporalSubdivisionCount k := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) (le_max_left 2 (6-k.val)))
  exact (div_lt_self (P.slabLength_pos i) multiple).ne' length

theorem PlaneNVBSpaceTimeMeshV2.markedTemporal_absent_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    {T : {t : ℝ // 0 < t}} (P Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (k : {d : ℕ // 2 ≤ d}) (Cg : {c : ℝ // 1 ≤ c}) (S : Finset P.BulkTagInternal)
    (children : ∀ i ∈ P.time.closedTimeMarksInternal k Cg (Finset.univ.filter (fun i => Sum.inl i ∈ S)),
      ∀ b : Fin (temporalSubdivisionCount k), ∃ q, Q.time.slab q = P.time.equalChildSlab i k b)
    (i : Fin P.time.slabCount) (marked : Sum.inl i ∈ S) :
    ∀ q, Q.time.slab q ≠ P.time.slab i := by
  have closed := (P.time.closedTimeMarksInternal_spec k Cg (Finset.univ.filter (fun i => Sum.inl i ∈ S))).1
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, marked⟩)
  let b : Fin (temporalSubdivisionCount k) := ⟨0, temporalSubdivisionCount_pos k⟩
  obtain ⟨q, child⟩ := children i closed b
  exact P.time.equalChild_excludes_parent_internal Q.time k i b q child

/-- Additional grading subdivisions can only improve the old temporal mass
coefficient obtained by counting the originally requested marks. -/
theorem TimePartition.temporalMarked_weights_internal {T : {t : ℝ // 0 < t}}
    (P Q : TimePartition T) (k : {d : ℕ // 2 ≤ d}) (marked : Finset (Fin P.slabCount))
    (absent : ∀ i ∈ marked, ∀ q, Q.slab q ≠ P.slab i)
    (weight : Fin P.slabCount → NNReal) :
    (∑ i, (if ∃ q, Q.slab q = P.slab i then (1 : ℝ)
      else 1/(temporalSubdivisionCount k : ℝ)^2) * (weight i).val) ≤
      ∑ i, (if i ∈ marked then 1/(temporalSubdivisionCount k : ℝ)^2 else 1) * (weight i).val := by
  classical
  have multiple : (1 : ℝ) ≤ temporalSubdivisionCount k := by
    exact_mod_cast (show 1 ≤ temporalSubdivisionCount k from temporalSubdivisionCount_pos k)
  have square : (1 : ℝ) ≤ (temporalSubdivisionCount k : ℝ)^2 := by nlinarith
  have contraction : 1/(temporalSubdivisionCount k : ℝ)^2 ≤ 1 :=
    (div_le_one (lt_of_lt_of_le zero_lt_one square)).mpr square
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_right _ (weight i).property
  split_ifs with retained member member
  · obtain ⟨q, eq⟩ := retained
    exact (absent i member q eq).elim
  · exact le_rfl
  · exact le_rfl
  · exact contraction

end SpaceTimeOptimality.Optimality
