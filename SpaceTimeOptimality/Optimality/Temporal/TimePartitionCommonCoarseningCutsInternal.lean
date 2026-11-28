module

public import SpaceTimeOptimality.Optimality.Temporal.PartitionFromCutSetInternal

/-! The physical common-cut partition of two time partitions. This construction
does not assume a relation between their refinement histories. -/

public section

namespace SpaceTimeOptimality.Optimality.TimePartition

/-- The two endpoint cuts occur in the physical cut set of every partition. -/
theorem endpoints_mem_cutFinset_internal {tEnd : {t : ℝ // 0 < t}}
    (P : TimePartition tEnd) :
    0 ∈ (List.ofFn P.cut).toFinset ∧
      tEnd.val ∈ (List.ofFn P.cut).toFinset := by
  constructor
  · apply List.mem_toFinset.mpr
    apply List.mem_ofFn.mpr
    exact ⟨0, P.cut_zero⟩
  · apply List.mem_toFinset.mpr
    apply List.mem_ofFn.mpr
    exact ⟨Fin.last P.slabCount, P.cut_last⟩

/-- Each physical cut of a positive time partition lies in its time horizon. -/
theorem cutFinset_mem_Icc_internal {tEnd : {t : ℝ // 0 < t}}
    (P : TimePartition tEnd) (t : ℝ)
    (ht : t ∈ (List.ofFn P.cut).toFinset) : t ∈ Set.Icc 0 tEnd.val := by
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp ht)
  subst t
  constructor
  · calc
      0 = P.cut 0 := P.cut_zero.symm
      _ ≤ P.cut i := P.cut_strictMono.monotone (Fin.zero_le i)
  · calc
      P.cut i ≤ P.cut (Fin.last P.slabCount) :=
        P.cut_strictMono.monotone (Fin.le_last i)
      _ = tEnd.val := P.cut_last

/-- The largest physical cut set shared by two partitions constructs a unique
positive time partition, including when their refinement histories differ. -/
theorem existsUnique_commonCutPartition_internal
    {tEnd : {t : ℝ // 0 < t}} (Q F : TimePartition tEnd) :
    ∃! C : TimePartition tEnd,
      (List.ofFn C.cut).toFinset =
        (List.ofFn Q.cut).toFinset ∩ (List.ofFn F.cut).toFinset := by
  classical
  apply existsUnique_of_cutFinset_internal tEnd
  · exact Finset.mem_inter.mpr ⟨(endpoints_mem_cutFinset_internal Q).1,
        (endpoints_mem_cutFinset_internal F).1⟩
  · exact Finset.mem_inter.mpr ⟨(endpoints_mem_cutFinset_internal Q).2,
        (endpoints_mem_cutFinset_internal F).2⟩
  · intro t ht
    exact cutFinset_mem_Icc_internal Q t (Finset.mem_inter.mp ht).1

/-- The common-cut partition has exactly the physical cuts shared by both
inputs. This is the cut-set part of the temporal meet. -/
noncomputable def commonCutPartitionInternal
    {tEnd : {t : ℝ // 0 < t}} (Q F : TimePartition tEnd) :
    TimePartition tEnd :=
  Classical.choose (existsUnique_commonCutPartition_internal Q F)

theorem commonCutPartitionInternal_cuts
    {tEnd : {t : ℝ // 0 < t}} (Q F : TimePartition tEnd) :
    (List.ofFn (commonCutPartitionInternal Q F).cut).toFinset =
      (List.ofFn Q.cut).toFinset ∩ (List.ofFn F.cut).toFinset :=
  (Classical.choose_spec (existsUnique_commonCutPartition_internal Q F)).1

theorem commonCutPartitionInternal_cuts_subset_left
    {tEnd : {t : ℝ // 0 < t}} (Q F : TimePartition tEnd) :
    (List.ofFn (commonCutPartitionInternal Q F).cut).toFinset ⊆
      (List.ofFn Q.cut).toFinset := by
  rw [commonCutPartitionInternal_cuts]
  exact Finset.inter_subset_left

theorem commonCutPartitionInternal_cuts_subset_right
    {tEnd : {t : ℝ // 0 < t}} (Q F : TimePartition tEnd) :
    (List.ofFn (commonCutPartitionInternal Q F).cut).toFinset ⊆
      (List.ofFn F.cut).toFinset := by
  rw [commonCutPartitionInternal_cuts]
  exact Finset.inter_subset_right

/-- Any other common physical coarsening has a subset of the common-cut
partition's cuts. Thus this is the largest common coarsening in cut-set order. -/
theorem commonCutPartitionInternal_greatest_cuts
    {tEnd : {t : ℝ // 0 < t}} (Q F C : TimePartition tEnd)
    (hQ : (List.ofFn C.cut).toFinset ⊆ (List.ofFn Q.cut).toFinset)
    (hF : (List.ofFn C.cut).toFinset ⊆ (List.ofFn F.cut).toFinset) :
    (List.ofFn C.cut).toFinset ⊆
      (List.ofFn (commonCutPartitionInternal Q F).cut).toFinset := by
  rw [commonCutPartitionInternal_cuts]
  exact Finset.subset_inter hQ hF

end SpaceTimeOptimality.Optimality.TimePartition
