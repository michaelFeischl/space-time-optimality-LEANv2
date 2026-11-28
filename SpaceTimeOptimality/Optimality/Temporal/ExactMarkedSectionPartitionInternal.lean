module

public import SpaceTimeOptimality.Optimality.Temporal.MarkedEqualSectionGradingInternal
public import SpaceTimeOptimality.Optimality.Temporal.IsMarkedSectionPartition

/-! Physical uniqueness of the time partition prescribed by an arbitrary
set of simultaneous equal subdivisions. -/

public section

open Set

namespace SpaceTimeOptimality.Optimality.TimePartition

variable {tEnd : {t : ℝ // 0 < t}}

/-- The partition contains precisely the requested old-slab subdivisions.
The prescribed cells cover the full time domain, forcing the converse. -/
@[expose] def IsMarkedSectionPartitionInternal (P : TimePartition tEnd)
    (k : {d : ℕ // 2 ≤ d}) (S : Finset (Fin P.slabCount)) (T : TimePartition tEnd) : Prop :=
  P.IsMarkedSectionPartition k S T

private theorem marked_partition_slab_in_other (P : TimePartition tEnd)
    (k : {d : ℕ // 2 ≤ d}) (S : Finset (Fin P.slabCount)) (T U : TimePartition tEnd)
    (hT : P.IsMarkedSectionPartitionInternal k S T) (hU : P.IsMarkedSectionPartitionInternal k S U)
    (q : Fin T.slabCount) : ∃ v, U.slab v = T.slab q := by
  obtain ⟨x,hx⟩ := T.slab_nonempty q
  have hxall : x ∈ ⋃ i, P.slab i := by
    rw [P.iUnion_slab_eq_Ioc, ← T.iUnion_slab_eq_Ioc]
    exact mem_iUnion.mpr ⟨q,hx⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp hxall
  have htransfer {I : Set ℝ} (hxI : x ∈ I) (ht : ∃ r, T.slab r = I) (hu : ∃ s, U.slab s = I) :
      ∃ v, U.slab v = T.slab q := by
    obtain ⟨r,hr⟩ := ht
    obtain ⟨v,hv⟩ := hu
    have he : r = q := by
      by_contra hne
      exact (T.slabs_disjoint r q hne).le_bot ⟨hr.symm ▸ hxI, hx⟩
    exact ⟨v, hv.trans (he ▸ hr).symm⟩
  by_cases hm : i ∈ S
  · obtain ⟨j,hj⟩ := P.mem_equalChildSlab_of_mem_parent i k hi
    exact htransfer hj (hT.1 i hm j) (hU.1 i hm j)
  · exact htransfer hi (hT.2 i hm) (hU.2 i hm)

private theorem cut_subset_of_slab_in_other (T U : TimePartition tEnd)
    (h : ∀ q, ∃ v, U.slab v = T.slab q) : range T.cut ⊆ range U.cut := by
  rintro _ ⟨j,rfl⟩
  induction j using Fin.cases with
  | zero => exact ⟨0,U.cut_zero.trans T.cut_zero.symm⟩
  | succ i =>
    obtain ⟨v,hv⟩ := h i
    exact ⟨v.succ, ((Ioc_eq_Ioc_iff (Or.inl (U.cut_strictMono v.castSucc_lt_succ))).mp hv).2⟩

/-- The final partition of an arbitrary simultaneous marking is independent
of the order in which the original marked intervals were divided. -/
theorem existsUnique_markedSectionPartition_internal (P : TimePartition tEnd)
    (k : {d : ℕ // 2 ≤ d}) (S : Finset (Fin P.slabCount)) :
    ∃! T, P.IsMarkedSectionPartitionInternal k S T := by
  obtain ⟨T,_,hc,hr⟩ := P.exists_markedEqualSections_internal k S
  have hT : P.IsMarkedSectionPartitionInternal k S T := ⟨hc,hr⟩
  refine ⟨T,hT,?_⟩
  intro U hU
  have he : range U.cut = range T.cut := Set.Subset.antisymm
    (cut_subset_of_slab_in_other U T (marked_partition_slab_in_other P k S U T hU hT))
    (cut_subset_of_slab_in_other T U (marked_partition_slab_in_other P k S T U hT hU))
  apply cutFinset_injective_internal
  ext x
  simpa only [List.mem_toFinset,List.mem_ofFn,Set.mem_range] using Set.ext_iff.mp he x

end SpaceTimeOptimality.Optimality.TimePartition
