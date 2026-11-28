module

public import SpaceTimeOptimality.Optimality.Temporal.EqualSectionFromCutSetInternal
public import SpaceTimeOptimality.Optimality.Temporal.EqualMSectionSlabClassificationCompleteInternal
public import SpaceTimeOptimality.Optimality.Semantics.TimeEqualMSectionRefinement
public import SpaceTimeOptimality.Optimality.Temporal.TimePartitionCover

/-! Simultaneous subdivision of a finite set of original physical time slabs
is realized by actual single-slab equal sections with all other slabs retained. -/

public section

open Set

namespace SpaceTimeOptimality.Optimality.TimePartition

variable {tEnd : {t : ℝ // 0 < t}}

private theorem equalChildSlab_eq_of_slab_eq (P Q : TimePartition tEnd)
    {i : Fin P.slabCount} {q : Fin Q.slabCount} (h : Q.slab q = P.slab i)
    (k : {d : ℕ // 2 ≤ d}) (j : Fin (temporalSubdivisionCount k)) :
    Q.equalChildSlab q k j = P.equalChildSlab i k j := by
  have he := (Ioc_eq_Ioc_iff (Or.inl (Q.cut_strictMono q.castSucc_lt_succ))).mp h
  simp only [TimePartition.equalChildSlab, TimePartition.equalChildCut, TimePartition.slabLength, he.1, he.2]

/-- For any selected set of old time slabs there is a reachable time mesh
containing every one of their equal children and each unselected slab intact. -/
theorem exists_markedEqualSections_internal (P : TimePartition tEnd)
    (k : {d : ℕ // 2 ≤ d}) (M : Finset (Fin P.slabCount)) :
    ∃ Q : TimePartition tEnd, P.IsEqualMSectionRefinement k Q ∧
      (∀ i ∈ M, ∀ j : Fin (temporalSubdivisionCount k),
        ∃ q : Fin Q.slabCount, Q.slab q = P.equalChildSlab i k j) ∧
      ∀ i ∉ M, ∃ q : Fin Q.slabCount, Q.slab q = P.slab i := by
  classical
  induction M using Finset.induction_on with
  | empty =>
      exact ⟨P, Relation.ReflTransGen.refl, by simp, fun i _ => ⟨i,rfl⟩⟩
  | insert i S hi ih =>
      obtain ⟨Q,href,hchildren,hrest⟩ := ih
      obtain ⟨q,hq⟩ := hrest i hi
      obtain ⟨U,hstep,hrange⟩ := Q.exists_equalMSectionStep_at_internal q k
      refine ⟨U,Relation.ReflTransGen.tail href hstep,?_,?_⟩
      · intro s hs j
        rcases Finset.mem_insert.mp hs with rfl | hs
        · obtain ⟨u,_,_,hu⟩ := Q.exists_actualEqualChildSlab_fixed U k q hrange j
          exact ⟨u,hu.trans (equalChildSlab_eq_of_slab_eq P Q hq k j)⟩
        · obtain ⟨v,hv⟩ := hchildren s hs j
          have hvne : v ≠ q := by
            rintro rfl
            obtain ⟨x,hx⟩ := Q.slab_nonempty v
            have hsi : s ≠ i := fun h => hi (h ▸ hs)
            exact (P.slabs_disjoint s i hsi).le_bot
              ⟨P.equalChildSlab_subset_parent k s j (hv ▸ hx), hq ▸ hx⟩
          obtain ⟨u,hu⟩ := Q.exists_actualUnchangedSlab U k q v hvne hrange
          exact ⟨u,hu.trans hv⟩
      · intro s hs
        have hsi : s ≠ i := fun h => hs (Finset.mem_insert.mpr (Or.inl h))
        obtain ⟨v,hv⟩ := hrest s (fun h => hs (Finset.mem_insert_of_mem h))
        have hvne : v ≠ q := fun h => hsi (P.slab_injective (hv.symm.trans (h ▸ hq)))
        obtain ⟨u,hu⟩ := Q.exists_actualUnchangedSlab U k q v hvne hrange
        exact ⟨u,hu.trans hv⟩

end SpaceTimeOptimality.Optimality.TimePartition
