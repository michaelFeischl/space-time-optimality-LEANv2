module

public import SpaceTimeOptimality.Optimality.Temporal.TimePartitionCommonCoarseningProperChildInternal
public import SpaceTimeOptimality.Optimality.Temporal.TimeForestCatalogInternal
import Mathlib.Tactic

open Set

public section

namespace SpaceTimeOptimality.Optimality.TimePartition

/-- During the actual F split history, an independently reachable Q node has
either already entered F's catalog or is contained in one current F leaf. -/
theorem IsTimeForestCatalog.reachable_node_in_catalog_or_leaf_internal
    {tEnd : {t : ℝ // 0 < t}} {k : {d : ℕ // 2 ≤ d}}
    {P₀ F : TimePartition tEnd} {C : Finset (ℝ × ℝ)}
    (h : IsTimeForestCatalog k P₀ F C)
    (Q : TimePartition tEnd) (hQ : P₀.IsEqualMSectionRefinement k Q) :
    ∀ q : Fin Q.slabCount,
      (Q.cut q.castSucc,Q.cut q.succ) ∈ C ∨
        ∃ f : Fin F.slabCount, Q.slab q ⊆ F.slab f := by
  classical
  induction h with
  | initial =>
      intro q
      obtain ⟨i,_,_,hp,_,_⟩ := reachable_slab_madic_address_internal k P₀ Q hQ q
      exact Or.inr ⟨i,hp⟩
  | @step P F C hprev hstep ih =>
      intro q
      rcases ih q with hmem | ⟨s,hsub⟩
      · exact Or.inl (Finset.mem_union_left _ hmem)
      · obtain ⟨split,hRange,_⟩ := P.classify_actualEqualMSectionSlab F k hstep
        by_cases hs : s = split
        · subst s
          by_cases hEq : Q.slab q = P.slab split
          · left
            have he := (Set.Ioc_eq_Ioc_iff
              (Or.inl (Q.cut_strictMono q.castSucc_lt_succ))).mp hEq
            apply Finset.mem_union_left
            exact hprev.roots_leaves_subset.2
              (Finset.mem_image.mpr ⟨split,Finset.mem_univ _,Prod.ext he.1.symm he.2.symm⟩)
          · have hPReach : P₀.IsEqualMSectionRefinement k P :=
              hprev.selected_tiling_isEqualMSectionRefinement_internal P
                (fun s => hprev.roots_leaves_subset.2
                  (Finset.mem_image.mpr ⟨s,Finset.mem_univ _,rfl⟩))
            obtain ⟨j,hchild⟩ := proper_madic_descendant_inside_child_internal
              k P₀ Q P hQ hPReach q split hsub hEq
            obtain ⟨f,_,_,hf⟩ := P.exists_actualEqualChildSlab_fixed F k split hRange j
            exact Or.inr ⟨f, by rw [hf]; exact hchild⟩
        · obtain ⟨f,hf⟩ := P.exists_actualUnchangedSlab F k split s hs hRange
          exact Or.inr ⟨f, by rw [hf]; exact hsub⟩

end SpaceTimeOptimality.Optimality.TimePartition
