module

public import SpaceTimeOptimality.Optimality.Temporal.RetainedTilingRefinementInternal

/-! The last-split pruning dichotomy for a full tiling selected from an
actual finite equal-section forest. -/

public section

namespace SpaceTimeOptimality.Optimality.TimePartition

/-- An older catalog node that fits inside one current leaf is exactly that
leaf. Older forest nodes cannot fill a proper part of the parent about to be
split. -/
theorem IsTimeForestCatalog.old_node_inside_current_leaf_eq
    {tEnd : {t : ℝ // 0 < t}} {k : {d : ℕ // 2 ≤ d}}
    {P₀ P : TimePartition tEnd} {C : Finset (ℝ × ℝ)}
    (h : IsTimeForestCatalog k P₀ P C) (Q : TimePartition tEnd)
    (q : Fin Q.slabCount) (r : Fin P.slabCount)
    (hq : (Q.cut q.castSucc, Q.cut q.succ) ∈ C)
    (hinside : Q.slab q ⊆ P.slab r) : Q.slab q = P.slab r := by
  rcases h.final_leaf_compatible _ hq r with hsub | hdisj
  · exact Set.Subset.antisymm hinside hsub
  · exfalso
    obtain ⟨x, hx⟩ := Q.slab_nonempty q
    exact hdisj.le_bot ⟨hinside hx, hx⟩

/-- In the final forest-construction step, a selected interval lying inside
the split parent is either that whole parent (an old node) or exactly one of
the newly created equal children. This is the local dichotomy needed before
collapsing a complete sibling block. -/
theorem IsTimeForestCatalog.selected_inside_last_split_parent
    {tEnd : {t : ℝ // 0 < t}} {k : {d : ℕ // 2 ≤ d}}
    {P₀ P F : TimePartition tEnd} {C : Finset (ℝ × ℝ)}
    (hprev : IsTimeForestCatalog k P₀ P C)
    (hstep : P.IsEqualMSectionStep F k) (Q : TimePartition tEnd) :
    ∃ split : Fin P.slabCount,
      ∀ q : Fin Q.slabCount,
        (Q.cut q.castSucc, Q.cut q.succ) ∈ C ∪ F.slabEndpointPairs →
        Q.slab q ⊆ P.slab split →
        Q.slab q = P.slab split ∨
          ∃ j : Fin (temporalSubdivisionCount k),
            Q.slab q = P.equalChildSlab split k j := by
  classical
  obtain ⟨split, _, hclass⟩ := P.classify_actualEqualMSectionSlab F k hstep
  refine ⟨split, ?_⟩
  intro q hq hinside
  rcases Finset.mem_union.mp hq with hold | hnew
  · exact Or.inl (hprev.old_node_inside_current_leaf_eq Q q split hold hinside)
  · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hnew
    have hleft : F.cut j.castSucc = Q.cut q.castSucc := congrArg Prod.fst hj
    have hright : F.cut j.succ = Q.cut q.succ := congrArg Prod.snd hj
    have heq : Q.slab q = F.slab j := by
      change Set.Ioc (Q.cut q.castSucc) (Q.cut q.succ) =
        Set.Ioc (F.cut j.castSucc) (F.cut j.succ)
      rw [hleft, hright]
    rcases hclass j with ⟨child, hchild⟩ | ⟨r, hrne, hunchanged⟩
    · exact Or.inr ⟨child, heq.trans hchild⟩
    · exfalso
      obtain ⟨x, hx⟩ := Q.slab_nonempty q
      have hxr : x ∈ P.slab r := (heq.trans hunchanged) ▸ hx
      exact (P.slabs_disjoint r split hrne).le_bot ⟨hxr, hinside hx⟩

end SpaceTimeOptimality.Optimality.TimePartition
