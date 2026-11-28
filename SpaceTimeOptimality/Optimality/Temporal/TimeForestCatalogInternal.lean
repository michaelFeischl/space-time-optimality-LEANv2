module

public import SpaceTimeOptimality.Optimality.Temporal.TimeSlabEndpointPairs
public import SpaceTimeOptimality.Optimality.Temporal.TimeForestCatalog

public import SpaceTimeOptimality.Optimality.Temporal.RetainedTilingsInternal
public import SpaceTimeOptimality.Optimality.Semantics.TimeEqualMSectionRefinement
import SpaceTimeOptimality.Optimality.Temporal.EqualMSectionSlabClassificationCompleteInternal
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Set.LinearOrder

/-! All candidate time intervals of the finite equal-section forest, before
the spatial cap determines which intervals can be retained. -/

public section

namespace SpaceTimeOptimality.Optimality.TimePartition



/-- Every finite equal-section refinement carries its literal forest catalog. -/
theorem exists_timeForestCatalog_of_refinement {tEnd : {t : ℝ // 0 < t}}
    {k : {d : ℕ // 2 ≤ d}} {P Q : TimePartition tEnd}
    (h : P.IsEqualMSectionRefinement k Q) : ∃ C, IsTimeForestCatalog k P Q C := by
  induction h with
  | refl => exact ⟨_, .initial⟩
  | tail _ hstep ih =>
    obtain ⟨C, hC⟩ := ih
    exact ⟨_, hC.step hstep⟩

/-- All the roots and all the current leaves are candidate intervals. -/
theorem IsTimeForestCatalog.roots_leaves_subset {tEnd : {t : ℝ // 0 < t}}
    {k : {d : ℕ // 2 ≤ d}} {P Q : TimePartition tEnd} {C : Finset (ℝ × ℝ)}
    (h : IsTimeForestCatalog k P Q C) :
    P.slabEndpointPairs ⊆ C ∧ Q.slabEndpointPairs ⊆ C := by
  induction h with
  | initial => exact ⟨fun _ hx => hx, fun _ hx => hx⟩
  | step _ _ ih => exact ⟨ih.1.trans Finset.subset_union_left, Finset.subset_union_right⟩

/-- No more than two candidate tree nodes per final leaf. The stronger
bound keeps the exact subtraction of one node per initial root. -/
theorem IsTimeForestCatalog.card_add_initial_le {tEnd : {t : ℝ // 0 < t}}
    {k : {d : ℕ // 2 ≤ d}} {P₀ F : TimePartition tEnd} {C : Finset (ℝ × ℝ)}
    (h : IsTimeForestCatalog k P₀ F C) : C.card + P₀.slabCount ≤ 2 * F.slabCount := by
  classical
  induction h with
  | initial =>
    have hcard : P₀.slabEndpointPairs.card ≤ P₀.slabCount := by
      simpa [slabEndpointPairs] using
        (Finset.card_image_le (s := Finset.univ) (f := fun i : Fin P₀.slabCount =>
          (P₀.cut i.castSucc, P₀.cut i.succ)))
    omega
  | @step P Q C hprev hstep ih =>
    obtain ⟨split, _, hclass⟩ := P.classify_actualEqualMSectionSlab Q k hstep
    let children := Finset.univ.image fun j : Fin (temporalSubdivisionCount k) =>
      (P.equalChildCut split k j.castSucc, P.equalChildCut split k j.succ)
    have hsub : C ∪ Q.slabEndpointPairs ⊆ C ∪ children := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.mem_union_left _ hx
      · obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hx
        have hpos := Q.cut_strictMono q.castSucc_lt_succ
        rcases hclass q with ⟨j, hj⟩ | ⟨r, _, hr⟩
        · have he := (Set.Ioc_eq_Ioc_iff (Or.inl hpos)).mp hj
          exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨j, Finset.mem_univ _, Prod.ext he.1.symm he.2.symm⟩)
        · have he := (Set.Ioc_eq_Ioc_iff (Or.inl hpos)).mp hr
          exact Finset.mem_union_left _ (hprev.roots_leaves_subset.2
            (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, Prod.ext he.1.symm he.2.symm⟩))
    have hc : children.card ≤ temporalSubdivisionCount k := by
      simpa [children] using
        (Finset.card_image_le (s := Finset.univ) (f := fun j : Fin (temporalSubdivisionCount k) =>
          (P.equalChildCut split k j.castSucc, P.equalChildCut split k j.succ)))
    have hbound := (Finset.card_le_card hsub).trans (Finset.card_union_le C children)
    obtain ⟨_, hn, _⟩ := hstep
    have hm : 2 ≤ temporalSubdivisionCount k := le_max_left _ _
    omega

/-- Once every leaf survives the spatial cap the fine partition itself is a
feasible path in the retained catalog. -/
theorem mem_retainedTilings_of_leaves {tEnd : {t : ℝ // 0 < t}} (F : TimePartition tEnd)
    (retained : Finset (ℝ × ℝ)) (Cgrad : {c : ℝ // 1 ≤ c})
    (hg : F.IsForwardGraded Cgrad) (hleaves : F.slabEndpointPairs ⊆ retained) :
    F ∈ retainedTilings retained Cgrad :=
  ⟨hg, fun i => hleaves (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)⟩

end SpaceTimeOptimality.Optimality.TimePartition
