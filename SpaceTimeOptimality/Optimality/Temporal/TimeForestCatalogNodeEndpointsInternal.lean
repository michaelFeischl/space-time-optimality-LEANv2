module

public import SpaceTimeOptimality.Optimality.Temporal.RetainedTilingRefinementInternal
public import Mathlib.Order.Interval.Set.LinearOrder

/-! Every node of the actual finite equal-section time forest is a positive
physical interval inside one initial slab and the global time domain. -/

public section

open Set

namespace SpaceTimeOptimality.Optimality.TimePartition

private theorem slabEndpointPairs_positive
    {tEnd : {t : ℝ // 0 < t}} (P : TimePartition tEnd)
    (x : ℝ × ℝ) (hx : x ∈ P.slabEndpointPairs) : x.1 < x.2 := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  exact P.cut_strictMono i.castSucc_lt_succ

/-- Each actual catalog node has positive duration. A generic superset of
the catalog would not satisfy this assertion. -/
theorem IsTimeForestCatalog.node_left_lt_right_internal
    {tEnd : {t : ℝ // 0 < t}} {k : {d : ℕ // 2 ≤ d}}
    {P₀ F : TimePartition tEnd} {C : Finset (ℝ × ℝ)}
    (h : IsTimeForestCatalog k P₀ F C) (x : ℝ × ℝ) (hx : x ∈ C) :
    x.1 < x.2 := by
  induction h with
  | initial => exact slabEndpointPairs_positive P₀ x hx
  | step hprev hstep ih =>
      rcases Finset.mem_union.mp hx with hold | hnew
      · exact ih hold
      · exact slabEndpointPairs_positive _ x hnew

/-- The exact endpoints of an actual catalog node are in the whole time
domain and between the cuts of one original time slab. -/
theorem IsTimeForestCatalog.node_endpoint_bounds_internal
    {tEnd : {t : ℝ // 0 < t}} {k : {d : ℕ // 2 ≤ d}}
    {P₀ F : TimePartition tEnd} {C : Finset (ℝ × ℝ)}
    (h : IsTimeForestCatalog k P₀ F C)
    (a b : ℝ) (hx : (a,b) ∈ C) :
    0 ≤ a ∧ a < b ∧ b ≤ tEnd.val ∧
      ∃ i : Fin P₀.slabCount,
        P₀.cut i.castSucc ≤ a ∧ b ≤ P₀.cut i.succ := by
  have hab := h.node_left_lt_right_internal (a,b) hx
  obtain ⟨i,hsub⟩ := h.node_has_initial_parent (a,b) hx
  have hend := (Ioc_subset_Ioc_iff hab).mp hsub
  have hleft : 0 ≤ P₀.cut i.castSucc := by
    rw [← P₀.cut_zero]
    exact P₀.cut_strictMono.monotone (Fin.zero_le _)
  have hright : P₀.cut i.succ ≤ tEnd.val := by
    rw [← P₀.cut_last]
    exact P₀.cut_strictMono.monotone (Fin.le_last _)
  exact ⟨hleft.trans hend.2,hab,hend.1.trans hright,⟨i,hend.2,hend.1⟩⟩

end SpaceTimeOptimality.Optimality.TimePartition
