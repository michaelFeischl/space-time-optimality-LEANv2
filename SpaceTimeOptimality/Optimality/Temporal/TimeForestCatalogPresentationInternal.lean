module

public import SpaceTimeOptimality.Optimality.Temporal.TimeForestCatalog
public import SpaceTimeOptimality.Optimality.Semantics.TimeSlab

/-! An actual finite time-forest node was a slab of an actual partition.
This proof witness permits reuse of slab-based formulas on catalog nodes;
no partition is selected to define a catalog weight. -/

public section

namespace SpaceTimeOptimality.Optimality.TimePartition

/-- A catalog contains initial slabs and slabs created by its actual steps.
Thus every node has an exact endpoint presentation by a full partition. -/
theorem IsTimeForestCatalog.node_has_partition_internal
    {tEnd : {t : ℝ // 0 < t}} {k : {d : ℕ // 2 ≤ d}}
    {P₀ F : TimePartition tEnd} {C : Finset (ℝ × ℝ)}
    (h : IsTimeForestCatalog k P₀ F C) (x : ℝ × ℝ) (hx : x ∈ C) :
    ∃ Q : TimePartition tEnd, ∃ i : Fin Q.slabCount,
      (Q.cut i.castSucc, Q.cut i.succ) = x := by
  induction h with
  | initial =>
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
      exact ⟨P₀, i, hi⟩
  | step hprev hstep ih =>
      rcases Finset.mem_union.mp hx with hold | hnew
      · exact ih hold
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hnew
        exact ⟨_, i, hi⟩

/-- The same node is exactly the half-open slab of that presentation. -/
theorem IsTimeForestCatalog.node_has_slab_internal
    {tEnd : {t : ℝ // 0 < t}} {k : {d : ℕ // 2 ≤ d}}
    {P₀ F : TimePartition tEnd} {C : Finset (ℝ × ℝ)}
    (h : IsTimeForestCatalog k P₀ F C) (x : ℝ × ℝ) (hx : x ∈ C) :
    ∃ Q : TimePartition tEnd, ∃ i : Fin Q.slabCount,
      Set.Ioc x.1 x.2 = Q.slab i := by
  obtain ⟨Q, i, hi⟩ := h.node_has_partition_internal x hx
  refine ⟨Q, i, ?_⟩
  rw [← hi]
  rfl

end SpaceTimeOptimality.Optimality.TimePartition
