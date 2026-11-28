module

public import SpaceTimeOptimality.Optimality.Temporal.TimePartitionSlabs
public import Mathlib.Order.Interval.Set.Union

public section

namespace SpaceTimeOptimality.Optimality

/-- The half-open slabs cover exactly `(0, tEnd]`. -/
theorem TimePartition.iUnion_slab_eq_Ioc
    {tEnd : {t : ℝ // 0 < t}} (P : TimePartition tEnd) :
    (⋃ i : Fin P.slabCount, P.slab i) = Set.Ioc 0 tEnd.val := by
  let a : ℕ → ℝ := fun j =>
    if h : j ≤ P.slabCount then
      P.cut ⟨j, Nat.lt_succ_of_le h⟩
    else tEnd.val
  have ha0 : a 0 = 0 := by
    change P.cut ⟨0, Nat.zero_lt_succ _⟩ = 0
    exact P.cut_zero
  have haLast : a P.slabCount = tEnd.val := by
    simp [a, P.cut_last]
  ext x
  constructor
  · intro hx
    rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
    change P.cut i.castSucc < x ∧ x ≤ P.cut i.succ at hi
    have hleft : 0 ≤ P.cut i.castSucc := by
      rw [← P.cut_zero]
      apply P.cut_strictMono.monotone
      change 0 ≤ i.val
      exact Nat.zero_le _
    have hright : P.cut i.succ ≤ tEnd.val := by
      rw [← P.cut_last]
      apply P.cut_strictMono.monotone
      change i.val + 1 ≤ P.slabCount
      exact Nat.succ_le_iff.mpr i.isLt
    exact ⟨lt_of_le_of_lt hleft hi.1, le_trans hi.2 hright⟩
  · intro hx
    have hx' : x ∈ Set.Ioc (a 0) (a P.slabCount) := by
      simpa [ha0, haLast] using hx
    have hfinite := Ioc_subset_biUnion_Ioc P.slabCount a hx'
    rcases Set.mem_iUnion.mp hfinite with ⟨j, hj⟩
    rcases Set.mem_iUnion.mp hj with ⟨hjrange, hjinterval⟩
    have hjlt : j < P.slabCount := Finset.mem_range.mp hjrange
    let i : Fin P.slabCount := ⟨j, hjlt⟩
    apply Set.mem_iUnion.mpr
    refine ⟨i, ?_⟩
    change x ∈ Set.Ioc (P.cut i.castSucc) (P.cut i.succ)
    have hjle : j ≤ P.slabCount := Nat.le_of_lt hjlt
    have hnextle : j + 1 ≤ P.slabCount := Nat.succ_le_iff.mpr hjlt
    simpa [a, i, hjle, hnextle] using hjinterval

end SpaceTimeOptimality.Optimality
