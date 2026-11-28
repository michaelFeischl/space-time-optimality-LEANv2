module

public import SpaceTimeOptimality.Optimality.Analytic.HeatSpectralMaximalRunInternal

/-! The maximal short runs form a partition of the short slabs. This makes
one correction per run well defined without choosing it separately at every
slab. The source uses this partition in the final sum of run corrections. -/

public section

namespace SpaceTimeOptimality.Optimality

/-- Simultaneous maximal-run bounds cover all short indices. Two bounds agree
exactly when the other index lies in that run; distinct runs are disjoint and
ordered. Neither a prepared partition nor overlap consistency is assumed. -/
theorem heatSpectralShortRuns_partition_internal
    {n : ℕ} (short : Fin n → Prop) :
    ∃ bounds : {i : Fin n // short i} → ℕ × ℕ,
      (∀ i, (bounds i).1 ≤ i.val.val ∧ i.val.val < (bounds i).2 ∧
        (bounds i).2 ≤ n ∧
        (∀ j : Fin n, (bounds i).1 ≤ j.val → j.val < (bounds i).2 → short j) ∧
        (∀ j : Fin n, j.val + 1 = (bounds i).1 → ¬ short j) ∧
        (∀ j : Fin n, j.val = (bounds i).2 → ¬ short j)) ∧
      (∀ i j, bounds i = bounds j ↔
        (bounds i).1 ≤ j.val.val ∧ j.val.val < (bounds i).2) ∧
      (∀ i j, bounds i = bounds j ∨
        (bounds i).2 ≤ (bounds j).1 ∨ (bounds j).2 ≤ (bounds i).1) := by
  classical
  choose bounds hb using fun i : {i : Fin n // short i} =>
    (heatSpectralShortRun_existsUnique_bounds_internal short i.val i.property).exists
  have heq (i j : {i : Fin n // short i}) : bounds i = bounds j ↔
      (bounds i).1 ≤ j.val.val ∧ j.val.val < (bounds i).2 := by
    constructor
    · intro h
      rw [h]
      exact ⟨(hb j).1, (hb j).2.1⟩
    · intro h
      exact (heatSpectralShortRun_existsUnique_bounds_internal short j.val j.property).unique
        ⟨h.1, h.2, (hb i).2.2⟩ (hb j)
  refine ⟨bounds, hb, heq, ?_⟩
  intro i j
  by_cases hij : (bounds i).2 ≤ (bounds j).1
  · exact Or.inr (Or.inl hij)
  by_cases hji : (bounds j).2 ≤ (bounds i).1
  · exact Or.inr (Or.inr hji)
  have hii := (hb i).1
  have hir := (hb i).2.1
  have hji' := (hb j).1
  have hjr := (hb j).2.1
  have hin := (hb i).2.2.1
  have hjn := (hb j).2.2.1
  let q : Fin n := ⟨max (bounds i).1 (bounds j).1, by omega⟩
  have hqi : (bounds i).1 ≤ q.val ∧ q.val < (bounds i).2 := by
    dsimp [q]
    omega
  have hqj : (bounds j).1 ≤ q.val ∧ q.val < (bounds j).2 := by
    dsimp [q]
    omega
  let qs : {i : Fin n // short i} := ⟨q, (hb i).2.2.2.1 q hqi.1 hqi.2⟩
  exact Or.inl (((heq i qs).mpr hqi).trans ((heq j qs).mpr hqj).symm)

end SpaceTimeOptimality.Optimality
