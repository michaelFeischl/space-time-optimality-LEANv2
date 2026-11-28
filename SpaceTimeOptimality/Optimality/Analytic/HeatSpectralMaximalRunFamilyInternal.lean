module

public import SpaceTimeOptimality.Optimality.Analytic.HeatSpectralShortRunPartitionInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatSpectralMaximalRunNeighborSumInternal

/-! Construct the actual finite family of maximal short runs, including its
unique coverage and uniform neighbor-charge bound. No prepared family is input. -/

public section

namespace SpaceTimeOptimality.Optimality

/-- The source maximal runs cover every short slab exactly once, and each
neighboring slab contributes to their total charge at most twice. -/
theorem heatSpectralMaximalRunFamily_internal {n : ℕ} (short : Fin n → Prop) :
    ∃ runs : Finset (ℕ × ℕ),
      (∀ r ∈ runs, r.1 < r.2 ∧ r.2 ≤ n ∧
        (∀ j : Fin n, r.1 ≤ j.val → j.val < r.2 → short j) ∧
        (∀ j : Fin n, j.val + 1 = r.1 → ¬ short j) ∧
        (∀ j : Fin n, j.val = r.2 → ¬ short j)) ∧
      (∀ i : Fin n, short i ↔
        ∃! r : ℕ × ℕ, r ∈ runs ∧ r.1 ≤ i.val ∧ i.val < r.2) ∧
      (∀ E : ℕ → ℝ, (∀ j < n, 0 ≤ E j) →
        (∑ r ∈ runs, ((if 0 < r.1 then E (r.1 - 1) else 0) +
          (if r.2 < n then E r.2 else 0))) ≤ 2 * ∑ j ∈ Finset.range n, E j) := by
  classical
  obtain ⟨bounds, hb, heq, _⟩ := heatSpectralShortRuns_partition_internal short
  let runs := Finset.univ.image bounds
  have hruns : ∀ r ∈ runs, r.1 < r.2 ∧ r.2 ≤ n ∧
      (∀ j : Fin n, r.1 ≤ j.val → j.val < r.2 → short j) ∧
      (∀ j : Fin n, j.val + 1 = r.1 → ¬ short j) ∧
      (∀ j : Fin n, j.val = r.2 → ¬ short j) := by
    intro r hr
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
    exact ⟨(hb i).1.trans_lt (hb i).2.1, (hb i).2.2⟩
  refine ⟨runs, hruns, ?_, ?_⟩
  · intro i
    constructor
    · intro hi
      let si : {j : Fin n // short j} := ⟨i, hi⟩
      refine ⟨bounds si, ⟨Finset.mem_image.mpr ⟨si, Finset.mem_univ _, rfl⟩,
        (hb si).1, (hb si).2.1⟩, ?_⟩
      rintro r ⟨hr, hleft, hright⟩
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr
      exact (heq j si).mpr ⟨hleft, hright⟩
    · rintro ⟨r, ⟨hr, hleft, hright⟩, _⟩
      exact (hruns r hr).2.2.1 i hleft hright
  · intro E hE
    exact heatSpectralMaximalRuns_neighbor_sum_le_internal short runs hruns E hE

end SpaceTimeOptimality.Optimality
