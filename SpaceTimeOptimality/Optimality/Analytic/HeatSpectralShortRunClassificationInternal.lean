module

public import SpaceTimeOptimality.Optimality.Analytic.HeatSpectralMaximalRunInternal
public import SpaceTimeOptimality.Optimality.Semantics.TimeSlabLength

/-! Every actual short time slab lies in one uniquely determined maximal run.
The neighboring slabs, when present, satisfy the source's long-slab inequality. -/

public section

namespace SpaceTimeOptimality.Optimality

/-- Source long/short classification on the physical partition, including runs
that start or end at a boundary. The right run index is exclusive. -/
theorem TimePartition.existsUnique_maximalShortRun_internal
    {T : {t : ℝ // 0 < t}} (I : TimePartition T) (eig : ℝ)
    (i : Fin I.slabCount) (hi : eig * I.slabLength i < 1) :
    ∃! bounds : ℕ × ℕ,
      bounds.1 ≤ i.val ∧ i.val < bounds.2 ∧ bounds.2 ≤ I.slabCount ∧
      (∀ j : Fin I.slabCount, bounds.1 ≤ j.val → j.val < bounds.2 →
        eig * I.slabLength j < 1) ∧
      (∀ j : Fin I.slabCount, j.val + 1 = bounds.1 → 1 ≤ eig * I.slabLength j) ∧
      (∀ j : Fin I.slabCount, j.val = bounds.2 → 1 ≤ eig * I.slabLength j) := by
  simpa only [not_lt] using
    heatSpectralShortRun_existsUnique_bounds_internal
      (fun j => eig * I.slabLength j < 1) i hi

end SpaceTimeOptimality.Optimality
