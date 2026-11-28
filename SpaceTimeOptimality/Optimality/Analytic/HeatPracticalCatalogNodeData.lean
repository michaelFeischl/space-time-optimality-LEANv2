module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPracticalCatalogNodeUnique

/-! Actual temporal data on genuine finite-forest intervals. The coefficients
and the nonnegative local price are chosen together from the unique-data theorem. -/

public section

open MeasureTheory Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality

@[expose] noncomputable def heatPracticalCatalogNodeDataInternal
    {n : {d : ℕ // 0 < d}} {Ω : Opens (EuclideanSpace ℝ (Fin n.val))}
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    {tEnd : {t : ℝ // 0 < t}} {P F : TimePartition tEnd}
    {k : {q : ℕ // 2 ≤ q}} {C : Finset (ℝ × ℝ)}
    (hC : TimePartition.IsTimeForestCatalog k P F C)
    (u : Lp (SpatialH10 n Ω) 2 (volume.restrict (Ioo 0 tEnd.val)))
    (f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 tEnd.val)))
    (hload : HeatModelLoadHasInitialH1 n Ω tEnd P f)
    (I : {x : ℝ × ℝ // x ∈ C}) : (Fin (k.val+1) → SpatialH10 n Ω) × NNReal :=
  (heatPracticalCatalogNode_existsUnique hC u f hload I).choose

end SpaceTimeOptimality.Optimality
