module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPhysicalBoundedTemporalIndicator
public import SpaceTimeOptimality.Optimality.Analytic.HeatModelLoadHasInitialH1
import SpaceTimeOptimality.Optimality.Analytic.Providers.HeatPhysicalBoundedTemporalIndicatorExistsUnique

public section

open MeasureTheory Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality

/-- Every degree-bounded trial polynomial and slabwise H¹ load determine
one squared physical temporal indicator on each slab. -/
theorem heatPhysicalSourceTemporalIndicatorSq_existsUnique :
    ∀ (n : {d : ℕ // 0 < d})
      (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
      [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
      {T : {t : ℝ // 0 < t}} (I : TimePartition T) (j : ℕ)
      (s : Fin I.slabCount)
      (P : {q : PolynomialModule ℝ (SpatialH10 n Ω) // ∀ m, j + 2 < m → q.coeff m = 0})
      (f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 T.val)))
      (_hf : HeatModelLoadHasInitialH1 n Ω T I f),
      ∃! η : NNReal, IsHeatPhysicalSourceTemporalIndicatorSqInternal n Ω I j s P f η :=

by exact SpaceTimeOptimality.Optimality.Provider.heatPhysicalSourceTemporalIndicatorSq_existsUnique

end SpaceTimeOptimality.Optimality

