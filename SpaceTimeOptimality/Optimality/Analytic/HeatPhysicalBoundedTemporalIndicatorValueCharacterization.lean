module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPhysicalBoundedTemporalIndicatorValue
import SpaceTimeOptimality.Optimality.Analytic.Providers.HeatPhysicalBoundedTemporalIndicatorValueCharacterization

/-! Complete source characterization and uniqueness of the named squared
temporal indicator, for every nonnegative candidate. -/

public section

open MeasureTheory Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality

/-- The full source relation holds precisely for the named squared temporal
indicator; this also asserts its specification at the named value itself. -/
theorem heatPhysicalSourceTemporalIndicatorSq_characterization :
    ∀ (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    {T : {t : ℝ // 0 < t}} (I : TimePartition T) (j : ℕ)
    (s : Fin I.slabCount)
    (P : {q : PolynomialModule ℝ (SpatialH10 n Ω) // ∀ m, j + 2 < m → q.coeff m = 0})
    (f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 n Ω T I f) (η : NNReal),
      IsHeatPhysicalSourceTemporalIndicatorSqInternal n Ω I j s P f η ↔
        η = heatPhysicalSourceTemporalIndicatorSqInternal n Ω I j s P f hf :=

by exact SpaceTimeOptimality.Optimality.Provider.heatPhysicalSourceTemporalIndicatorSq_characterization

end SpaceTimeOptimality.Optimality

