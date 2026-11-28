module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPhysicalBoundedTemporalIndicator
public import SpaceTimeOptimality.Optimality.Analytic.HeatPhysicalTemporalEstimatorInternal

open Set MeasureTheory TopologicalSpace

public section

namespace SpaceTimeOptimality.Optimality

variable (n : {d : ℕ // 0 < d})
  (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
  [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
  {T : {t : ℝ // 0 < t}} (I : TimePartition T) (j : ℕ)
  (s : Fin I.slabCount)
  (P : {q : PolynomialModule ℝ (SpatialH10 n Ω) // ∀ m, j + 2 < m → q.coeff m = 0})
  (f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 T.val)))
  (η : NNReal)

theorem heatPhysicalSourceGradientDefect_eq_algebraic_internal : heatPhysicalSourceGradientDefectInternal n Ω I j s P =
    heatPhysicalGradientDefectInternal n Ω I j s P.val := by
  apply Lp.ext
  filter_upwards [heatPhysicalSourceGradientDefectInternal_ae n Ω I j s P,
    heatPhysicalGradientDefect_ae_internal n Ω I j s P.val P.property,
    ae_restrict_mem (show MeasurableSet (I.slab s) from measurableSet_Ioc)] with t hs ha ht
  exact (hs ht).trans (ha ht).symm

theorem isHeatPhysicalSourceTemporalIndicatorSq_iff_algebraic_internal : IsHeatPhysicalSourceTemporalIndicatorSqInternal n Ω I j s P f η ↔
    IsHeatPhysicalTemporalIndicatorSqInternal n Ω I j s P.val f η := by
  unfold IsHeatPhysicalSourceTemporalIndicatorSqInternal IsHeatPhysicalTemporalIndicatorSqInternal
  rw [heatPhysicalSourceGradientDefect_eq_algebraic_internal n Ω I j s P]

end SpaceTimeOptimality.Optimality
