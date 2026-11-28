module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPhysicalBoundedTemporalIndicatorValue

/-! Complete specification and uniqueness of the named physical temporal indicator. -/

public section

open MeasureTheory Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality.Provider

/-- The same source relation characterizes the chosen unique value for every candidate. -/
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
        η = heatPhysicalSourceTemporalIndicatorSqInternal n Ω I j s P f hf := by
  intro n Ω hΩ T I j s P f hf η
  let h := heatPhysicalSourceTemporalIndicatorSq_existsUnique n Ω I j s P f hf
  change IsHeatPhysicalSourceTemporalIndicatorSqInternal n Ω I j s P f η ↔ η = h.choose
  constructor
  · exact h.choose_spec.2 η
  · rintro rfl
    exact h.choose_spec.1

end SpaceTimeOptimality.Optimality.Provider
