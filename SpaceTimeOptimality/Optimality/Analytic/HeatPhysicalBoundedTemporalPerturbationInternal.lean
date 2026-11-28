module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPhysicalBoundedTemporalCompatibilityInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPhysicalTemporalPerturbationInternal

/-! Transfer of the physical temporal perturbation estimate to the intrinsic degree carrier. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

/-- The established sharp perturbation estimate for two degree-bounded trials,
using the actual same-load source indicator relations. -/
theorem heatPhysicalSourceTemporal_indicators_perturbation_internal
    (n : {d : ℕ // 0 < d}) (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    {T : {t : ℝ // 0 < t}} (I : TimePartition T) (j : ℕ) (s : Fin I.slabCount)
    (u v : {q : PolynomialModule ℝ (SpatialH10 n Ω) // ∀ m, j + 2 < m → q.coeff m = 0})
    (f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (ηu ηv : NNReal)
    (hηu : IsHeatPhysicalSourceTemporalIndicatorSqInternal n Ω I j s u f ηu)
    (hηv : IsHeatPhysicalSourceTemporalIndicatorSqInternal n Ω I j s v f ηv) :
    |Real.sqrt ηu.val - Real.sqrt ηv.val| ≤
      Real.sqrt (4 * (j + 2 : ℝ) / (2 * (j + 2 : ℝ) - 1)) *
        ‖heatPolynomialModule_evalLp_Ioc_internal _ _ (I.cut_strictMono s.castSucc_lt_succ)
          (PolynomialModule.map ℝ (spatialH10GradientLinear n Ω) (u.val - v.val))‖ := by
  exact heatPhysicalTemporal_indicators_perturbation_internal n Ω I j s u.val v.val
    u.property v.property f ηu ηv
    ((isHeatPhysicalSourceTemporalIndicatorSq_iff_algebraic_internal n Ω I j s u f ηu).mp hηu)
    ((isHeatPhysicalSourceTemporalIndicatorSq_iff_algebraic_internal n Ω I j s v f ηv).mp hηv)

end SpaceTimeOptimality.Optimality
