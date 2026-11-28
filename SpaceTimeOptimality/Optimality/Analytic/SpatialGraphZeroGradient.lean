module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialScaledTestSeparatesL2
import SpaceTimeOptimality.Optimality.Analytic.Providers.SpatialGraphZeroGradient

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The closed smooth spatial graph has a unique gradient above the zero value. -/
theorem spatialSmoothGraphClosure_gradient_eq_zero
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (g : SpatialVectorL2 n Ω)
    (hg : (0, g) ∈ spatialSmoothGraphClosure n Ω) :
    g = 0 :=

by exact SpaceTimeOptimality.Optimality.Provider.spatialSmoothGraphClosureGradientEqZero

end SpaceTimeOptimality.Optimality

