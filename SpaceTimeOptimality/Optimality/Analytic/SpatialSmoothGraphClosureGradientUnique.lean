module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialGraphClosability
public import SpaceTimeOptimality.Optimality.Analytic.SpatialGraphClosedSubmodule
import SpaceTimeOptimality.Optimality.Analytic.Providers.SpatialSmoothGraphClosureGradientUnique

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- Two gradients above one scalar value in the actual closed smooth graph coincide. -/
theorem spatialSmoothGraphClosure_gradient_unique
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (u : SpatialL2 n Ω)
    (g₁ g₂ : SpatialVectorL2 n Ω)
    (hg₁ : (u, g₁) ∈ spatialSmoothGraphClosure n Ω)
    (hg₂ : (u, g₂) ∈ spatialSmoothGraphClosure n Ω) :
    g₁ = g₂ :=

by exact SpaceTimeOptimality.Optimality.Provider.spatialSmoothGraphClosureGradientUnique

end SpaceTimeOptimality.Optimality

