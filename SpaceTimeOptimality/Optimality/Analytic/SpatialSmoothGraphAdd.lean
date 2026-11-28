module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialSmoothGraph
public import SpaceTimeOptimality.Optimality.Analytic.SpatialLpInstances
public import SpaceTimeOptimality.Optimality.Analytic.SpatialTestFunctionAddCommGroupInstance
import SpaceTimeOptimality.Optimality.Analytic.Providers.SpatialSmoothGraphAdd

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The smooth value-gradient graph preserves addition. -/
theorem spatialSmoothGraph_add (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (φ ψ : SpatialTestFunction n Ω) :
    spatialSmoothGraph n Ω (φ + ψ) =
      spatialSmoothGraph n Ω φ + spatialSmoothGraph n Ω ψ :=

by exact SpaceTimeOptimality.Optimality.Provider.spatialSmoothGraphAdd

end SpaceTimeOptimality.Optimality

