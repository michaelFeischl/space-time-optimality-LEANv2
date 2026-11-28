module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialSmoothGraph
public import SpaceTimeOptimality.Optimality.Analytic.SpatialLpInstances
public import SpaceTimeOptimality.Optimality.Analytic.SpatialTestFunctionAddCommGroupInstance
import SpaceTimeOptimality.Optimality.Analytic.Providers.SpatialSmoothGraphZero

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The smooth value-gradient graph sends the zero test function to zero. -/
theorem spatialSmoothGraph_zero (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val))) :
    spatialSmoothGraph n Ω 0 = 0 :=

by exact SpaceTimeOptimality.Optimality.Provider.spatialSmoothGraphZero

end SpaceTimeOptimality.Optimality

