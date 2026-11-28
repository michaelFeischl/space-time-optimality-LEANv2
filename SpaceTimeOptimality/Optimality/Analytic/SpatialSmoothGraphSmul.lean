module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialSmoothGraph
public import SpaceTimeOptimality.Optimality.Analytic.SpatialLpInstances
public import SpaceTimeOptimality.Optimality.Analytic.SpatialTestFunctionModuleInstance
import SpaceTimeOptimality.Optimality.Analytic.Providers.SpatialSmoothGraphSmul

@[expose] public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The smooth value-gradient graph preserves real scalar multiplication. -/
theorem spatialSmoothGraph_smul (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (c : ℝ) (φ : SpatialTestFunction n Ω) :
    spatialSmoothGraph n Ω (c • φ) = c • spatialSmoothGraph n Ω φ :=

by exact SpaceTimeOptimality.Optimality.Provider.spatialSmoothGraphSmul

end SpaceTimeOptimality.Optimality

