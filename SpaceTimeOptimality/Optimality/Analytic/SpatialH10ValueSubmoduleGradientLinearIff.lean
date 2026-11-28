module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10ValueSubmoduleGradientLinear
import SpaceTimeOptimality.Optimality.Analytic.Providers.SpatialH10ValueSubmoduleGradientLinearIff

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- Full membership characterization for the linear graph-gradient map. -/
theorem spatialH10ValueSubmodule_mem_graph_iff_gradientLinear
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (u : spatialH10ValueSubmodule n Ω)
    (g : SpatialVectorL2 n Ω) :
    (u.val, g) ∈ spatialSmoothGraphClosure n Ω ↔
      g = (spatialH10ValueSubmodule.gradientLinear n Ω) u :=

by exact SpaceTimeOptimality.Optimality.Provider.spatialH10ValueSubmoduleMemGraphIffGradientLinear

end SpaceTimeOptimality.Optimality

