module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10ValueSubmoduleGradient
import SpaceTimeOptimality.Optimality.Analytic.Providers.SpatialH10ValueSubmoduleGradientIff

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- Exact graph membership characterization for the submodule gradient. -/
theorem spatialH10ValueSubmodule_mem_graph_iff_gradient
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (u : spatialH10ValueSubmodule n Ω)
    (g : SpatialVectorL2 n Ω) :
    (u.val, g) ∈ spatialSmoothGraphClosure n Ω ↔
      g = spatialH10ValueSubmodule.gradient n Ω u :=

by exact SpaceTimeOptimality.Optimality.Provider.spatialH10ValueSubmoduleMemGraphIffGradient

end SpaceTimeOptimality.Optimality

