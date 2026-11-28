module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10ValueSubmoduleGradientLinear

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality.Provider

/-- Full membership characterization for the linear graph-gradient map. -/
theorem spatialH10ValueSubmoduleMemGraphIffGradientLinear
    {n : {d : ℕ // 0 < d}}
    {Ω : Opens (EuclideanSpace ℝ (Fin n.val))}
    {u : spatialH10ValueSubmodule n Ω}
    {g : SpatialVectorL2 n Ω} :
    (u.val, g) ∈ spatialSmoothGraphClosure n Ω ↔
      g = (spatialH10ValueSubmodule.gradientLinear n Ω) u := by
  exact spatialH10ValueSubmodule_mem_graph_iff_gradient n Ω u g

end SpaceTimeOptimality.Optimality.Provider
