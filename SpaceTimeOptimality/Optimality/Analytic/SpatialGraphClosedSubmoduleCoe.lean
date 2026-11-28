module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialSmoothGraphLinear
public import SpaceTimeOptimality.Optimality.Analytic.SpatialGraphClosedSubmoduleDef
import SpaceTimeOptimality.Optimality.Analytic.Providers.SpatialGraphClosedSubmoduleCoe

public section

open TopologicalSpace

namespace SpaceTimeOptimality.Optimality

/-- Its carrier is exactly the smooth graph closure. -/
theorem spatialGraphClosedSubmodule_coe (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val))) :
    (spatialGraphClosedSubmodule n Ω :
      Set (SpatialL2 n Ω × SpatialVectorL2 n Ω)) =
      spatialSmoothGraphClosure n Ω :=

by exact SpaceTimeOptimality.Optimality.Provider.spatialGraphClosedSubmoduleCoe

end SpaceTimeOptimality.Optimality

