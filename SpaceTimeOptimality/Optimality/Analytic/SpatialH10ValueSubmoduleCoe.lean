module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10ValueSubmoduleDef
import SpaceTimeOptimality.Optimality.Analytic.Providers.SpatialH10ValueSubmoduleCoe

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The value submodule carrier is exactly the internal value-domain
property, with no new value or gradient condition. -/
theorem spatialH10ValueSubmodule_coe
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val))) :
    (spatialH10ValueSubmodule n Ω : Set (SpatialL2 n Ω)) =
      {u | ∃ g : SpatialVectorL2 n Ω,
        (u, g) ∈ spatialSmoothGraphClosure n Ω} :=

by exact SpaceTimeOptimality.Optimality.Provider.spatialH10ValueSubmoduleCoe

end SpaceTimeOptimality.Optimality

