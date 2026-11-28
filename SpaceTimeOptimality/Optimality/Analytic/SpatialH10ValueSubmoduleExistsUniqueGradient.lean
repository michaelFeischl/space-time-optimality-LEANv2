module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10ValueSubmodule
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10ValueGradient
import SpaceTimeOptimality.Optimality.Analytic.Providers.SpatialH10ValueSubmoduleExistsUniqueGradient

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- Membership in the exact value submodule supplies a unique vector `L²`
partner in the smooth graph closure. -/
theorem spatialH10ValueSubmodule_existsUniqueGradient
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (u : spatialH10ValueSubmodule n Ω) :
    ∃! g : SpatialVectorL2 n Ω,
      (u.val, g) ∈ spatialSmoothGraphClosure n Ω :=

by exact SpaceTimeOptimality.Optimality.Provider.spatialH10ValueSubmoduleExistsUniqueGradient

end SpaceTimeOptimality.Optimality

