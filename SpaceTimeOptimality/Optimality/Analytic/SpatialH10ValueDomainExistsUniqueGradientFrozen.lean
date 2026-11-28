module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10ValueDomain
import SpaceTimeOptimality.Optimality.Analytic.Providers.SpatialH10ValueDomainExistsUniqueGradient

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- Each value in the internal closed-graph domain has exactly one vector `L²`
gradient partner in the actual graph closure. -/
theorem SpatialH10ValueDomain.existsUniqueGradient
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (u : SpatialH10ValueDomain n Ω) :
    ∃! g : SpatialVectorL2 n Ω,
      (u.val, g) ∈ spatialSmoothGraphClosure n Ω :=

by exact SpaceTimeOptimality.Optimality.Provider.spatialH10ValueDomainExistsUniqueGradient

end SpaceTimeOptimality.Optimality

