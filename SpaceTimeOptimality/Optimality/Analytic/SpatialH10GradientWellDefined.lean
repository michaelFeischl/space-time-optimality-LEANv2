module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10ValueDomainExistsUniqueGradient
import SpaceTimeOptimality.Optimality.Analytic.Providers.SpatialH10GradientWellDefined

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- Every value in the nominal spatial H₀¹ carrier has exactly one vector L²
gradient partner in the closure of compactly supported smooth graphs. -/
theorem SpatialH10.existsUniqueGradient
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (u : SpatialH10 n Ω) :
    ∃! g : SpatialVectorL2 n Ω,
      (u.value.val, g) ∈ spatialSmoothGraphClosure n Ω :=

by exact SpaceTimeOptimality.Optimality.Provider.spatialH10GradientExistsUnique

end SpaceTimeOptimality.Optimality

