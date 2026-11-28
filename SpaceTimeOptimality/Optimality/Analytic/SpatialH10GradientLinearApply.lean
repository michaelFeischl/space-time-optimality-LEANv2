module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10GradientLinearMap
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10Gradient
import SpaceTimeOptimality.Optimality.Analytic.Providers.SpatialH10GradientLinearApply

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The linear gradient map agrees with the selected weak gradient. -/
theorem spatialH10GradientLinear_apply
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (u : SpatialH10 n Ω) :
    (spatialH10GradientLinear n Ω) u = u.gradient n Ω :=

by exact SpaceTimeOptimality.Optimality.Provider.spatialH10GradientLinearApply

end SpaceTimeOptimality.Optimality

