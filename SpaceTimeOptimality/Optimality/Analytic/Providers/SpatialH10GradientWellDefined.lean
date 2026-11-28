module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10ValueDomainExistsUniqueGradient

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality.Provider

/-- Provider for the nominal value carrier's exact unique graph gradient. -/
theorem spatialH10GradientExistsUnique
    {n : {d : ℕ // 0 < d}}
    {Ω : Opens (EuclideanSpace ℝ (Fin n.val))}
    {u : SpatialH10 n Ω} :
    ∃! g : SpatialVectorL2 n Ω,
      (u.value.val, g) ∈ spatialSmoothGraphClosure n Ω :=
  SpatialH10ValueDomain.existsUniqueGradient n Ω u.value

end SpaceTimeOptimality.Optimality.Provider
