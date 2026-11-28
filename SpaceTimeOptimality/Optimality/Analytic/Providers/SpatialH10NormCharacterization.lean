module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10NormInstances

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality.Provider

theorem spatialH10NormEqGradientNorm
    {n : {d : ℕ // 0 < d}}
    {Ω : Opens (EuclideanSpace ℝ (Fin n.val))}
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    {u : SpatialH10 n Ω} :
    ‖u‖ = u.gradientNorm n Ω :=
  SpaceTimeOptimality.Optimality.spatialH10_norm_eq_gradientNorm n Ω u

end SpaceTimeOptimality.Optimality.Provider
