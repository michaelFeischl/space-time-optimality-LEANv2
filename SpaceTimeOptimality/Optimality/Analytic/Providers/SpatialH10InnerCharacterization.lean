module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10NormInstances

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality.Provider

theorem spatialH10InnerEqGradientInner
    {n : {d : ℕ // 0 < d}}
    {Ω : Opens (EuclideanSpace ℝ (Fin n.val))}
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    {u v : SpatialH10 n Ω} :
    inner ℝ u v = u.gradientInner n Ω v :=
  SpaceTimeOptimality.Optimality.spatialH10_inner_eq_gradientInner n Ω u v

end SpaceTimeOptimality.Optimality.Provider
