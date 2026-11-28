module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10GradientInner
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10NormInstances
import SpaceTimeOptimality.Optimality.Analytic.Providers.SpatialH10InnerCharacterization

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- On a bounded spatial domain, the nominal `H₀¹` inner product is the gradient pairing. -/
theorem SpatialH10.inner_eq_gradientInner
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (u v : SpatialH10 n Ω) :
    inner ℝ u v = u.gradientInner n Ω v :=

by exact SpaceTimeOptimality.Optimality.Provider.spatialH10InnerEqGradientInner

end SpaceTimeOptimality.Optimality

