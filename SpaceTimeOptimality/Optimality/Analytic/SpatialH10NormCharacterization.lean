module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10GradientNorm
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10NormInstances
import SpaceTimeOptimality.Optimality.Analytic.Providers.SpatialH10NormCharacterization

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- On a bounded spatial domain, the nominal `H₀¹` norm is the source gradient norm. -/
theorem SpatialH10.norm_eq_gradientNorm
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (u : SpatialH10 n Ω) :
    ‖u‖ = u.gradientNorm n Ω :=

by exact SpaceTimeOptimality.Optimality.Provider.spatialH10NormEqGradientNorm

end SpaceTimeOptimality.Optimality

