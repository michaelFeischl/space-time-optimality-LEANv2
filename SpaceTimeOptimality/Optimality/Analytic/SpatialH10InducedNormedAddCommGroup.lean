module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10GradientInjectiveOfBounded
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10GradientNorm

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The gradient-induced normed additive structure on the nominal spatial
`H₀¹` carrier over a bounded open domain. -/
@[expose, instance_reducible] noncomputable def spatialH10InducedNormedAddCommGroup
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [hΩ : Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))] :
    NormedAddCommGroup (SpatialH10 n Ω) :=
  NormedAddCommGroup.induced (SpatialH10 n Ω) (SpatialVectorL2 n Ω)
    (spatialH10GradientLinear n Ω)
    (spatialH10GradientLinear_injective_of_bounded n Ω hΩ.out)

end SpaceTimeOptimality.Optimality
