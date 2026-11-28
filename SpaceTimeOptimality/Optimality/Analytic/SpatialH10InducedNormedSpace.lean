module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10NormedGroupInstance

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The compatible real normed-space structure induced by the selected
weak-gradient linear map. -/
@[expose, instance_reducible] noncomputable def spatialH10InducedNormedSpace
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))] :
    NormedSpace ℝ (SpatialH10 n Ω) :=
  NormedSpace.induced ℝ (SpatialH10 n Ω) (SpatialVectorL2 n Ω)
    (spatialH10GradientLinear n Ω)

end SpaceTimeOptimality.Optimality
