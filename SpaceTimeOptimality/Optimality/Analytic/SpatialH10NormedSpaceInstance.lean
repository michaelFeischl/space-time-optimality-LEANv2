module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10InducedNormedSpace

@[expose] public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

@[instance_reducible, instance] noncomputable def instNormedSpaceSpatialH10
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))] :
    NormedSpace ℝ (SpatialH10 n Ω) :=
  spatialH10InducedNormedSpace n Ω

end SpaceTimeOptimality.Optimality
