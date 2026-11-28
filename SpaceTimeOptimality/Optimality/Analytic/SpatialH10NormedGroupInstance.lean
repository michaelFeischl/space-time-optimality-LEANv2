module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10InducedNormedAddCommGroup

@[expose] public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

@[instance_reducible, instance] noncomputable def instNormedAddCommGroupSpatialH10
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))] :
    NormedAddCommGroup (SpatialH10 n Ω) :=
  spatialH10InducedNormedAddCommGroup n Ω

end SpaceTimeOptimality.Optimality
