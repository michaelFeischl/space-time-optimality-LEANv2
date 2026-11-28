module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10InducedInnerProductSpace

@[expose] public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

@[instance_reducible, instance] noncomputable def instInnerProductSpaceSpatialH10
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))] :
    InnerProductSpace ℝ (SpatialH10 n Ω) :=
  spatialH10InducedInnerProductSpace n Ω

end SpaceTimeOptimality.Optimality
