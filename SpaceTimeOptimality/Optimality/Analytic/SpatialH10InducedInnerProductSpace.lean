module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10NormedSpaceInstance
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10GradientInner
public import Mathlib.Analysis.InnerProductSpace.Basic

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The real spatial energy inner product induced by the selected weak gradient. -/
@[expose, instance_reducible] noncomputable def spatialH10InducedInnerProductSpace
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))] :
    InnerProductSpace ℝ (SpatialH10 n Ω) :=
  InnerProductSpace.induced (spatialH10GradientLinear n Ω)

end SpaceTimeOptimality.Optimality
