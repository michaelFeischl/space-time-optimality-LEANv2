module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10Complete
public import SpaceTimeOptimality.Optimality.Analytic.SpatialSmoothGraph
import SpaceTimeOptimality.Optimality.Analytic.Providers.SpatialH10SmoothDensity

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- Smooth compactly supported values are dense in the source gradient norm
on the nominal zero-boundary spatial Sobolev carrier. -/
theorem spatialH10_smoothGraph_dense
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded
      (Ω : Set (EuclideanSpace ℝ (Fin n.val))))] :
    Dense {u : SpatialH10 n Ω |
      ∃ φ : SpatialTestFunction n Ω,
        (u.value.val, u.gradient n Ω) = spatialSmoothGraph n Ω φ} :=

by exact SpaceTimeOptimality.Optimality.Provider.spatialH10SmoothGraphDense

end SpaceTimeOptimality.Optimality

