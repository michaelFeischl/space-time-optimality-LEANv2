module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10ValueDomain

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- A nominal value carrier for spatial `H₀¹(Ω)`, represented by a scalar
`L²` class admitting a gradient partner in the smooth compact-support graph
closure. Its source gradient norm is installed only after the linear and
completeness obligations are proved. -/
structure SpatialH10
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val))) where
  value : SpatialH10ValueDomain n Ω

end SpaceTimeOptimality.Optimality
