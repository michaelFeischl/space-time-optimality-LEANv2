module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialLpInstances
public import SpaceTimeOptimality.Optimality.Analytic.SpatialSmoothGraphClosure

public section

open TopologicalSpace

namespace SpaceTimeOptimality.Optimality

/-- The smooth value-gradient graph closure is closed in the canonical `L²` topology. -/
theorem spatialSmoothGraphClosure_isClosed
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val))) :
    IsClosed (spatialSmoothGraphClosure n Ω) := by
  unfold spatialSmoothGraphClosure
  exact isClosed_closure

end SpaceTimeOptimality.Optimality
