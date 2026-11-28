module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialSmoothGraph
public import Mathlib.Topology.Closure

public section

open TopologicalSpace

namespace SpaceTimeOptimality.Optimality

/-- The closure in scalar and vector `L²` of the smooth value-gradient graph. -/
@[expose] noncomputable def spatialSmoothGraphClosure (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val))) :
    Set (SpatialL2 n Ω × SpatialVectorL2 n Ω) := by
  letI : TopologicalSpace (SpatialL2 n Ω × SpatialVectorL2 n Ω) := by
    unfold SpatialL2 SpatialVectorL2
    infer_instance
  exact closure (Set.range (spatialSmoothGraph n Ω))

end SpaceTimeOptimality.Optimality
