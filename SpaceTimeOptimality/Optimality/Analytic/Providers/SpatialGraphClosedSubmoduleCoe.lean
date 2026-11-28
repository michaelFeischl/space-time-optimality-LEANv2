module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialSmoothGraphLinear
public import SpaceTimeOptimality.Optimality.Analytic.SpatialGraphClosedSubmoduleDef

public section

open TopologicalSpace

namespace SpaceTimeOptimality.Optimality.Provider

/-- Its carrier is exactly the smooth graph closure. -/
theorem spatialGraphClosedSubmoduleCoe {n : {d : ℕ // 0 < d}}
    {Ω : Opens (EuclideanSpace ℝ (Fin n.val))} :
    (spatialGraphClosedSubmodule n Ω :
      Set (SpatialL2 n Ω × SpatialVectorL2 n Ω)) =
      spatialSmoothGraphClosure n Ω := by
  change ((spatialSmoothGraphRange n Ω).topologicalClosure :
    Set (SpatialL2 n Ω × SpatialVectorL2 n Ω)) = spatialSmoothGraphClosure n Ω
  exact (spatialSmoothGraphClosure_eq_submodule n Ω).symm

end SpaceTimeOptimality.Optimality.Provider
