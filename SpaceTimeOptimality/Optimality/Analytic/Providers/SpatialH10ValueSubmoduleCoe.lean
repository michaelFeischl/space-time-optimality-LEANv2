module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10ValueSubmoduleDef

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality.Provider

/-- The exact internal value-submodule carrier equality. -/
theorem spatialH10ValueSubmoduleCoe
    {n : {d : ℕ // 0 < d}}
    {Ω : Opens (EuclideanSpace ℝ (Fin n.val))} :
    (spatialH10ValueSubmodule n Ω : Set (SpatialL2 n Ω)) =
      {u | ∃ g : SpatialVectorL2 n Ω,
        (u, g) ∈ spatialSmoothGraphClosure n Ω} := by
  rfl

end SpaceTimeOptimality.Optimality.Provider
