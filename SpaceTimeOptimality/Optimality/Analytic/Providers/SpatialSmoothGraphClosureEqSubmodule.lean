module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialSmoothGraphRange

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality.Provider

/-- The smooth graph closure is the carrier of a closed linear subspace. -/
theorem spatialSmoothGraphClosureEqSubmodule {n : {d : ℕ // 0 < d}}
    {Ω : Opens (EuclideanSpace ℝ (Fin n.val))} :
    spatialSmoothGraphClosure n Ω =
      ((spatialSmoothGraphRange n Ω).topologicalClosure :
        Set (SpatialL2 n Ω × SpatialVectorL2 n Ω)) := by
  unfold spatialSmoothGraphClosure
  rw [Submodule.topologicalClosure_coe]
  rfl

end SpaceTimeOptimality.Optimality.Provider
