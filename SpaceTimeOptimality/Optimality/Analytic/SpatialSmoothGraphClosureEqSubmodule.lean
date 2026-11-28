module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialSmoothGraphRange
import SpaceTimeOptimality.Optimality.Analytic.Providers.SpatialSmoothGraphClosureEqSubmodule

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The smooth graph closure is the carrier of a closed linear subspace. -/
theorem spatialSmoothGraphClosure_eq_submodule (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val))) :
    spatialSmoothGraphClosure n Ω =
      ((spatialSmoothGraphRange n Ω).topologicalClosure :
        Set (SpatialL2 n Ω × SpatialVectorL2 n Ω)) :=

by exact SpaceTimeOptimality.Optimality.Provider.spatialSmoothGraphClosureEqSubmodule

end SpaceTimeOptimality.Optimality

