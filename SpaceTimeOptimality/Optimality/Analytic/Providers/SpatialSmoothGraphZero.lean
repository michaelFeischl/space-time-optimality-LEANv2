module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialSmoothGraph
public import SpaceTimeOptimality.Optimality.Analytic.SpatialLpInstances
public import SpaceTimeOptimality.Optimality.Analytic.SpatialTestFunctionAddCommGroupInstance

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality.Provider

/-- The smooth value-gradient graph sends the zero test function to zero. -/
theorem spatialSmoothGraphZero {n : {d : ℕ // 0 < d}}
    {Ω : Opens (EuclideanSpace ℝ (Fin n.val))} :
    spatialSmoothGraph n Ω 0 = 0 := by
  unfold spatialSmoothGraph
  change
    (MemLp.toLp (0 : EuclideanSpace ℝ (Fin n.val) → ℝ) _,
      MemLp.toLp (fun x => gradient (0 : EuclideanSpace ℝ (Fin n.val) → ℝ) x) _) =
      (0, 0)
  simp only [gradient, fderiv_zero, Pi.zero_apply, map_zero, Prod.mk.injEq]
  constructor
  · exact MemLp.toLp_zero _
  · exact MemLp.toLp_zero _

end SpaceTimeOptimality.Optimality.Provider
