module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialScaledTestSeparatesL2

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality.Provider

/-- The closed smooth spatial graph has a unique gradient above the zero value. -/
theorem spatialSmoothGraphClosureGradientEqZero
    {n : {d : ℕ // 0 < d}}
    {Ω : Opens (EuclideanSpace ℝ (Fin n.val))}
    {g : SpatialVectorL2 n Ω}
    (hg : (0, g) ∈ spatialSmoothGraphClosure n Ω := by assumption) :
    g = 0 := by
  apply spatialScaledTestVectorL2_separates n Ω g
  intro ψ v
  have hpair := spatialSmoothGraphClosure_directional_inner_ibp n Ω 0 g hg ψ v
  simpa using hpair.symm

end SpaceTimeOptimality.Optimality.Provider
