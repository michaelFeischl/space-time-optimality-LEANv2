module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialDirectionalValuePairingIntegral
public import SpaceTimeOptimality.Optimality.Analytic.SpatialDirectionalGradientPairingIntegral
public import SpaceTimeOptimality.Optimality.Analytic.SpatialTestFunctionIntegralMulFderivRestrict

@[expose] public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality.Provider

/-- Spatial integration by parts, expressed entirely as pairings in the scalar and vector `L²` carriers. -/
theorem spatialSmoothGraph_directional_inner_ibp
    {n : {d : ℕ // 0 < d}}
    {Ω : Opens (EuclideanSpace ℝ (Fin n.val))}
    {φ ψ : TestFunction Ω ℝ ⊤}
    {v : EuclideanSpace ℝ (Fin n.val)} :
    inner ℝ (spatialSmoothGraph n Ω φ).1 (spatialDirectionalTestL2 n Ω ψ v) =
      -inner ℝ (spatialSmoothGraph n Ω φ).2 (spatialScaledTestVectorL2 n Ω ψ v) := by
  rw [spatialSmoothGraph_value_directional_inner_eq_integral,
    spatialSmoothGraph_gradient_scaled_inner_eq_integral]
  exact spatialTestFunction_integral_mul_fderiv_restrict n Ω φ ψ v

end SpaceTimeOptimality.Optimality.Provider
