module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialFiberDerivativeNorm

public section

open TopologicalSpace

namespace SpaceTimeOptimality.Optimality.Provider

/-- Squared form of the coordinate-fiber derivative estimate, ready for
integration in the spatial Poincaré argument. -/
theorem spatialTestFunctionFiberDerivSqLeGradientNormSq
    {n : {d : ℕ // 0 < d}}
    {Ω : Opens (EuclideanSpace ℝ (Fin n.val))}
    {φ : TestFunction Ω ℝ ⊤}
    {y : Fin n.val → ℝ} {t : ℝ} :
    (deriv (fun s : ℝ =>
      φ (WithLp.toLp 2 (Function.update y ⟨0, n.property⟩ s))) t) ^ 2 ≤
      ‖gradient (φ : EuclideanSpace ℝ (Fin n.val) → ℝ)
        (WithLp.toLp 2 (Function.update y ⟨0, n.property⟩ t))‖ ^ 2 := by
  apply sq_le_sq.mpr
  simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
    spatialTestFunction_fiber_deriv_norm_le_gradient n Ω φ y t

end SpaceTimeOptimality.Optimality.Provider
