module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialTestFunction
public import Mathlib.Analysis.Calculus.Gradient.Basic
import SpaceTimeOptimality.Optimality.Analytic.Providers.SpatialFiberDerivativeNorm

public section

open TopologicalSpace

namespace SpaceTimeOptimality.Optimality

/-- The first-coordinate derivative of a smooth spatial test function is bounded
pointwise by the norm of its full Euclidean gradient. -/
theorem spatialTestFunction_fiber_deriv_norm_le_gradient
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (φ : TestFunction Ω ℝ ⊤)
    (y : Fin n.val → ℝ) (t : ℝ) :
    ‖deriv (fun s : ℝ =>
      φ (WithLp.toLp 2 (Function.update y ⟨0, n.property⟩ s))) t‖ ≤
      ‖gradient (φ : EuclideanSpace ℝ (Fin n.val) → ℝ)
        (WithLp.toLp 2 (Function.update y ⟨0, n.property⟩ t))‖ :=

by exact SpaceTimeOptimality.Optimality.Provider.spatialTestFunctionFiberDerivNormLeGradient

end SpaceTimeOptimality.Optimality

