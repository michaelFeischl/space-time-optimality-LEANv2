module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialFiberDerivativeNorm
import SpaceTimeOptimality.Optimality.Analytic.Providers.SpatialFiberDerivativeSq

public section

open TopologicalSpace

namespace SpaceTimeOptimality.Optimality

/-- Squared form of the coordinate-fiber derivative estimate, ready for
integration in the spatial Poincaré argument. -/
theorem spatialTestFunction_fiber_deriv_sq_le_gradient_norm_sq
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (φ : TestFunction Ω ℝ ⊤)
    (y : Fin n.val → ℝ) (t : ℝ) :
    (deriv (fun s : ℝ =>
      φ (WithLp.toLp 2 (Function.update y ⟨0, n.property⟩ s))) t) ^ 2 ≤
      ‖gradient (φ : EuclideanSpace ℝ (Fin n.val) → ℝ)
        (WithLp.toLp 2 (Function.update y ⟨0, n.property⟩ t))‖ ^ 2 :=

by exact SpaceTimeOptimality.Optimality.Provider.spatialTestFunctionFiberDerivSqLeGradientNormSq

end SpaceTimeOptimality.Optimality

