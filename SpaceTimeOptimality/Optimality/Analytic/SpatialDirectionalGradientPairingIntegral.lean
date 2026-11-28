module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialScaledTestVectorL2
import SpaceTimeOptimality.Optimality.Analytic.Providers.SpatialDirectionalGradientPairingIntegral

@[expose] public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The graph gradient paired with `ψ • v` is the second restricted integral of
spatial integration by parts. -/
theorem spatialSmoothGraph_gradient_scaled_inner_eq_integral
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (φ ψ : TestFunction Ω ℝ ⊤)
    (v : EuclideanSpace ℝ (Fin n.val)) :
    inner ℝ (spatialSmoothGraph n Ω φ).2 (spatialScaledTestVectorL2 n Ω ψ v) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n.val))),
        fderiv ℝ φ x v * ψ x ∂volume :=

by exact SpaceTimeOptimality.Optimality.Provider.spatialSmoothGraph_gradient_scaled_inner_eq_integral

end SpaceTimeOptimality.Optimality

