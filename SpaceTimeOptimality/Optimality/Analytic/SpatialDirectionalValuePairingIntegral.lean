module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialDirectionalTestL2
import SpaceTimeOptimality.Optimality.Analytic.Providers.SpatialDirectionalValuePairingIntegral

@[expose] public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The graph value paired with a test derivative is the first restricted integral of
spatial integration by parts. -/
theorem spatialSmoothGraph_value_directional_inner_eq_integral
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (φ ψ : TestFunction Ω ℝ ⊤)
    (v : EuclideanSpace ℝ (Fin n.val)) :
    inner ℝ (spatialSmoothGraph n Ω φ).1 (spatialDirectionalTestL2 n Ω ψ v) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n.val))),
        φ x * fderiv ℝ ψ x v ∂volume :=

by exact SpaceTimeOptimality.Optimality.Provider.spatialSmoothGraph_value_directional_inner_eq_integral

end SpaceTimeOptimality.Optimality

