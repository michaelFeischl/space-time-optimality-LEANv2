module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialTestFunction
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import SpaceTimeOptimality.Optimality.Analytic.Providers.SpatialTestFunctionIntegralMulFderiv

@[expose] public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- Ambient integration by parts for two smooth functions supported in `Ω`. -/
theorem spatialTestFunction_integral_mul_fderiv
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (φ ψ : TestFunction Ω ℝ ⊤)
    (v : EuclideanSpace ℝ (Fin n.val)) :
    (∫ x, (φ : TestFunction Ω ℝ ⊤) x *
      fderiv ℝ (ψ : TestFunction Ω ℝ ⊤) x v ∂volume) =
      -(∫ x, fderiv ℝ (φ : TestFunction Ω ℝ ⊤) x v *
        (ψ : TestFunction Ω ℝ ⊤) x ∂volume) :=

by exact SpaceTimeOptimality.Optimality.Provider.spatialTestFunction_integral_mul_fderiv

end SpaceTimeOptimality.Optimality

