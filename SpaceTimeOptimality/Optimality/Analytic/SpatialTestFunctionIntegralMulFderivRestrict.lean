module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialTestFunctionIntegralMulFderiv
import SpaceTimeOptimality.Optimality.Analytic.Providers.SpatialTestFunctionIntegralMulFderivRestrict

@[expose] public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The same integration-by-parts identity on the restricted spatial domain. -/
theorem spatialTestFunction_integral_mul_fderiv_restrict
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (φ ψ : TestFunction Ω ℝ ⊤)
    (v : EuclideanSpace ℝ (Fin n.val)) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n.val))),
      φ x * fderiv ℝ ψ x v ∂volume) =
      -(∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n.val))),
        fderiv ℝ φ x v * ψ x ∂volume) :=

by exact SpaceTimeOptimality.Optimality.Provider.spatialTestFunction_integral_mul_fderiv_restrict

end SpaceTimeOptimality.Optimality

