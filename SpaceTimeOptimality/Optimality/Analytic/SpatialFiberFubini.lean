module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialFiberFubiniIntegralSqFiber
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.Pi

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The same Fubini identity in the `Function.update` form used by the
one-dimensional fiber and directional-derivative lemmas. -/
theorem spatialTestFunction_integral_sq_fiber_update
    (m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin (m + 1))))
    (φ : TestFunction Ω ℝ ⊤) :
    (∫ x : EuclideanSpace ℝ (Fin (m + 1)), (φ x) ^ 2 ∂volume) =
      ∫ y : Fin m → ℝ, ∫ t : ℝ,
        (φ (WithLp.toLp 2
          (Function.update (Fin.cons 0 y) (0 : Fin (m + 1)) t))) ^ 2
          ∂volume ∂volume := by
  simpa only [Fin.update_cons_zero] using spatialTestFunction_integral_sq_fiber m Ω φ

end SpaceTimeOptimality.Optimality
