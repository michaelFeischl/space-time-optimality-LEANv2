module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialTestFunction
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.Pi
import SpaceTimeOptimality.Optimality.Analytic.Providers.SpatialFiberFubiniIntegralSqFiber

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- Split ambient Euclidean volume into the first coordinate and its transverse
coordinates for the square of an actual compactly supported smooth test. -/
theorem spatialTestFunction_integral_sq_fiber :
    ∀ (m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin (m + 1))))
      (φ : TestFunction Ω ℝ ⊤),
    (∫ x : EuclideanSpace ℝ (Fin (m + 1)), (φ x) ^ 2 ∂volume) =
      ∫ y : Fin m → ℝ, ∫ t : ℝ,
        (φ (WithLp.toLp 2 (Fin.cons t y))) ^ 2 ∂volume ∂volume :=

by exact SpaceTimeOptimality.Optimality.Provider.spatialTestFunctionIntegralSqFiber

end SpaceTimeOptimality.Optimality

