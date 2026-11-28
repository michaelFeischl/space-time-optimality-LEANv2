module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauLagrangeWeightUniqueInternal
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Affine transfer of scalar polynomial integrals

The positive time-slab map is `x ↦ a + (b-a)x`. The interval integral here
equals integration over the source's half-open slab for Lebesgue measure.
-/

@[expose] public section

open MeasureTheory Polynomial

namespace SpaceTimeOptimality.Optimality

theorem heatRightRadau_affine_integral_internal
    (a b : ℝ) (hab : a < b) (q : ℝ[X]) :
    (∫ t in a..b, q.eval t) =
      (b - a) * (∫ x in (0 : ℝ)..1, q.eval (a + (b - a) * x)) := by
  have h := intervalIntegral.smul_integral_comp_add_mul
    (f := fun t : ℝ => q.eval t) (a := (0 : ℝ)) (b := 1) (b - a) a
  simp only [smul_eq_mul, mul_zero, add_zero, mul_one] at h
  convert h.symm using 1 <;> ring

end SpaceTimeOptimality.Optimality
