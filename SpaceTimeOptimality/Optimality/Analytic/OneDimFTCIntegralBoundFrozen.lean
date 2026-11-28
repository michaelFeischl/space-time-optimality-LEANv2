module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import SpaceTimeOptimality.Optimality.Analytic.Providers.OneDimFTCIntegralBound

public section

open MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- An interval `L²` estimate from the fundamental theorem of calculus.
The endpoint condition is the one satisfied by compactly supported fibers. -/
theorem interval_integral_sq_le_width_sq_integral_deriv_sq :
    ∀ {a b : ℝ}, a < b → ∀ f : ℝ → ℝ,
      ContDiff ℝ 1 f → f a = 0 →
      (∫ t in Set.Icc a b, f t ^ 2 ∂volume) ≤
        (b - a) ^ 2 *
          (∫ t in Set.Icc a b, (deriv f t) ^ 2 ∂volume) :=

by exact SpaceTimeOptimality.Optimality.Provider.intervalIntegralSqLeWidthSqIntegralDerivSq

end SpaceTimeOptimality.Optimality

