module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauOrthogonalCoeffsInternal
public import Mathlib.Topology.Algebra.Polynomial
import SpaceTimeOptimality.Optimality.Analytic.Providers.HeatRightRadauOrthogonalCoeffWellDefined

/-! The unique unit-interval weighted right-Radau correction coefficients. -/

@[expose] public section

open TopologicalSpace MeasureTheory Set Polynomial

namespace SpaceTimeOptimality.Optimality

/-- Exactly one real coefficient vector gives a monic degree-`j+1` polynomial
orthogonal to every degree-`≤j` polynomial for weight `1-t` on `(0,1)`. -/
theorem heatRightRadauOrthogonalCoeff_existsUnique :
    ∀ (j : ℕ),
      ∃! c : Fin (j + 1) → ℝ,
        ∀ q : ℝ[X], q.natDegree ≤ j →
          (∫ t : ℝ, (1 - t) *
            (t ^ (j + 1) - ∑ i : Fin (j + 1), t ^ i.val * c i) * q.eval t
            ∂(volume.restrict (Ioo 0 1))) = 0 :=

by exact SpaceTimeOptimality.Optimality.Provider.heatRightRadauOrthogonalCoeff_existsUnique

end SpaceTimeOptimality.Optimality

