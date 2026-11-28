module

public import SpaceTimeOptimality.Optimality.Analytic.Providers.HeatRightRadauOrthogonalPolynomialCharacterization

/-! Complete characterization of the monic unit right-Radau interior factor. -/

@[expose] public section

open TopologicalSpace MeasureTheory Set Polynomial

namespace SpaceTimeOptimality.Optimality

/-- The chosen monic degree-`j+1` polynomial is exactly the polynomial
orthogonal to every degree-`≤j` test for weight `1-t` on `(0,1)`. -/
theorem heatRightRadauOrthogonalPolynomial_characterization :
    ∀ (j : ℕ) (p : ℝ[X]),
      p = heatRightRadauOrthogonalPolynomial_internal j ↔
        p.Monic ∧ p.natDegree = j + 1 ∧
          ∀ q : ℝ[X], q.natDegree ≤ j →
            (∫ t : ℝ, (1 - t) * p.eval t * q.eval t
              ∂(volume.restrict (Ioo 0 1))) = 0 :=

by exact SpaceTimeOptimality.Optimality.Provider.heatRightRadauOrthogonalPolynomial_characterization

end SpaceTimeOptimality.Optimality

