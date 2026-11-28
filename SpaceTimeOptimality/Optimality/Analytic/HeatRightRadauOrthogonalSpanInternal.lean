module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauOrthogonalPolynomialCharacterization

/-!
# Orthogonality against every lower-degree scalar polynomial

The source-facing characterization supplies the full polynomial test
condition needed for the sign-change/root argument.
-/

@[expose] public section

open TopologicalSpace MeasureTheory Set Polynomial

namespace SpaceTimeOptimality.Optimality

/-- The monic right-Radau polynomial is orthogonal to every scalar
polynomial of degree at most `j` for the weight `1-t` on `(0,1)`. -/
theorem heatRightRadauOrthogonalPolynomial_test_internal
    (j : ℕ) (q : ℝ[X]) (hq : q.natDegree ≤ j) :
    (∫ t : ℝ, (1 - t) *
      (heatRightRadauOrthogonalPolynomial_internal j).eval t * q.eval t
      ∂(volume.restrict (Ioo 0 1))) = 0 := by
  exact ((heatRightRadauOrthogonalPolynomial_characterization j _).1 rfl).2.2 q hq

end SpaceTimeOptimality.Optimality
