module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauOrthogonalCoeffCharacterization
public import Mathlib.Algebra.Polynomial.Monic

/-! The monic unit right-Radau interior polynomial. -/

@[expose] public section

open Polynomial

namespace SpaceTimeOptimality.Optimality

noncomputable def heatRightRadauOrthogonalPolynomial_internal (j : ℕ) : ℝ[X] :=
  X ^ (j + 1) -
    ∑ i : Fin (j + 1), C (heatRightRadauOrthogonalCoeff_internal j i) * X ^ i.val

end SpaceTimeOptimality.Optimality
