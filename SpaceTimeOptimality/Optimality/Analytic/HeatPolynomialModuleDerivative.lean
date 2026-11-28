module

public import Mathlib.Algebra.Polynomial.Module.Basic
public import Mathlib.Basic.Real.Basic

/-! Coefficientwise time differentiation of real vector polynomials. -/

@[expose] public section

namespace SpaceTimeOptimality.Optimality

/-- The coefficientwise time derivative of a real vector polynomial. -/
noncomputable def heatPolynomialModuleDerivativeInternal
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (P : PolynomialModule ℝ Z) : PolynomialModule ℝ Z :=
  P.coeff.sum fun m z =>
    PolynomialModule.single ℝ (m - 1) ((m : ℝ) • z)

end SpaceTimeOptimality.Optimality
