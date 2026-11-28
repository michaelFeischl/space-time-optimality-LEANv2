module

public import Mathlib.Algebra.Polynomial.Module.Basic
public import Mathlib.Basic.Real.Basic

/-! Finite coefficient reconstruction of a real vector polynomial. -/

@[expose] public section

namespace SpaceTimeOptimality.Optimality

noncomputable def heatTemporalPolynomial_ofCoeffs
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (j : ℕ) (c : Fin (j + 1) → E) : PolynomialModule ℝ E := by
  classical
  exact PolynomialModule.ofCoeff ℝ <|
    Finsupp.onFinset (Finset.range (j + 1))
      (fun k => if h : k < j + 1 then c ⟨k, h⟩ else 0)
      (by
        intro k hk
        by_cases h : k < j + 1
        · simp [h]
        · simp [h] at hk)

end SpaceTimeOptimality.Optimality
