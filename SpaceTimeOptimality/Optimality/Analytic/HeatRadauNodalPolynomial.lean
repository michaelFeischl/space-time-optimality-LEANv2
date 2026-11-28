module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Basic.Real.Basic

/-! The monic polynomial of a finite tuple of real nodes. -/

@[expose] public section

open Polynomial

namespace SpaceTimeOptimality.Optimality

/-- The monic nodal polynomial, in the physical time coordinate of its nodes. -/
noncomputable def heatRadauNodalPolynomialInternal {k : ℕ} (r : Fin k → ℝ) : ℝ[X] :=
  ∏ i, (X - C (r i))

end SpaceTimeOptimality.Optimality
