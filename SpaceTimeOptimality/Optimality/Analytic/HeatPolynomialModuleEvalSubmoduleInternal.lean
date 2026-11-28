module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Module.Basic
public import Mathlib.Algebra.Module.Submodule.Basic

/-! Evaluation of a vector polynomial whose coefficients lie in a submodule. -/

public section

namespace SpaceTimeOptimality.Optimality

/-- Evaluation of a finite vector polynomial stays in any submodule
containing all of its coefficients. -/
theorem heatPolynomialModule_eval_mem_submodule_internal
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Submodule ℝ E) (P : PolynomialModule ℝ E)
    (hcoeff : ∀ m : ℕ, P.coeff m ∈ S) (t : ℝ) :
    PolynomialModule.eval t P ∈ S := by
  change P.coeff.sum (fun m v => t ^ m • v) ∈ S
  exact S.sum_mem (fun m _ => S.smul_mem (t ^ m) (hcoeff m))

end SpaceTimeOptimality.Optimality
