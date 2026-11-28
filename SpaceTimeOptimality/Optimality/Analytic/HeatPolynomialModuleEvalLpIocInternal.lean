module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleEvalLpIocMap
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleEqAeOnIntervalInternal

/-!
# Canonical half-open-slab L² evaluation of finite vector polynomials

The map uses the genuine restricted Bochner `L²` class of a polynomial's
evaluation. On a positive slab its value determines every polynomial
coefficient, because equality of `Lp` classes gives a.e. equality of the
continuous evaluations.
-/

@[expose] public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- The canonical `L²` class on a positive half-open interval uniquely
determines the finite vector polynomial. -/
theorem heatPolynomialModule_evalLp_Ioc_injective_internal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (hab : a < b) :
    Function.Injective (heatPolynomialModule_evalLp_Ioc_internal (E := E) a b hab) := by
  intro P Q h
  have hAE : (fun t : ℝ => PolynomialModule.eval t P) =ᵐ[volume.restrict (Ioc a b)]
      (fun t : ℝ => PolynomialModule.eval t Q) := by
    unfold heatPolynomialModule_evalLp_Ioc_internal at h
    exact (MemLp.toLp_eq_toLp_iff
      (heatPolynomialModule_eval_memLp_Ioc_internal P a b hab)
      (heatPolynomialModule_eval_memLp_Ioc_internal Q a b hab)).mp h
  exact heatPolynomialModule_eq_of_ae_eqOn_Ioc_internal P Q a b hab hAE

end SpaceTimeOptimality.Optimality
