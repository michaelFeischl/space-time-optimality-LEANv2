module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleEqOnIntervalInternal
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.FunProp

/-!
# A.e. uniqueness of vector-valued polynomials on a positive half-open slab

Finite real-vector-valued polynomial evaluation is continuous. Lebesgue
measure is positive on nonempty open sets, so equality almost everywhere on
`Ioc a b` becomes pointwise equality there; the generic polynomial identity
on `Ioo a b` then identifies every coefficient.
-/

@[expose] public section

open MeasureTheory Set Polynomial

namespace SpaceTimeOptimality.Optimality

private theorem polynomialModule_eval_continuous
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : PolynomialModule ℝ E) :
    Continuous (fun t : ℝ => PolynomialModule.eval t p) := by
  classical
  change Continuous (fun t : ℝ => p.coeff.sum fun i m => t ^ i • m)
  simp only [Finsupp.sum]
  fun_prop

/-- Two finite real-vector-valued polynomials that agree almost everywhere
on a positive half-open interval are identical. -/
theorem heatPolynomialModule_eq_of_ae_eqOn_Ioc_internal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p q : PolynomialModule ℝ E) (a b : ℝ) (hab : a < b)
    (h : (fun t : ℝ => PolynomialModule.eval t p) =ᵐ[volume.restrict (Ioc a b)]
      (fun t : ℝ => PolynomialModule.eval t q)) :
    p = q := by
  have hp : Continuous (fun t : ℝ => PolynomialModule.eval t p) :=
    polynomialModule_eval_continuous p
  have hq : Continuous (fun t : ℝ => PolynomialModule.eval t q) :=
    polynomialModule_eval_continuous q
  have hIoc : EqOn (fun t : ℝ => PolynomialModule.eval t p)
      (fun t : ℝ => PolynomialModule.eval t q) (Ioc a b) :=
    Measure.eqOn_Ioc_of_ae_eq volume h hp.continuousOn hq.continuousOn
  apply heatPolynomialModule_eq_of_eqOn_Ioo_internal p q a b hab
  intro t ht
  exact hIoc ⟨ht.1, ht.2.le⟩

end SpaceTimeOptimality.Optimality
