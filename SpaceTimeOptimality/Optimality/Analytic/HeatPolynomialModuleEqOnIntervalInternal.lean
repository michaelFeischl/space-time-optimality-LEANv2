module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Module.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Vector-valued polynomial identity on a nonempty open real interval. -/

public section

open Set Polynomial

namespace SpaceTimeOptimality.Optimality

private theorem scalar_eval_equivPolynomial
    (p : PolynomialModule ℝ ℝ) (t : ℝ) :
    Polynomial.eval t (PolynomialModule.equivPolynomial p) =
      PolynomialModule.eval t p := by
  simp only [Polynomial.eval_eq_sum, PolynomialModule.eval]
  change p.coeff.sum (fun e a => a * t ^ e) =
    p.coeff.sum (fun e a => t ^ e • a)
  simp [smul_eq_mul, mul_comm]

/-- Finite real-vector-valued polynomials that agree at every point of a
nonempty open interval have identical coefficients. -/
theorem heatPolynomialModule_eq_of_eqOn_Ioo_internal
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p q : PolynomialModule ℝ E) (a b : ℝ) (hab : a < b)
    (h : EqOn (fun t => PolynomialModule.eval t p)
      (fun t => PolynomialModule.eval t q) (Ioo a b)) : p = q := by
  apply PolynomialModule.ext
  ext k
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℝ
    (p.coeff k - q.coeff k)).mp
  intro L
  let P : ℝ[X] := PolynomialModule.equivPolynomial (PolynomialModule.map ℝ L p)
  let Q : ℝ[X] := PolynomialModule.equivPolynomial (PolynomialModule.map ℝ L q)
  have hpq : P = Q := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Ioo_infinite hab).mono
    intro t ht
    change Polynomial.eval t P = Polynomial.eval t Q
    simp only [P, Q, scalar_eval_equivPolynomial]
    rw [show (PolynomialModule.eval t) ((PolynomialModule.map ℝ L) p) =
        L ((PolynomialModule.eval t) p) by
          simpa using (PolynomialModule.eval_map ℝ L p t)]
    rw [show (PolynomialModule.eval t) ((PolynomialModule.map ℝ L) q) =
        L ((PolynomialModule.eval t) q) by
          simpa using (PolynomialModule.eval_map ℝ L q t)]
    exact congrArg L (h ht)
  have hc := congrArg (fun R : ℝ[X] => R.coeff k) hpq
  change L (p.coeff k) = L (q.coeff k) at hc
  rw [map_sub]
  exact sub_eq_zero.mpr hc

end SpaceTimeOptimality.Optimality
