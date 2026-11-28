module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Module.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Uniqueness of a vector-valued polynomial of degree below the number of distinct nodes. -/

public section

open Polynomial

namespace SpaceTimeOptimality.Optimality

private theorem scalar_eval_equivPolynomial_finiteNodes
    (p : PolynomialModule ℝ ℝ) (t : ℝ) :
    Polynomial.eval t (PolynomialModule.equivPolynomial p) =
      PolynomialModule.eval t p := by
  simp only [Polynomial.eval_eq_sum, PolynomialModule.eval]
  change p.coeff.sum (fun e a => a * t ^ e) =
    p.coeff.sum (fun e a => t ^ e • a)
  simp [smul_eq_mul, mul_comm]

/-- A real-vector-valued polynomial with fewer than `k` coefficients is
determined by its values at `k` distinct real nodes. -/
theorem heatPolynomialModule_eq_of_fin_nodes_internal
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    {k : ℕ} (r : Fin k → ℝ) (hr : Function.Injective r)
    (p q : PolynomialModule ℝ Z)
    (hp : ∀ m : ℕ, k ≤ m → p.coeff m = 0)
    (hq : ∀ m : ℕ, k ≤ m → q.coeff m = 0)
    (heval : ∀ i : Fin k, PolynomialModule.eval (r i) p =
      PolynomialModule.eval (r i) q) : p = q := by
  apply PolynomialModule.ext
  ext m
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℝ
    (p.coeff m - q.coeff m)).mp
  intro L
  let P : ℝ[X] := PolynomialModule.equivPolynomial (PolynomialModule.map ℝ L p)
  let Q : ℝ[X] := PolynomialModule.equivPolynomial (PolynomialModule.map ℝ L q)
  have hP : P.degree < k := by
    apply (Polynomial.degree_lt_iff_coeff_zero P k).mpr
    intro n hn
    change L (p.coeff n) = 0
    rw [hp n hn, map_zero]
  have hQ : Q.degree < k := by
    apply (Polynomial.degree_lt_iff_coeff_zero Q k).mpr
    intro n hn
    change L (q.coeff n) = 0
    rw [hq n hn, map_zero]
  have hPQ : P = Q := by
    apply Polynomial.eq_of_degrees_lt_of_eval_index_eq (Finset.univ : Finset (Fin k))
      (fun i hi j hj hij => hr hij)
      (by simpa using hP) (by simpa using hQ)
    intro i hi
    simp only [P, Q, scalar_eval_equivPolynomial_finiteNodes]
    rw [show (PolynomialModule.eval (r i)) ((PolynomialModule.map ℝ L) p) =
        L ((PolynomialModule.eval (r i)) p) by
          simpa using (PolynomialModule.eval_map ℝ L p (r i))]
    rw [show (PolynomialModule.eval (r i)) ((PolynomialModule.map ℝ L) q) =
        L ((PolynomialModule.eval (r i)) q) by
          simpa using (PolynomialModule.eval_map ℝ L q (r i))]
    exact congrArg L (heval i)
  have hc := congrArg (fun R : ℝ[X] => R.coeff m) hPQ
  change L (p.coeff m) = L (q.coeff m) at hc
  rw [map_sub]
  exact sub_eq_zero.mpr hc

end SpaceTimeOptimality.Optimality
